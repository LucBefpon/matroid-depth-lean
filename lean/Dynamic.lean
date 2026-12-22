/-
Subset dynamic program with an explicit table of capacities. A call at
X works in M/(E minus X). Its split cost is the difference between the
number of edges at X and the total used by the two children. Only the
initial table-building step consults the input.
-/
import RunExact
set_option autoImplicit false
namespace Depth.Oracle.Run
variable {α : Type}
variable {xs ys zs us vs : List α} {x : α}
variable {A B C D E X Y Z U V : S α}

abbrev Store (α : Type) := List (List α × Answer α)
abbrev Caps (α : Type) := List (List α × Int)

def same [DecidableEq α] (xs ys : List α) :=
  xs.all (fun x => ys.contains x) && ys.all (fun x => xs.contains x)

def lookup [DecidableEq α] (xs : List α) : Store α → Answer α
  | [] => ⟨0,[]⟩
  | (ys,a) :: rest => if same xs ys then a else lookup xs rest

def caps (r : List α → Int) (xs : List α) : Caps α :=
  let total := r xs
  (cuts xs).map fun uv => (uv.1,total - r uv.2)

def fromPair [DecidableEq α] (db : Store α) (xs : List α) (c : Int)
    (uv : List α × List α) : Answer α :=
  let l := lookup uv.1 db
  let r := lookup uv.2 db
  merge xs (c - l.rows.length - r.rows.length) l r

def compute [DecidableEq α] (db : Store α) (xs : List α) (c : Int) : Answer α :=
  best (chain xs c) ((live xs).map (fromPair db xs c))

def level [DecidableEq α] (data : Caps α) (j : Nat) (db : Store α) :=
  (data.filter fun z => z.1.length == j).map fun z => (z.1,compute db z.1 z.2)

def build [DecidableEq α] (data : Caps α) : Nat → Store α
  | 0 => []
  | j + 1 =>
    let db := build data j
    level data j db ++ db

def dynamicRank [DecidableEq α] (r : List α → Int) (xs : List α) : Answer α :=
  lookup xs (build (caps r xs) (xs.length+1))

def dynamic [DecidableEq α] (ask : List α → Bool) (xs : List α) : Answer α :=
  dynamicRank (readRank ask) xs

variable [DecidableEq α] {db front : Store α}

theorem same_iff : same xs ys = true ↔ labels xs = labels ys := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,s_ext,mem_labels]
  grind only

theorem lookup_found (w : ∃ ys a, (ys,a) ∈ front ∧ labels ys = labels xs) :
    ∃ ys, (ys,lookup xs (front ++ db)) ∈ front ∧ labels ys = labels xs := by
  induction front with
  | nil => simp at w
  | cons u front ih =>
    obtain ⟨ys,a⟩ := u
    rw [List.cons_append,lookup]
    split
    · next h => exact ⟨ys,List.mem_cons_self,(same_iff.mp h).symm⟩
    · next h =>
      have aux : ∃ z b, (z,b) ∈ front ∧ labels z = labels xs := by
        obtain ⟨z,b,m,e⟩ := w
        rcases List.mem_cons.mp m with eq|p
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
          exact False.elim (h (same_iff.mpr e.symm))
        exact ⟨z,b,p,e⟩
      obtain ⟨z,m,e⟩ := ih aux
      exact ⟨z,List.mem_cons_of_mem _ m,e⟩

theorem lookup_other (w : ∀ ys a, (ys,a) ∈ front → labels ys ≠ labels xs) :
    lookup xs (front ++ db) = lookup xs db := by
  induction front with
  | nil => rfl
  | cons u front ih =>
    obtain ⟨ys,a⟩ := u
    have no : ¬same xs ys = true := fun e => w _ _ List.mem_cons_self (same_iff.mp e).symm
    rw [List.cons_append,lookup,ite_eq_right no]
    exact ih (fun _ _ h => w _ _ (List.mem_cons_of_mem _ h))

variable [Ground α] {M : Mat α} {j : Nat} {a : Answer α}

def Right (M : Mat α) (E : S α) (a : Answer α) :=
  Realizes M E a ∧ Exact M E a.height

/-- Every answer below size j is for the correct minor. -/
def Cache (M : Mat α) (E : S α) (j : Nat) (db : Store α) :=
  ∀ xs, labels xs ⊆ E → n (labels xs) < (j : Int) →
    Right (M ／ (E \ labels xs)) (labels xs) (lookup xs db)

theorem Cache.parts (u : Cache M E j db) (s : labels xs ⊆ E) (nd : xs.Nodup)
    (size : xs.length = j) (p : (ys,zs) ∈ live xs) :
    let N := M ／ (E \ labels xs)
    Right (N ／ labels zs) (labels ys) (lookup ys db) ∧
    Right (N ／ labels ys) (labels zs) (lookup zs db) ∧
    Disj (labels ys) (labels zs) ∧ labels ys ∪ labels zs = labels xs := by
  obtain ⟨a,b,d,e,i,k⟩ := live_valid nd p
  simp only [con_con,show (E \ labels xs) ∪ labels zs = E \ labels ys by sets,
    show (E \ labels xs) ∪ labels ys = E \ labels zs by sets]
  exact ⟨u ys (by sets) (by rw [labels_count a]; omega),
    u zs (by sets) (by rw [labels_count b]; omega),d,e⟩

omit [DecidableEq α] in
theorem charge (p : Realizes (M ／ B) A a) {b : Answer α}
    (q : Realizes (M ／ A) B b) (e : A ∪ B = E) :
    M E - a.rows.length - b.rows.length = connect M A B := by
  rw [p.length,q.length,con_r,con_r,un_comm B A,← e]
  unfold connect
  omega

theorem Cache.compute (u : Cache M E j db) (s : labels xs ⊆ E) (nd : xs.Nodup)
    (size : xs.length = j) :
    let N := M ／ (E \ labels xs)
    Right N (labels xs) (Run.compute db xs (N (labels xs))) := by
  let N := M ／ (E \ labels xs)
  let c := N (labels xs)
  change Right N (labels xs) (Run.compute db xs c)
  unfold Run.compute
  have sound : Realizes N (labels xs) (best (chain xs c) ((live xs).map (fromPair db xs c))) := by
    rcases best_from (chain xs c) ((live xs).map (fromPair db xs c)) with h|h
    · rw [h]; exact chain_valid N xs
    obtain ⟨⟨ys,zs⟩,p,w⟩ := List.mem_map.mp h
    obtain ⟨l,r,d,e⟩ := u.parts s nd size p
    rw [← w]
    simp only [fromPair,c,N,charge l.1 r.1 e]
    exact l.1.merge d e r.1
  refine ⟨sound,sound.tree,?_⟩
  intro t tr
  by_cases low : n (labels xs) ≤ 1
  · exact Int.le_trans (best_le _ _ _ (Or.inl rfl)) (small_optimum tr low)
  obtain ⟨A,B,na,nb,d,e,l,r⟩ := split_witness tr (by omega)
  obtain ⟨ys,zs,p,rfl,rfl⟩ := live_all d e na nb
  obtain ⟨h,k,_,_⟩ := u.parts s nd size p
  have hh := h.2.2 _ l
  have kk := k.2.2 _ r
  apply Int.le_trans (best_le _ _ _ (Or.inr (List.mem_map_of_mem p)))
  simp only [fromPair,c,N,charge h.1 k.1 e,merge]
  unfold N at hh kk
  omega

variable {r : List α → Int} {c : Int}

omit [DecidableEq α] in
theorem caps_spec (ranks : SoundRank M (labels xs) r) (nd : xs.Nodup)
    (a : (ys,c) ∈ caps r xs) :
    ys.Nodup ∧ labels ys ⊆ labels xs ∧ c = (M ／ (labels xs \ labels ys)) (labels ys) := by
  obtain ⟨⟨us,vs⟩,m,e⟩ := List.mem_map.mp a
  obtain ⟨i,k,d,s⟩ := cuts_valid m nd
  change (us,r xs - r vs) = (ys,c) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  refine ⟨i,by sets,?_⟩
  rw [ranks _ (sub_refl _),ranks _ (by sets),con_r,split_un (by sets),
    show labels xs \ labels us = labels vs by sets]

omit [DecidableEq α] [Ground α] in
theorem caps_all (r : List α → Int) (s : labels ys ⊆ labels xs) :
    ∃ us c, (us,c) ∈ caps r xs ∧ labels us = labels ys := by
  obtain ⟨us,vs,m,e,_⟩ := cuts_all (sd_disj _ _).sym (split_un' s)
  exact ⟨us,r xs - r vs,List.mem_map.mpr ⟨(us,vs),m,rfl⟩,e⟩

theorem Cache.level (u : Cache M (labels xs) j db) (ranks : SoundRank M (labels xs) r)
    (nd : xs.Nodup) (m : (ys,a) ∈ Run.level (caps r xs) j db) :
    n (labels ys) = j ∧ Right (M ／ (labels xs \ labels ys)) (labels ys) a := by
  obtain ⟨⟨us,c⟩,f,e⟩ := List.mem_map.mp m
  obtain ⟨h,b⟩ := List.mem_filter.mp f
  have len : us.length = j := beq_iff_eq.mp b
  obtain ⟨k,s,q⟩ := caps_spec ranks nd h
  change (us,Run.compute db us c) = (ys,a) at e
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  rw [q]
  exact ⟨by rw [labels_count k,len],u.compute s k len⟩

theorem build_cache (ranks : SoundRank M (labels xs) r) (nd : xs.Nodup) (j : Nat) :
    Cache M (labels xs) j (build (caps r xs) j) := by
  induction j with
  | zero =>
    intro ys _ small
    have nn := n_nonneg (labels ys)
    omega
  | succ j ih =>
    intro ys sub small
    rw [build]
    let db := build (caps r xs) j
    let front := level (caps r xs) j db
    by_cases less : n (labels ys) < j
    · have no : ∀ zs b, (zs,b) ∈ front → labels zs ≠ labels ys := by
        intro zs b h e
        have g := (ih.level ranks nd h).1
        rw [e] at g
        omega
      rw [lookup_other no]
      exact ih _ sub less
    have found : ∃ zs b, (zs,b) ∈ front ∧ labels zs = labels ys := by
      obtain ⟨zs,c,h,e⟩ := caps_all r sub
      have k := (caps_spec ranks nd h).1
      have len : zs.length = j := by
        have g := labels_count k
        rw [e] at g
        omega
      exact ⟨zs,Run.compute db zs c,List.mem_map.mpr ⟨(zs,c),
        List.mem_filter.mpr ⟨h,beq_iff_eq.mpr len⟩,rfl⟩,e⟩
    obtain ⟨zs,w,e⟩ := lookup_found (db := db) found
    have v := (ih.level ranks nd w).2
    rw [e] at v
    exact v

theorem dynamic_rank_exact (ranks : SoundRank M (labels xs) r) (nd : xs.Nodup) :
    Right M (labels xs) (dynamicRank r xs) := by
  have c := build_cache ranks nd (xs.length+1) xs (sub_refl _) (by rw [labels_count nd]; omega)
  rw [show labels xs \ labels xs = ∅ by sets,con_nil] at c
  exact c

variable {ask : List α → Bool}

theorem dynamic_exact (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    Realizes M (labels xs) (dynamic ask xs) ∧ Exact M (labels xs) (dynamic ask xs).height :=
  dynamic_rank_exact a.rank nd

theorem dynamic_iff (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) (t : Int) :
    (dynamic ask xs).height ≤ t ↔ HasTree M (labels xs) t :=
  let opt := (dynamic_exact a nd).2
  ⟨opt.1.mono,opt.2 t⟩

theorem agrees (a : SoundTest M (labels xs) ask) (nd : xs.Nodup) :
    (dynamic ask xs).height = (solve ask xs).height := by
  have h := (solve_exact a nd).2
  have g := (dynamic_exact a nd).2
  exact Int.le_antisymm (g.2 _ h.1) (h.2 _ g.1)

end Depth.Oracle.Run
