/-
Explicit aggregate module importing the 81-module baseline (`StoredRows`)
together with the isolated manuscript-relevant extension modules:
- `Unseen`: Section 7 relocation (`thm:move`), Theorem 1.2 (`thm:size`),
  Corollary 7.2 (`cor:minor`), and Section 5 partial-split prerequisites
- `Radius`: Section 5 exchange-table and local-search core (`lem:exchanges`, `prop:local`)
- `Coins`: Sections 2.5, 8.3, and 9 duality and rank-query core (`cor:dual`, `thm:ranks`)
- `Hidden`: Sections 10.3-10.4 depth-separation core (`thm:groups`)
-/
import StoredRows
import Unseen
import Radius
import Coins
import Hidden
set_option autoImplicit false
