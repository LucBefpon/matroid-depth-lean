"""Standalone Lean 4 verification driver for the matroid-depth supplement.

Rebuilds all 125 Lean modules (81 byte-identical baseline modules in the
transitive closure of StoredRows, 43 isolated/refactored manuscript-relevant
extension modules, and the import-only aggregate root Extension) from a clean
temporary LEAN_PATH (built-in Lean 4.36.0 + Std only, no mathlib), replays the
compiled environment with `leanchecker --fresh -v Extension`, checks `#print
axioms` on all 1,162 public theorem declarations, prints all 357 required
endpoints (208 baseline + 149 extension), and checks all 39 baseline executable
examples against expected-examples.txt.
"""
from __future__ import annotations

import argparse
import graphlib
import hashlib
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
EXPECTED_TOOLCHAIN = (ROOT / "lean-toolchain").read_text(encoding="utf-8").strip()
EXPECTED_VERSION = EXPECTED_TOOLCHAIN.split(":v")[-1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
EXPECTED_MODULE_COUNT = 125
EXPECTED_ROOTS = ["Extension"]
AGGREGATE_MODULE = "Extension"
EXPECTED_AGGREGATE_IMPORTS = {"StoredRows", "Unseen", "Radius", "Coins", "Hidden"}

BASELINE_ENDPOINTS = {
    "Depth.Ground.iff_list",
    "Depth.Oracle.Compression.exact",
    "Depth.Oracle.Compression.keeps",
    "Depth.Oracle.Compression.lift",
    "Depth.Oracle.Critical.universal",
    "Depth.Oracle.DualRank.cost",
    "Depth.Oracle.Fund.swap",
    "Depth.Oracle.HasTree.contract",
    "Depth.Oracle.HasTree.rank",
    "Depth.Oracle.HasTree.restrict",
    "Depth.Oracle.Lifts.height",
    "Depth.Oracle.Lifts.trans",
    "Depth.Oracle.Linear.Cuts.rank",
    "Depth.Oracle.Linear.Edit.array_eq",
    "Depth.Oracle.Linear.Edit.forward",
    "Depth.Oracle.Linear.Edit.mul_inverse",
    "Depth.Oracle.Linear.Edit.mul_run",
    "Depth.Oracle.Linear.Edit.preserves",
    "Depth.Oracle.Linear.Edit.reverse",
    "Depth.Oracle.Linear.Edit.tabular_eq",
    "Depth.Oracle.Linear.Fits.compress",
    "Depth.Oracle.Linear.Forest.bound",
    "Depth.Oracle.Linear.Forest.inverse_bound",
    "Depth.Oracle.Linear.Gain.exchange",
    "Depth.Oracle.Linear.Picked.clear",
    "Depth.Oracle.Linear.Ready.advance",
    "Depth.Oracle.Linear.Ready.spare",
    "Depth.Oracle.Linear.Within.reverse",
    "Depth.Oracle.Linear.all_matrices",
    "Depth.Oracle.Linear.choose_ok",
    "Depth.Oracle.Linear.clean_cut",
    "Depth.Oracle.Linear.columns_labels",
    "Depth.Oracle.Linear.correct",
    "Depth.Oracle.Linear.elimination_count",
    "Depth.Oracle.Linear.elimination_ok",
    "Depth.Oracle.Linear.fits_answer",
    "Depth.Oracle.Linear.free_iff",
    "Depth.Oracle.Linear.independent_iff",
    "Depth.Oracle.Linear.prescribed",
    "Depth.Oracle.Linear.product_compose",
    "Depth.Oracle.Linear.rectangular_correct",
    "Depth.Oracle.Linear.solveMatrix_correct",
    "Depth.Oracle.Linear.solveMatrix_eq",
    "Depth.Oracle.Linear.sound",
    "Depth.Oracle.Linear.test_free",
    "Depth.Oracle.Linear.weave_ok",
    "Depth.Oracle.Oversize.candidates",
    "Depth.Oracle.Oversize.descend",
    "Depth.Oracle.Oversize.find_split",
    "Depth.Oracle.Oversize.locate",
    "Depth.Oracle.Oversize.root",
    "Depth.Oracle.Oversize.unmarked",
    "Depth.Oracle.Parts.batch",
    "Depth.Oracle.Parts.crossing",
    "Depth.Oracle.Parts.required_chain",
    "Depth.Oracle.Parts.required_room",
    "Depth.Oracle.Parts.restore",
    "Depth.Oracle.Parts.restore_one",
    "Depth.Oracle.Parts.select",
    "Depth.Oracle.Parts.survivors",
    "Depth.Oracle.Parts.too_deep",
    "Depth.Oracle.Parts.uniform",
    "Depth.Oracle.Parts.weighted_select",
    "Depth.Oracle.Reduced.by_components",
    "Depth.Oracle.Reduced.light_bound",
    "Depth.Oracle.Reduced.side_bound",
    "Depth.Oracle.Reduced.universal",
    "Depth.Oracle.ReducedBy.keeps",
    "Depth.Oracle.ReducedBy.strict",
    "Depth.Oracle.Release.correct",
    "Depth.Oracle.Run.Allowed.recover",
    "Depth.Oracle.Run.Box.globalize",
    "Depth.Oracle.Run.Cache.compute",
    "Depth.Oracle.Run.Graph.component",
    "Depth.Oracle.Run.Graph.single",
    "Depth.Oracle.Run.Graph.skew",
    "Depth.Oracle.Run.Graph.summ",
    "Depth.Oracle.Run.History.release",
    "Depth.Oracle.Run.Numbered.paths_eq",
    "Depth.Oracle.Run.Realizes.layout",
    "Depth.Oracle.Run.Realizes.merge",
    "Depth.Oracle.Run.SoundRank.base",
    "Depth.Oracle.Run.SoundRank.finish",
    "Depth.Oracle.Run.SoundRank.reduced",
    "Depth.Oracle.Run.SoundRank.test",
    "Depth.Oracle.Run.SoundTest.basis",
    "Depth.Oracle.Run.SoundTest.rank",
    "Depth.Oracle.Run.Trail.bounds",
    "Depth.Oracle.Run.Trail.next",
    "Depth.Oracle.Run.agrees",
    "Depth.Oracle.Run.answer_of_layout",
    "Depth.Oracle.Run.askShrink_exists",
    "Depth.Oracle.Run.askShrink_safe",
    "Depth.Oracle.Run.askTree_checked",
    "Depth.Oracle.Run.askWindow_exists",
    "Depth.Oracle.Run.askWindow_safe",
    "Depth.Oracle.Run.bit_exact",
    "Depth.Oracle.Run.bits_count",
    "Depth.Oracle.Run.bring_correct",
    "Depth.Oracle.Run.build_cache",
    "Depth.Oracle.Run.calls_bind",
    "Depth.Oracle.Run.calls_list",
    "Depth.Oracle.Run.certified_optimum",
    "Depth.Oracle.Run.certified_threshold",
    "Depth.Oracle.Run.checked_plan",
    "Depth.Oracle.Run.checked_release",
    "Depth.Oracle.Run.choose_calls",
    "Depth.Oracle.Run.correct_graph",
    "Depth.Oracle.Run.deletion_test",
    "Depth.Oracle.Run.distinct_omit",
    "Depth.Oracle.Run.dynamic_exact",
    "Depth.Oracle.Run.dynamic_iff",
    "Depth.Oracle.Run.dynamic_lift",
    "Depth.Oracle.Run.dynamic_rank_exact",
    "Depth.Oracle.Run.enough_ready",
    "Depth.Oracle.Run.fill_calls",
    "Depth.Oracle.Run.flood_closed",
    "Depth.Oracle.Run.forward_correct",
    "Depth.Oracle.Run.gather_first",
    "Depth.Oracle.Run.goodBox_iff",
    "Depth.Oracle.Run.graph_calls",
    "Depth.Oracle.Run.graph_ok",
    "Depth.Oracle.Run.growth_or_stop",
    "Depth.Oracle.Run.history_exists",
    "Depth.Oracle.Run.ind_mono",
    "Depth.Oracle.Run.legal_bind",
    "Depth.Oracle.Run.live_all",
    "Depth.Oracle.Run.live_valid",
    "Depth.Oracle.Run.locate_ok",
    "Depth.Oracle.Run.omit_exists",
    "Depth.Oracle.Run.omit_safe",
    "Depth.Oracle.Run.optimum_correct",
    "Depth.Oracle.Run.pair_test",
    "Depth.Oracle.Run.permit_iff",
    "Depth.Oracle.Run.place_exists",
    "Depth.Oracle.Run.rank_checked",
    "Depth.Oracle.Run.rebuilt_correct",
    "Depth.Oracle.Run.rebuilt_numbered",
    "Depth.Oracle.Run.rename_family",
    "Depth.Oracle.Run.reply_rank",
    "Depth.Oracle.Run.representatives",
    "Depth.Oracle.Run.restore_calls",
    "Depth.Oracle.Run.run_bind",
    "Depth.Oracle.Run.run_correct",
    "Depth.Oracle.Run.sampled",
    "Depth.Oracle.Run.sampled_private",
    "Depth.Oracle.Run.search_min",
    "Depth.Oracle.Run.search_sound",
    "Depth.Oracle.Run.shrink_calls",
    "Depth.Oracle.Run.shrink_exists",
    "Depth.Oracle.Run.shrink_safe",
    "Depth.Oracle.Run.solve_exact",
    "Depth.Oracle.Run.solve_iff",
    "Depth.Oracle.Run.sweep_checked",
    "Depth.Oracle.Run.sweep_legal",
    "Depth.Oracle.Run.table_rank",
    "Depth.Oracle.Run.threshold_correct",
    "Depth.Oracle.Run.threshold_no",
    "Depth.Oracle.Run.threshold_yes",
    "Depth.Oracle.Run.through_exact",
    "Depth.Oracle.Run.through_exists",
    "Depth.Oracle.Run.translate_calls",
    "Depth.Oracle.Run.translate_legal",
    "Depth.Oracle.Run.translate_run",
    "Depth.Oracle.Run.window_calls",
    "Depth.Oracle.Run.window_exists",
    "Depth.Oracle.Run.window_safe",
    "Depth.Oracle.Siblings.protect",
    "Depth.Oracle.SmallFamily.private_size",
    "Depth.Oracle.SmallFamily.select",
    "Depth.Oracle.Steps.follow",
    "Depth.Oracle.Valid.cover",
    "Depth.Oracle.Valid.split",
    "Depth.Oracle.attach",
    "Depth.Oracle.binary_eq",
    "Depth.Oracle.binary_iff",
    "Depth.Oracle.bounded_restriction",
    "Depth.Oracle.branching_eq",
    "Depth.Oracle.circuit_iff",
    "Depth.Oracle.component_list",
    "Depth.Oracle.compress_exists",
    "Depth.Oracle.covered_by",
    "Depth.Oracle.essential_size",
    "Depth.Oracle.fund_pivot_circuit",
    "Depth.Oracle.greedy",
    "Depth.Oracle.guide_witness",
    "Depth.Oracle.layers",
    "Depth.Oracle.light_total",
    "Depth.Oracle.locate_small",
    "Depth.Oracle.merge_lift",
    "Depth.Oracle.obstruction",
    "Depth.Oracle.pair_bound",
    "Depth.Oracle.pair_fits",
    "Depth.Oracle.path_skew",
    "Depth.Oracle.pay_rate",
    "Depth.Oracle.peel_marked",
    "Depth.Oracle.protected_extension",
    "Depth.Oracle.release_exists",
    "Depth.Oracle.release_nonloop",
    "Depth.Oracle.share_of_cover",
    "Depth.Oracle.share_of_tests",
    "Depth.Oracle.short_obstruction",
    "Depth.Oracle.short_restriction",
    "Depth.Oracle.side_cost",
    "Depth.Oracle.swap_iff",
    "Depth.Oracle.table_iff",
    "Depth.Oracle.weighted_layers",
    "Depth.Oracle.wholeBound_eq",
}

EXTENSION_ENDPOINTS = {
    "Depth.Oracle.Allocation.next",
    "Depth.Oracle.AnyVisible.rebuild",
    "Depth.Oracle.AnyVisible.same",
    "Depth.Oracle.Band.charged",
    "Depth.Oracle.Band.offer",
    "Depth.Oracle.Band.per",
    "Depth.Oracle.Basis.opposite",
    "Depth.Oracle.Basis.row_minor",
    "Depth.Oracle.BoundedScore.focus",
    "Depth.Oracle.BoundedScore.marked",
    "Depth.Oracle.BoundedScore.total",
    "Depth.Oracle.BoundedScore.unmarked",
    "Depth.Oracle.Choices.bound",
    "Depth.Oracle.Choices.select",
    "Depth.Oracle.Choices.trigger",
    "Depth.Oracle.CommonPlan.full",
    "Depth.Oracle.Compatible.contract_open",
    "Depth.Oracle.Compatible.dominated",
    "Depth.Oracle.Compatible.opened",
    "Depth.Oracle.Counted.allocation",
    "Depth.Oracle.Counted.more",
    "Depth.Oracle.Critical.exponential",
    "Depth.Oracle.Estimate.add",
    "Depth.Oracle.Forest.family",
    "Depth.Oracle.Groups.positions",
    "Depth.Oracle.Lam.forest",
    "Depth.Oracle.Layering.bin",
    "Depth.Oracle.Layering.code",
    "Depth.Oracle.March.advance",
    "Depth.Oracle.March.complete",
    "Depth.Oracle.March.fork",
    "Depth.Oracle.OpenLimit.below",
    "Depth.Oracle.OpenLimit.marked",
    "Depth.Oracle.Opposes.pay",
    "Depth.Oracle.Parcel.below",
    "Depth.Oracle.Parts.flat",
    "Depth.Oracle.Parts.new_rank",
    "Depth.Oracle.Parts.restore_marks",
    "Depth.Oracle.Path.forced",
    "Depth.Oracle.Permanent.exact",
    "Depth.Oracle.Permanent.iff",
    "Depth.Oracle.Permanent.shrink",
    "Depth.Oracle.Permanent.trans",
    "Depth.Oracle.Pool.pay_end",
    "Depth.Oracle.Pool.pay_on",
    "Depth.Oracle.Pool.rebuild",
    "Depth.Oracle.Pool.retained",
    "Depth.Oracle.Reads.pair",
    "Depth.Oracle.Rebuild.tree",
    "Depth.Oracle.Rebuild.weaken",
    "Depth.Oracle.Reserved.parcel",
    "Depth.Oracle.Retained.replant",
    "Depth.Oracle.RoomTree.weaken",
    "Depth.Oracle.Route.end_side",
    "Depth.Oracle.SameTree.trans",
    "Depth.Oracle.Scene.supply",
    "Depth.Oracle.Separate.charged",
    "Depth.Oracle.Separate.join_count",
    "Depth.Oracle.Share.eqOn",
    "Depth.Oracle.Tight.residual",
    "Depth.Oracle.Trigger.filter",
    "Depth.Oracle.Trip.adjoin",
    "Depth.Oracle.Trip.any_visible",
    "Depth.Oracle.Trip.before_rank",
    "Depth.Oracle.Trip.common",
    "Depth.Oracle.Trip.deletion",
    "Depth.Oracle.Trip.enlarge",
    "Depth.Oracle.Trip.rebuild",
    "Depth.Oracle.Trip.start",
    "Depth.Oracle.Trip.uniform",
    "Depth.Oracle.Visible.compose",
    "Depth.Oracle.Visible.off_path",
    "Depth.Oracle.Visible.off_shared",
    "Depth.Oracle.Visible.on_path",
    "Depth.Oracle.after_marks",
    "Depth.Oracle.any_completion",
    "Depth.Oracle.award_pos",
    "Depth.Oracle.basis_after",
    "Depth.Oracle.basis_below",
    "Depth.Oracle.border_anti",
    "Depth.Oracle.branchCap.full",
    "Depth.Oracle.branchCap.save",
    "Depth.Oracle.choose_uniform",
    "Depth.Oracle.compatible_gains",
    "Depth.Oracle.compatible_open",
    "Depth.Oracle.count_marks",
    "Depth.Oracle.cut_pair",
    "Depth.Oracle.cyclic_size",
    "Depth.Oracle.demand_enough",
    "Depth.Oracle.distinct_charges",
    "Depth.Oracle.excluded_exp",
    "Depth.Oracle.exponential_local",
    "Depth.Oracle.exponential_restriction",
    "Depth.Oracle.failure_count",
    "Depth.Oracle.fast_iff",
    "Depth.Oracle.first_fee",
    "Depth.Oracle.first_obstruction",
    "Depth.Oracle.first_payment",
    "Depth.Oracle.first_row",
    "Depth.Oracle.fixed_after_reserve",
    "Depth.Oracle.fund_union",
    "Depth.Oracle.group_code",
    "Depth.Oracle.group_large",
    "Depth.Oracle.groups_lower",
    "Depth.Oracle.groups_peel",
    "Depth.Oracle.groups_separate",
    "Depth.Oracle.high_score",
    "Depth.Oracle.keep_reserve",
    "Depth.Oracle.lessOne_add",
    "Depth.Oracle.local_table",
    "Depth.Oracle.measureRows.failed",
    "Depth.Oracle.measureRows.miss",
    "Depth.Oracle.measureRows.rank",
    "Depth.Oracle.measureRows.rectangle",
    "Depth.Oracle.measureRows.single",
    "Depth.Oracle.minimal_exp",
    "Depth.Oracle.minimal_restriction",
    "Depth.Oracle.opposite_basis",
    "Depth.Oracle.opposite_dual",
    "Depth.Oracle.opposite_rank",
    "Depth.Oracle.opposite_twice",
    "Depth.Oracle.pooled_end",
    "Depth.Oracle.pooled_on",
    "Depth.Oracle.prediction.valid",
    "Depth.Oracle.private_plan",
    "Depth.Oracle.quiet.flat",
    "Depth.Oracle.radius",
    "Depth.Oracle.rebuild_if",
    "Depth.Oracle.reserveCount_split",
    "Depth.Oracle.residual_r",
    "Depth.Oracle.residual_tree",
    "Depth.Oracle.restriction_witness",
    "Depth.Oracle.same_residual",
    "Depth.Oracle.second_fee_off",
    "Depth.Oracle.second_fee_on",
    "Depth.Oracle.simple_rebuild",
    "Depth.Oracle.slice_layers",
    "Depth.Oracle.slice_size",
    "Depth.Oracle.split_payment",
    "Depth.Oracle.split_seed",
    "Depth.Oracle.tally_survivors",
    "Depth.Oracle.test_assignment",
    "Depth.Oracle.thin",
    "Depth.Oracle.tight_iff",
    "Depth.Oracle.uniform_one",
    "Depth.Oracle.uniform_restriction",
    "Depth.Oracle.witness_exp",
    "Depth.Oracle.witness_or_circuit",
    "Depth.Oracle.wordBudget_step",
}

ENDPOINTS = BASELINE_ENDPOINTS | EXTENSION_ENDPOINTS

FORBIDDEN_TOKENS = re.compile(
    r"\b(axiom|sorry|admit|unsafe|native_decide|implemented_by|extern|trustCompiler|ofReduceBool)\b"
)
FORBIDDEN_PARTIAL = re.compile(r"^\s*(?:private\s+|protected\s+)?partial\s+", re.M)
NONSTANDARD_OPTION = re.compile(r"^\s*set_option\s+(?!autoImplicit\s+false\s*$)", re.M)


def verify_checksums() -> int:
    manifest = ROOT / "SHA256SUMS"
    if not manifest.is_file():
        raise SystemExit("Missing SHA256SUMS")
    listed: dict[str, str] = {}
    for line in manifest.read_text(encoding="utf-8").splitlines():
        if not line.strip():
            continue
        digest, rel = line.split("  ", 1)
        if rel in listed:
            raise SystemExit(f"Duplicate SHA256SUMS entry: {rel}")
        listed[rel] = digest
        target = ROOT / rel
        if not target.is_file():
            raise SystemExit(f"Missing file listed in SHA256SUMS: {rel}")
        actual = hashlib.sha256(target.read_bytes()).hexdigest()
        if actual != digest:
            raise SystemExit(f"Checksum mismatch for {rel}: expected {digest}, got {actual}")
    actual_files = {
        p.relative_to(ROOT).as_posix()
        for p in ROOT.rglob("*")
        if p.is_file() and p != manifest and ".git" not in p.relative_to(ROOT).parts
    }
    extra = sorted(actual_files - set(listed))
    if extra:
        raise SystemExit(f"Unlisted files present: {extra}")
    return len(listed)


def public_theorems(src: str, allow_empty: bool = False) -> list[str]:
    scope: list[str] = []
    found: list[str] = []
    for line in src.splitlines():
        if match := re.fullmatch(r"namespace (\S+)", line):
            scope.append(match.group(1))
        if match := re.fullmatch(r"end (\S+)", line):
            if not scope or match.group(1) != scope.pop():
                raise SystemExit(f"Unexpected {line}")
        if match := re.match(r"^(?:@\[.*\] )?theorem (\S+)", line):
            found.append(".".join(scope + [match.group(1)]))
    if scope or (not allow_empty and not found and not re.search(r"^(?:def|structure) ", src, re.M)):
        raise SystemExit("Empty scope or namespace mismatch")
    return found


def checked_run(command: list[str], cwd: Path, env: dict[str, str], source: str = "") -> str:
    res = subprocess.run(
        command, cwd=cwd, env=env, input=source, encoding="utf-8", capture_output=True
    )
    if res.stderr or res.returncode:
        raise SystemExit(f"{command} failed\n{res.stdout}\n{res.stderr}")
    return res.stdout


def inspect_axioms(lines: list[str], names: list[str]) -> None:
    if len(names) != len(lines) or len(set(names)) != len(names):
        raise SystemExit(
            "Wrong number of Lean responses or duplicate name\n" + "\n".join(lines[:8])
        )
    for name, line in zip(names, lines):
        key = name.replace("«", "").replace("»", "")
        if line == f"'{key}' does not depend on any axioms":
            continue
        prefix = f"'{key}' depends on axioms: ["
        if not (line.startswith(prefix) and line.endswith("]")):
            raise SystemExit(f"Unexpected output for {name}\n{line}")
        used = set(line[len(prefix) : -1].split(", "))
        if not used <= ALLOWED_AXIOMS:
            raise SystemExit(f"Unexpected assumptions for {name}\n{line}")


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--skip-checksums", action="store_true", help="Skip SHA256SUMS check")
    parser.add_argument(
        "--skip-leanchecker",
        action="store_true",
        help="Skip `leanchecker --fresh -v Extension` kernel replay",
    )
    parser.add_argument(
        "--allow-other-lean",
        action="store_true",
        help="Allow a Lean version other than the pinned lean-toolchain",
    )
    parser.add_argument(
        "--jobs",
        type=int,
        default=2,
        help="Lean worker thread count passed as -jN and LEAN_NUM_THREADS (default: 2)",
    )
    args = parser.parse_args()
    if args.jobs < 1:
        raise SystemExit("--jobs must be at least 1")

    if not args.skip_checksums:
        checked_files = verify_checksums()
        print(f"Verified SHA-256 checksums for {checked_files} files", flush=True)

    sources = {p.stem: p for p in sorted(LEAN_DIR.glob("*.lean"))}
    if len(sources) != EXPECTED_MODULE_COUNT:
        raise SystemExit(
            f"Expected {EXPECTED_MODULE_COUNT} Lean modules, found {len(sources)}"
        )

    deps: dict[str, set[str]] = {}
    names: list[str] = []
    for mod, path in sources.items():
        text = path.read_text(encoding="utf-8")
        if (
            FORBIDDEN_TOKENS.search(text)
            or FORBIDDEN_PARTIAL.search(text)
            or NONSTANDARD_OPTION.search(text)
        ):
            raise SystemExit(f"Forbidden construct or option in {mod}.lean")
        deps[mod] = set(re.findall(r"^import (\w+)$", text, re.MULTILINE)) - {"Std"}
        if not deps[mod] <= sources.keys():
            raise SystemExit(f"Nonlocal import in {mod}: {sorted(deps[mod] - sources.keys())}")
        if mod == AGGREGATE_MODULE:
            if deps[mod] != EXPECTED_AGGREGATE_IMPORTS:
                raise SystemExit(
                    f"Unexpected aggregate imports {sorted(deps[mod])} "
                    f"(expected {sorted(EXPECTED_AGGREGATE_IMPORTS)})"
                )
            if re.search(r"^(?:@\[.*\] )?(?:private |protected |noncomputable )?(?:def|theorem|lemma|structure|inductive|abbrev|class) ", text, re.M):
                raise SystemExit(f"Aggregate {mod}.lean must not declare definitions or theorems")
            names.extend(public_theorems(text, allow_empty=True))
        else:
            names.extend(public_theorems(text))

    if not ENDPOINTS <= set(names):
        raise SystemExit(f"Missing endpoints: {sorted(ENDPOINTS - set(names))}")

    roots = sorted(set(sources) - set().union(*deps.values()))
    if roots != EXPECTED_ROOTS:
        raise SystemExit(f"Unexpected dependency roots {roots} (expected {EXPECTED_ROOTS})")

    examples_path = LEAN_DIR / "examples.in"
    examples_text = examples_path.read_text(encoding="utf-8")
    if FORBIDDEN_TOKENS.search(examples_text) or FORBIDDEN_PARTIAL.search(examples_text):
        raise SystemExit("Forbidden construct in examples.in")

    base_env = dict(os.environ, LEAN_NUM_THREADS=str(args.jobs))
    version_line = checked_run(["lean", "--version"], ROOT, base_env).strip()
    print(version_line, flush=True)
    if not args.allow_other_lean and f"version {EXPECTED_VERSION}," not in version_line:
        raise SystemExit(
            f"Expected Lean {EXPECTED_VERSION} ({EXPECTED_TOOLCHAIN}), got: {version_line}"
        )

    jflag = f"-j{args.jobs}"
    with TemporaryDirectory(prefix="matroid-depth-extended-") as tmp:
        env = dict(base_env, LEAN_PATH=tmp)
        for mod in graphlib.TopologicalSorter(deps).static_order():
            path = sources[mod]
            cmd = [
                "lean",
                jflag,
                "-DwarningAsError=true",
                "-o",
                str(Path(tmp) / f"{mod}.olean"),
                path.name,
            ]
            output = checked_run(cmd, path.parent, env)
            if output:
                raise SystemExit(f"Unexpected diagnostics in {mod}\n{output}")
        print(
            f"Rebuilt {len(sources)} modules in an empty search path plus Std",
            flush=True,
        )

        if not args.skip_leanchecker:
            replay_out = checked_run(
                ["leanchecker", "--fresh", "-v", AGGREGATE_MODULE],
                LEAN_DIR,
                env,
            ).strip()
            print(f"leanchecker --fresh -v {AGGREGATE_MODULE}: {replay_out}", flush=True)

        src = f"import {AGGREGATE_MODULE}\n" + "".join(f"#print axioms {name}\n" for name in names)
        checked = checked_run(["lean", jflag, "--stdin"], LEAN_DIR, env, src)
        lines = checked.splitlines()
        inspect_axioms(lines, names)

        observed = checked_run(["lean", jflag, "--stdin"], LEAN_DIR, env, examples_text)
        expected = (ROOT / "expected-examples.txt").read_text(encoding="utf-8")
        if observed != expected:
            raise SystemExit("Executable examples differ from expected-examples.txt\n" + observed)
        print(f"Matched {examples_text.count('#eval')} executable examples", flush=True)

        for name in sorted(ENDPOINTS):
            print(lines[names.index(name)], flush=True)

    print(f"Checked axiom dependencies of {len(names)} named public theorems.", flush=True)
    print(
        f"Required endpoints present: {len(ENDPOINTS)} "
        f"({len(BASELINE_ENDPOINTS)} baseline + {len(EXTENSION_ENDPOINTS)} extension)",
        flush=True,
    )


if __name__ == "__main__":
    main()
