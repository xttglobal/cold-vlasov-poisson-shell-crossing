# Verification record

Checked on 18 December 2026 UTC using Lean 4.32.0 and mathlib `81a5d257c8e410db227a6665ed08f64fea08e997`. The copy of this repository had no build output of its own. Mathlib was supplied prebuilt at that pinned revision.

## Sources

The SHA-256 of the sorted list of SHA-256 sums of every `.lean` file, the lakefile, `lake-manifest.json` and `lean-toolchain` is `38ccbe6f12d411a70b954f27c5cda180e7381e93968a8a1d357e631461d102f7`. To reproduce it, run the following command at the repository root:

```sh
find . -path ./.lake -prune -o -type f \( -name '*.lean' -o -name 'lakefile.*' -o -name 'lake-manifest.json' -o -name 'lean-toolchain' \) -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

## Build

`lake build` succeeded with 3900 jobs, including the dependencies. All 593 project modules were built. The only warning is a linter note about an unused section variable at `ColdSheet/Three/Avoid/Residual.lean:46`.

## Axioms

`lake env lean Axioms.lean` reports that each of the 13 declarations listed there depends only on `propext`, `Classical.choice` and `Quot.sound`. The file also checks that `coldMatter` has the type stated in the paper and that `firstCrossing_complete`, `theoremA` and `theoremB` hold for any kernel with the properties of Section 2.

```
'ColdSheet.Three.coldMatter' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.greenExists' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.firstCrossing_complete' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.theoremA' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.theoremB' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.classicalInterval' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.theoremA_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Geometry.single_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Geometry.ball_count_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Geometry.paired_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Weak.euclideanSuperposition' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Weak.window_estimate' depends on axioms: [propext, Classical.choice, Quot.sound]
'ColdSheet.Three.Density.root_scales' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Kernel replay

`lake env leanchecker -v`, given the names of all 593 project modules, replayed every one of them in the Lean kernel and exited with code 0. It took 1312 s on one core.

## Source scan

Outside comments, the project sources contain no `sorry`, `admit`, `axiom` declaration, `native_decide`, `implemented_by` or `@[extern]`.
