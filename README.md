# Cold self-gravitating matter in three dimensions past the first shell crossing

Paper: *Cold self-gravitating matter in three dimensions past the first shell crossing* ([doi:10.5281/zenodo.25401573](https://doi.org/10.5281/zenodo.25401573)).

Julius Chandler, XTT. The results, proofs and Lean formalisation in the paper and in this repository were produced by AI systems in research directed by the author at XTT.

Cold matter starts with one velocity at each point. Its density grows without bound as streams are about to cross for the first time. For the gravitational Vlasov–Poisson equation on the three-dimensional torus and an open dense set of smooth initial velocity potentials, the paper proves that the solution continues past the first crossing (Theorem A(i)), that it is unique among regular sheets and among weak solutions whose density is at most a constant times its own (A(ii), (iii)), and that softened particles started on a cubic lattice converge to it (A(iv)). Theorem B proves that the set of admissible potentials is open and dense.

Lean 4 proves both theorems in full. One theorem collects them, with no hypotheses:

```lean
ColdSheet.Three.coldMatter :
  ∃ (Γ : Potential) (K : Field), IsGreen Γ K ∧ FirstCrossing K ∧ TheoremA K ∧ TheoremB K
```

`IsGreen Γ K` says that Γ is the mean-zero Green function of the torus and K = −∇Γ, with the local form and bounds of Section 2. `FirstCrossing K` says that every smooth nonconstant datum has a positive finite first crossing time, at which the minimum of the Jacobian tends to zero. The definitions are in [Base.lean](ColdSheet/Three/Base.lean) and [Defs.lean](ColdSheet/Three/Defs.lean), the statements in [Statement.lean](ColdSheet/Three/Statement.lean).

## Build

With [elan](https://github.com/leanprover/elan) installed, run at the repository root:

```sh
lake exe cache get
lake build
lake env lean Axioms.lean
```

`Axioms.lean` checks the types of the main results and prints the axioms of each result in the table. [VERIFY.md](VERIFY.md) records the build, the axioms and a replay in the Lean kernel.

## Results

Names are in the namespace `ColdSheet.Three`, files in [ColdSheet/Three](ColdSheet/Three).

| Result in the paper | Lean declaration | File |
| --- | --- | --- |
| Theorems A and B, Green function, first crossing | `coldMatter` | [Main.lean](ColdSheet/Three/Main.lean) |
| Theorem A, for any kernel as in Section 2 | `theoremA` | [Main.lean](ColdSheet/Three/Main.lean) |
| Theorem B, for any kernel as in Section 2 | `theoremB` | [Main.lean](ColdSheet/Three/Main.lean) |
| A(i), (ii) and (iv) with position exponent 1/32, velocity exponent 1/64 | `theoremA_regular` | [Main.lean](ColdSheet/Three/Main.lean) |
| Green function and kernel (Section 2) | `greenExists` | [Kernel.lean](ColdSheet/Three/Kernel.lean) |
| Classical interval, finite crossing time (Section 4.1) | `classicalInterval`, `firstCrossing_complete` | [ClassicalInterval.lean](ColdSheet/Three/ClassicalInterval.lean), [Before/Continuation.lean](ColdSheet/Three/Before/Continuation.lean) |
| One zero of the determinant for each label; contacts counted in time (Section 5) | `Geometry.single_zero`, `Geometry.ball_count_full` | [Geometry/Single.lean](ColdSheet/Three/Geometry/Single.lean), [Geometry/FullCount.lean](ColdSheet/Three/Geometry/FullCount.lean) |
| Signed comparison of two contacts (Section 6) | `Geometry.paired_local` | [Paired/Complete.lean](ColdSheet/Three/Paired/Complete.lean) |
| Superposition principle used in Section 10 | `Weak.euclideanSuperposition` | [Superposition/Complete.lean](ColdSheet/Three/Superposition/Complete.lean) |
| Comparison with weak solutions on a short window (Sections 9, 10) | `Weak.window_estimate` | [Maximal/Result.lean](ColdSheet/Three/Maximal/Result.lean) |
| Force at one dyadic scale (Section 12) | `Density.root_scales` | [Density.lean](ColdSheet/Three/Density.lean) |

## Scope

- The formal proof differs from the printed one in places. For uniqueness among weak solutions it uses a second-moment comparison, so the general signed maximal estimate of Section 9 is not formalised. For openness it uses a weaker bound on the force at one scale, which is enough after integrating twice in time.
- Some intermediate theorems take hypotheses that are proved in other files or avoided by another route. None remains in the results above.
- The remarks outside Theorems A and B, such as the identification of the norm with that of $B^2_{\infty,1}$, are not formalised.

## Versions

- Lean toolchain: `leanprover/lean4:v4.32.0`
- mathlib: commit `81a5d257c8e410db227a6665ed08f64fea08e997`

## Licence

Apache 2.0; see `LICENSE`.
