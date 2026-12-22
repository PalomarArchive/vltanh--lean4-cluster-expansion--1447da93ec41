# ClusterExpansion

[![Lean Action CI](https://github.com/vltanh/lean4-cluster-expansion/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/vltanh/lean4-cluster-expansion/actions/workflows/lean_action_ci.yml)

A Lean 4 library of Mayer's theory of the imperfect gas, for classical particles with a repulsive pair
interaction in continuous space:

- sums over connected and two-connected graphs, and their recursions;
- Mayer's two theorems: the expansion of the pressure in powers of the activity, by connected graphs,
  and in powers of the density, by two-connected graphs (the virial expansion);
- the convergence of these expansions for repulsive interactions;
- the limit of large systems with periodic boundary conditions, for the grand canonical and the
  canonical ensemble, and the virial expansion of the equation of state.

**Status.** Every result below is proved, and no theorem takes an unproved result as a hypothesis. The
library builds with no `sorry` and no axiom beyond Lean's standard [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and
[`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound); [`scripts/Audit.lean`](scripts/Audit.lean) checks this for every declaration and fails
otherwise.

**Not formalized.**

- interactions that are attractive at some distance (stable potentials, with a constant `B > 0`);
- complex activities, and the analyticity of the pressure;
- an explicit range of densities for the virial expansion: the theorems have some `v₀ > 0`;
- interactions of infinite range in the limit of large systems, and containers with walls;
- the limit of the pressure of the finite systems: the theorems differentiate the limit of
  `log (Z_N / N!) / N`, and do not say that the derivatives for finite `N` converge to its derivative.

## Results

`X` is a commutative group with an invariant measure `μ`, for example `ℝ^D` or a periodic cube. The
interaction is given by Mayer's function `h = exp (-u / kT) - 1`, even, measurable and with values in
`[-1, 0]`. `C` is the integral of `|h|`: for hard bodies, the volume that one body excludes for the
centre of another. `c_n` and `D_n` are the integrals of the sums over the connected and the
two-connected graphs on `n` particles, one of them at the origin.

### Graphs

For weights `f e` of the edges in a commutative ring.

| Lean | Statement |
| --- | --- |
| [`SimpleGraph.pairProd_eq_sum_weight`](ClusterExpansion/Graph/Component.lean#L71) | the product of `1 + f e` over the pairs of points of `S` is the sum of the weights of the graphs on `S` |
| [`SimpleGraph.pairProd_eq_sum_connSum_mul`](ClusterExpansion/Graph/Component.lean#L198) | splitting off the component of a point |
| [`SimpleGraph.connSum_insert`](ClusterExpansion/Graph/Component.lean#L389) | splitting off a branch at a root of a connected graph |
| [`SimpleGraph.connSum_mul_prod_sub_one`](ClusterExpansion/Graph/Block.lean#L659) | a connected graph that stays connected without its root is a two-connected graph that contains the root, with a connected graph hanging from each of its other points |

### Expansions

| Lean | Statement |
| --- | --- |
| [`RepulsiveInteraction.integral_abs_connSum_le`](ClusterExpansion/Integral/Recursion.lean#L276) | the integral of the absolute value of the sum over the connected graphs on `n + 1` particles is at most `(n + 1)^{n - 1} Cⁿ` |
| [`RepulsiveInteraction.derivative_partitionSeries`](ClusterExpansion/Series/Formal.lean#L263) | Mayer's first theorem, for formal power series: `Ξ' = \|X\| p' Ξ`, that is `Ξ = exp (\|X\| p)`, for the grand partition function `Ξ = ∑ Z_N z^N / N!` and `p = ∑ c_n z^n / n!` |
| [`RepulsiveInteraction.densitySeries_eq`](ClusterExpansion/Series/Formal.lean#L316) | `ρ = z exp (∑_{m ≥ 1} D_{m+1} ρ^m / m!)` for the density `ρ = z p'` |
| [`RepulsiveInteraction.pressureSeries_eq`](ClusterExpansion/Series/Formal.lean#L349) | Mayer's second theorem, for formal power series: `p = ρ - ∑_{k ≥ 2} (k - 1) / k! D_k ρ^k` |
| [`RepulsiveInteraction.summable_density`](ClusterExpansion/Series/Convergent.lean#L230) | the series of the pressure and the density converge absolutely for `e C \|z\| < 1` |
| [`RepulsiveInteraction.log_partitionFunction`](ClusterExpansion/Series/Convergent.lean#L341) | for `0 ≤ z` and `e C z < 1` the grand partition function is positive and its logarithm is `\|X\| p (z)` |
| [`RepulsiveInteraction.exists_virial_remainder`](ClusterExpansion/Series/Convergent.lean#L472) | at small activities the virial expansion holds with a remainder of the order of the first omitted term |

### Large systems

For an interaction of finite range on `ℝ^D`, and the same interaction on periodic cubes of side `L`.

| Lean | Statement |
| --- | --- |
| [`RepulsiveInteraction.clusterIntegral_periodization`](ClusterExpansion/Torus/Periodization.lean#L201) | `c_n` is the same on a cube that is large compared with `n` times the range |
| [`RepulsiveInteraction.tendsto_log_partitionFunction`](ClusterExpansion/Torus/GrandCanonical.lean#L43) | `log Ξ_L (z) / L^D` tends to `p (z)` for `e C z < 1` |
| [`RepulsiveInteraction.exists_tendsto_log_configIntegral`](ClusterExpansion/Torus/Canonical.lean#L475) | `log (Z_N / N!) / L^D` tends to `p (z) - ρ (z) log z` when `N / L^D` tends to `ρ (z)`, for small `z` |
| [`RepulsiveInteraction.exists_virial_expansion`](ClusterExpansion/Torus/Limit.lean#L70) | for a volume `v` per particle above some `v₀`, `log (Z_N / N!) / N` tends to a limit `F (v)`; its derivative `P (v)`, the pressure divided by `kT`, has the virial expansion in powers of `1 / v`, with a remainder of every order |

## Palomar

The headline theorems are packaged for the [Palomar registry](https://palomar-registry.org) as the
entry [`palomar/MayerExpansion/`](palomar/MayerExpansion), not submitted yet:

- [`Challenge.lean`](palomar/MayerExpansion/Challenge.lean) states the theorems, with `sorry` proofs and
  the definitions they need, importing only Mathlib;
- [`Solution.lean`](palomar/MayerExpansion/Solution.lean) proves the same statements from the library;
- [`comparator.json`](palomar/MayerExpansion/comparator.json) configures Comparator, which checks that
  the Solution proves the Challenge;
- `formalization.yaml` is the metadata.

The definitions in the Challenge are a copy of the marked block of
[`ClusterExpansion/Defs.lean`](ClusterExpansion/Defs.lean), made by
[`scripts/sync_challenge_defs.py`](scripts/sync_challenge_defs.py).

## Method

The statements are those of Mayer and Mayer (1940), Chapter 13. The arguments:

- **Mayer's first theorem.** The component of a fixed particle is split off: the exponential formula
  (Leroux, Theorem 1.2), as a recursion between `Z_{N+1}` and the `Z_k`. The book sums over the numbers
  of clusters of each size, and replaces the logarithm of a sum by that of its largest term, which needs
  nonnegative cluster integrals.
- **Convergence.** Splitting off a branch at the root of a connected graph bounds the cluster integrals
  by induction, with `|∏ (1 + a_i) - 1| ≤ ∑ |a_i|` for `a_i ∈ [-1, 0]` and an instance of Abel's
  binomial identity. The bound `(n + 1)^{n - 1} Cⁿ` is that
  of Penrose's tree-graph inequality for repulsive interactions, and gives Groeneveld's radius
  `1 / (e C)`.
- **Mayer's second theorem.** The decomposition of a connected graph at the block of its root gives the
  equation for `ρ / z` (Leroux, Theorem 1.3); the virial series then follows by comparing derivatives.
  The book counts the ways to build a connected graph from two-connected ones (its Appendix AX).
- **Virial expansion for small activities.** The density increases with the activity near zero, and the
  identity of formal series gives the remainder.
- **Large systems.** In the grand canonical ensemble, dominated convergence with the bound above: each
  cluster integral on a large periodic cube is that of the space. In the canonical ensemble, Chernoff's
  bound shows that the terms `Z_N z^N / N!` of the grand partition function are concentrated at
  `N ≈ ρ L^D`, and one more particle changes `Z_N / N!` by a bounded factor.

| Source | Read | Used for |
| --- | --- | --- |
| Mayer and Mayer (1940) | pp. 277–291, Appendix AX | the statements |
| Leroux (2004) | Sections 1.1 to 2.3 | the graph decompositions behind the two theorems |
| Procacci and Yuhjtman (2017) | Sections 1 to 3.1 | the tree-graph bound, for comparison: it is proved here by another argument |
| Groeneveld (1962), Penrose (1963), Ruelle (1963) | not read; through Procacci and Yuhjtman, and Michelen and Perkins | the radius `1 / (e C)` |

Full references: [`docs/REFERENCES.md`](docs/REFERENCES.md).

## Literature

- The theory began with Mayer (1937); the statements here are in the book of Mayer and Mayer (1940). Its
  derivation of the pressure from the largest term of a sum holds for nonnegative cluster integrals,
  while for hard bodies their signs alternate.
- The convergence of the expansion in the activity was proved by Groeneveld (1962) for repulsive
  interactions, and by Penrose and by Ruelle (1963) for stable ones. Lebowitz and Penrose (1964) deduced
  the convergence of the virial expansion, with an explicit range of densities, and the exchange of the
  limit of large systems with the derivative.
- Penrose's tree-graph identity gives the bound by the number of trees; Procacci and Yuhjtman (2017)
  prove it in general form. Fernández, Procacci and Scoppola (2007) have a larger radius for hard spheres.
- Pulvirenti and Tsagkarogiannis (2012) expand directly in the canonical ensemble. Jansen, Tate,
  Tsagkarogiannis and Ueltschi (2014) treat mixtures, with two-connected graphs from the dissymmetry
  theorem.
- Michelen and Perkins (2023) prove analyticity in a larger range without graphs, by a recursion for the
  density.

### Related formalizations

Search of 22 December 2026: GitHub, the Palomar registry, Mathlib's pull requests, the Archive of Formal
Proofs. Read as text, not built; no code of them is used.

| Project | Contents |
| --- | --- |
| [cluster-expansion-lean](https://github.com/24high/cluster-expansion-lean) (Lean 4) | abstract polymers on a finite set: the criteria of Kotecký and Preiss, Dobrushin, and Fernández and Procacci, the Penrose tree-graph bound, the limit of large systems |
| [Botge](https://github.com/MrewyOrg/Botge) (Lean 4) | the Penrose tree-graph inequality and the criterion of Kotecký and Preiss for finite polymer gases |
| [Mathlib, pull request 42888](https://github.com/leanprover-community/mathlib4/pull/42888) (open) | abstract polymers and the criterion of Kotecký and Preiss |
| [hs-virial-nbc-identity](https://github.com/ukiyois/hs-virial-nbc-identity) (Lean 4) | the cluster integrals of hard spheres as sums over spanning trees |
| [TauCeti](https://github.com/TauCetiProject/TauCeti) (Lean 4) | the exponential formula for labelled classes; blocks, cut vertices and the block-cut tree of a graph; finite Gibbs point processes |

The search found no formalization of the virial expansion by two-connected graphs, of the convergence of
Mayer's expansion for a gas in continuous space, or of the equality of the two ensembles for such a gas.

## Shorter proofs

| Result | Shorter argument | Status |
| --- | --- | --- |
| the bound of the cluster integrals | induction on the graph sum itself at fixed positions: `0 ≤ (-1)^{n-1} k(U) ≤ t(U)`, with `k` the sum over connected graphs and `t` the sum over trees of the products of the `\|f e\|`, by removing one vertex; it gives the alternating signs too | on paper, checked by enumeration for at most five points |
| the pressure in the limit of large systems | the recursion of Michelen and Perkins for the density, with no graphs, in a larger range of activities | on paper, in their article |

## Using the library

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1`, the module system. In a [`lakefile.toml`](lakefile.toml), with
`<commit>` replaced by the full hash of the commit to use:

```toml
[[require]]
name = "ClusterExpansion"
git = "https://github.com/vltanh/lean4-cluster-expansion"
rev = "<commit>"
```

Build with `lake build`; audit the axioms with `lake env lean scripts/Audit.lean`; run Comparator with
`lake env lake comparator --config=palomar/MayerExpansion/comparator.json`.

| Path | Contents |
| --- | --- |
| [`ClusterExpansion/Defs.lean`](ClusterExpansion/Defs.lean) | the definitions of the main statements |
| [`ClusterExpansion/Graph/`](ClusterExpansion/Graph) | sums over graphs, components, the block of a root |
| [`ClusterExpansion/Integral/`](ClusterExpansion/Integral) | integrals over the positions, the bound, the recursions |
| [`ClusterExpansion/Series/`](ClusterExpansion/Series) | Mayer's theorems for formal power series; the pressure and the density as functions |
| [`ClusterExpansion/Torus/`](ClusterExpansion/Torus) | periodic cubes and the limit of large systems |
| [`palomar/`](palomar) | the Palomar entry |
| [`scripts/`](scripts) | the audit and the checks of the documentation |

## Credits

- Maintained by The-Anh Vu-Le.
- Written by Claude (Opus 5.6, model `claude-opus-5-6`) in Claude Code.
- No person has reviewed the proofs; Lean has checked them.

## Licence

Apache 2.0 ([`LICENSE`](LICENSE)).
