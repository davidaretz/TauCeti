/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.Isom
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation

/-!
# Composition and cancellation of final maps

Let `f : K ⟶ L` be a final map into a quasicategory and `g : L ⟶ M` a map into a quasicategory.
Then `f ≫ g` is final exactly when `g` is (`SSet.IsFinal.comp_iff`). In particular final maps
between quasicategories compose (`SSet.IsFinal.comp`). Indeed, `f` is a right anodyne map followed
by a trivial fibration, and precomposition with either preserves and reflects finality.

Both targets have to be quasicategories, since `SSet.IsFinal` is defined through coslices, which
are only homotopically meaningful there.

* For `L` the spine `Λ[2, 1]` of `Δ[2]`, the inclusion of the vertices `0` and `2` into `L` is
  final, and so is the inclusion `L ⟶ Δ[2]`, but the composite is not: its fibre over the vertex
  `0` consists of two points.
* For `M` the spine `Λ[2, 1]`, the inclusion of the vertex `1` into `Δ[1]` is final, and so is the
  inclusion `Δ[1] ⟶ M` of the edge from `1` to `2`, but the composite, the inclusion of the
  vertex `2`, is not: no edge of `M` joins `0` to `2`.

There is no left cancellation: the inclusion `f` of the vertex `0` into `Δ[1]` is not final
(`SSet.stdSimplex.not_isFinal_const_zero`), although `g : Δ[1] ⟶ Δ[0]` and `f ≫ g = 𝟙 Δ[0]` are.

Finality of a map into a quasicategory depends only on its class up to natural equivalence
(`SSet.isFinal_iff_of_isEquivalence`): naturally equivalent maps `K ⟶ L` factor through a common
map from `K` to the quasicategory of equivalences of `L`, followed by the two evaluations, which
are trivial fibrations.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 4.1.1.3.
-/

public section

universe u

open CategoryTheory MorphismProperty MonoidalClosed Simplicial

namespace SSet

variable {K L M : SSet.{u}}

/-- **Right cancellation of final maps** (HTT Proposition 4.1.1.3): for a final map `f` into a
quasicategory, a map `g` out of it into a quasicategory is final exactly when `f ≫ g` is. -/
theorem IsFinal.comp_iff [Quasicategory L] [Quasicategory M] {f : K ⟶ L} (hf : IsFinal f)
    (g : L ⟶ M) : IsFinal (f ≫ g) ↔ IsFinal g := by
  obtain ⟨X, i, q, hi, hq, rfl⟩ := (isFinal_iff_exists_rightAnodyneExtensions_comp f).1 hf
  rw [Category.assoc, hi.isFinal_comp_iff, isFinal_precomp_iff_of_rlp_monomorphisms hq]

/-- Final maps into quasicategories compose. -/
theorem IsFinal.comp [Quasicategory L] [Quasicategory M] {f : K ⟶ L} {g : L ⟶ M}
    (hf : IsFinal f) (hg : IsFinal g) : IsFinal (f ≫ g) :=
  (hf.comp_iff g).2 hg

/-- **Finality is invariant under natural equivalence**: if two maps `F` and `G` from `K` to a
quasicategory `L` are joined by an equivalence of `Fun(K, L)`, one is final exactly when the other
is. -/
theorem isFinal_iff_of_isEquivalence [Quasicategory L] {F G : ((ihom K).obj L) _⦋0⦌}
    {α : Edge F G} (hα : α.IsEquivalence) :
    IsFinal (ihomObj₀Equiv K L F) ↔ IsFinal (ihomObj₀Equiv K L G) := by
  obtain ⟨H, hF, hG⟩ := exists_isom_factorization_of_isEquivalence α hα
  rw [hF, hG, isFinal_postcomp_iff_of_rlp_monomorphisms (isom.rlp_evalAt 0),
    isFinal_postcomp_iff_of_rlp_monomorphisms (isom.rlp_evalAt 1)]

end SSet
