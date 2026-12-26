/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Final.Colimit
import TauCeti.AlgebraicTopology.Quasicategory.Limit.Edge

/-!
# Colimits of constant diagrams

The map `K ⟶ Δ[0]` is final exactly when `K` is weakly contractible
(`SSet.isFinal_from_iff_isWeaklyContractible`), because its only comma simplicial set is `K`
itself. Hence for weakly contractible `K` and a vertex `x` of a quasicategory, the constant cocone
at `x` is a colimit cocone of the constant diagram `K ⟶ C` at `x`
(`SSet.coslice.isColimit_constCocone`).

Weak contractibility cannot be omitted: for `K` empty, the constant cocone at `x` is a colimit
cocone exactly when `x` is initial.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.4.4.10.
-/

public section

universe u

open CategoryTheory Limits Simplicial

namespace SSet

variable {K C : SSet.{u}}

/-- The comma simplicial set of `K ⟶ Δ[0]` is `K`. -/
private lemma isIso_comma_π (b : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsIso (comma.π (stdSimplex.isTerminalObj₀.from K) b) := by
  have : IsIso (coslice.π (const b : Δ[0] ⟶ Δ[0])) :=
    isIso_of_isTerminal (coslice.isTerminal _ stdSimplex.isTerminalObj₀)
      stdSimplex.isTerminalObj₀ _
  exact (comma.isPullback _ b).isIso_fst_of_isIso

/-- The map `K ⟶ Δ[0]` is final exactly when `K` is weakly contractible. -/
theorem isFinal_from_iff_isWeaklyContractible :
    IsFinal (stdSimplex.isTerminalObj₀.from K) ↔ IsWeaklyContractible K := by
  have h (b : (Δ[0] : SSet.{u}) _⦋0⦌) := isIso_comma_π (K := K) b
  rw [isFinal_iff]
  refine ⟨fun hK ↦ ?_, fun _ b ↦ .of_iso (asIso (comma.π _ b)).symm⟩
  have := hK (stdSimplex.obj₀Equiv.symm 0)
  exact .of_iso (asIso (comma.π (stdSimplex.isTerminalObj₀.from K) (stdSimplex.obj₀Equiv.symm 0)))

namespace coslice

variable (K) in
/-- The constant cocone at `x` under the constant diagram `K ⟶ C` at `x`. -/
noncomputable def constCocone (x : C _⦋0⦌) : (coslice (const x : K ⟶ C)) _⦋0⦌ :=
  (map (stdSimplex.isTerminalObj₀.from K) (𝟙 C) (by simp)).app _ (idVertex x)

/-- The vertex of the constant cocone at `x` is `x`. -/
-- Not `@[simp]`: `SSet.coslice.π_app` rewrites the left-hand side.
lemma π_app_constCocone (x : C _⦋0⦌) :
    (π (const x : K ⟶ C)).app _ (constCocone K x) = x := by
  rw [constCocone, ← NatTrans.comp_app_apply, map_π, Category.comp_id, π_app_idVertex]

/-- **For weakly contractible `K`, the constant cocone at `x` is a colimit cocone** of the constant
diagram `K ⟶ C` at `x`. -/
theorem isColimit_constCocone [Quasicategory C] [IsWeaklyContractible K] (x : C _⦋0⦌) :
    IsColimit (const x : K ⟶ C) (constCocone K x) :=
  (isColimit_map_iff_of_isFinal (isFinal_from_iff_isWeaklyContractible.2 ‹_›) _ _).2
    ((isColimit_iff _).2 (isInitialVertex_idVertex x))

end coslice

end SSet
