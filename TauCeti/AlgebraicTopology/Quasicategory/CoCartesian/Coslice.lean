/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Coslice
import TauCeti.AlgebraicTopology.SimplicialSet.Op.Faces
import TauCeti.AlgebraicTopology.SimplicialSet.TrivialFibration

/-!
# CoCartesian edges through coslices

An edge `f : x ⟶ y` of `E` is coCartesian for `p : E ⟶ B` exactly when the map of coslices
`E_{f/} ⟶ E_{x/} ×_{B_{p x/}} B_{p f/}`, which restricts a cocone under `f` to `x` and pushes it
forward along `p`, is a trivial fibration (`SSet.Edge.isCoCartesian_iff_rlp_restrictionMap`). This
is dual to `SSet.Edge.isCartesian_iff`. CoCartesian edges are defined through the slices of the
opposite simplicial set, and the criterion reindexes these slices along `Δ[n]ᵒᵖ ≅ Δ[n]`.

## References

* J. Lurie, *Higher Topos Theory*, Remark 2.4.1.4 and Definition 2.4.2.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty Simplicial

namespace SSet

variable {E B : SSet.{u}}

/-- Reindexing the shapes of a relative slice map along isomorphisms does not change whether it is a
trivial fibration. -/
private lemma rlp_restrictionMap_iff_of_iso {K K' L L' X S : SSet.{u}} {i : L ⟶ K} {i' : L' ⟶ K'}
    (a : L' ⟶ L) (c : K' ⟶ K) [IsIso a] [IsIso c] (h : i' ≫ c = a ≫ i) (p : X ⟶ S) (σ : K ⟶ X) :
    (monomorphisms SSet.{u}).rlp (slice.restrictionMap i p σ) ↔
      (monomorphisms SSet.{u}).rlp (slice.restrictionMap i' p (c ≫ σ)) := by
  let f₁ : slice (i ≫ σ) ⟶ slice (i' ≫ c ≫ σ) :=
    slice.map a (𝟙 X) (by rw [Category.comp_id, reassoc_of% h])
  let f₂ : slice (σ ≫ p) ⟶ slice ((c ≫ σ) ≫ p) := slice.map c (𝟙 S) (by simp)
  let f₃ : slice (i ≫ σ ≫ p) ⟶ slice (i' ≫ (c ≫ σ) ≫ p) :=
    slice.map a (𝟙 S) (by rw [Category.comp_id, Category.assoc, reassoc_of% h])
  let m := pullback.map (slice.map (𝟙 L) p (by simp) : slice (i ≫ σ) ⟶ slice (i ≫ σ ≫ p))
    (slice.map i (𝟙 S) (by simp) : slice (σ ≫ p) ⟶ _)
    (slice.map (𝟙 L') p (by simp) : slice (i' ≫ c ≫ σ) ⟶ slice (i' ≫ (c ≫ σ) ≫ p))
    (slice.map i' (𝟙 S) (by simp) : slice ((c ≫ σ) ≫ p) ⟶ _) f₁ f₂ f₃
    (by exact slice.hom_ext (by simp [f₁, f₃]))
    (by 
      apply slice.hom_ext
      simp [f₂, f₃, h])
  have : IsIso m := inferInstance
  let e : slice σ ⟶ slice (c ≫ σ) := slice.map c (𝟙 X) (by simp)
  have hm : slice.restrictionMap i p σ ≫ m = e ≫ slice.restrictionMap i' p (c ≫ σ) := by
    apply pullback.hom_ext
    · calc
        _ = slice.restrictionMap i p σ ≫ pullback.fst _ _ ≫ f₁ :=
          (Category.assoc _ _ _).trans (congrArg _ (pullback.lift_fst _ _ _))
        _ = slice.map i (𝟙 X) (by simp) ≫ f₁ := slice.restrictionMap_fst_assoc _ _ _ _
        _ = e ≫ slice.map i' (𝟙 X) (by simp) := slice.hom_ext (by simp [e, f₁, h])
        _ = _ := ((Category.assoc _ _ _).trans
          (congrArg _ (slice.restrictionMap_fst i' p (c ≫ σ)))).symm
    · calc
        _ = slice.restrictionMap i p σ ≫ pullback.snd _ _ ≫ f₂ :=
          (Category.assoc _ _ _).trans (congrArg _ (pullback.lift_snd _ _ _))
        _ = slice.map (𝟙 K) p (by simp) ≫ f₂ := slice.restrictionMap_snd_assoc _ _ _ _
        _ = e ≫ slice.map (𝟙 K') p (by simp) := slice.hom_ext (by simp [e, f₂])
        _ = _ := ((Category.assoc _ _ _).trans
          (congrArg _ (slice.restrictionMap_snd i' p (c ≫ σ)))).symm
  rw [← cancel_right_of_respectsIso (monomorphisms SSet.{u}).rlp _ m, hm,
    cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp e]

/-- An edge `f : x ⟶ y` of `E` is `p`-coCartesian exactly when the map of coslices
`E_{f/} ⟶ E_{x/} ×_{B_{p x/}} B_{p f/}` is a trivial fibration. -/
theorem Edge.isCoCartesian_iff_rlp_restrictionMap {x y : E _⦋0⦌} (f : Edge x y) (p : E ⟶ B) :
    f.IsCoCartesian p ↔ (monomorphisms SSet.{u}).rlp
      (coslice.restrictionMap (stdSimplex.δ 1) p (yonedaEquiv.symm f.edge)) := by
  let g : Δ[1] ⟶ E := yonedaEquiv.symm f.edge
  have hg : (stdSimplex.opIso ⦋1⦌).inv ≫ opFunctor.map g = yonedaEquiv.symm (opEquiv f).edge := by
    rw [stdSimplex.opIso_inv_comp_opFunctor_map_yonedaEquiv_symm, opEquiv_edge]
  have hδ : (stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) ≫ (stdSimplex.opIso.{u} ⦋1⦌).inv =
      (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (stdSimplex.δ 1) :=
    stdSimplex.δ_comp_opIso_inv 0
  rw [isCoCartesian_iff_isCartesian_opEquiv, isCartesian_iff, ← hg,
    ← rlp_restrictionMap_iff_of_iso _ _ hδ, ← rlp_monomorphisms_opFunctor_map_iff]
  exact (monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff
    (coslice.opSliceRestrictionMapArrowIso (stdSimplex.δ 1) p g)

end SSet
