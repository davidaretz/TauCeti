/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CategoricalEquivalence
public import TauCeti.AlgebraicTopology.Quasicategory.Final
import TauCeti.AlgebraicTopology.Quasicategory.EquivalenceCartesian
import TauCeti.AlgebraicTopology.Quasicategory.RightFibration.Whitehead
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# Categorical equivalences are final

A categorical equivalence `f : X ⟶ Y` of quasicategories is final
(`SSet.QCat.IsCategoricalEquivalence.isFinal`): for every vertex `y` of `Y`, the fibre product
`X ×_Y Y_{y/}` is weakly contractible.

Since `f` is essentially surjective, there is an equivalence `e : f x ⟶ y` for some vertex `x` of
`X`. Restriction of cocones from the coslice under `e` to those under its two ends is a trivial
fibration in both cases, so `y` may be replaced by `f x`
(`SSet.isWeaklyContractible_comma_iff_of_isEquivalence`). The map `X_{x/} ⟶ X ×_Y Y_{f x/}` induced
by `f` is a map of left fibrations over `X`. Its fibres `X_{x/} ×_X {z} ⟶ Y_{f x/} ×_Y {f z}` are
weak homotopy equivalences: this property of maps of quasicategories holds for identities and is
invariant under natural equivalence, so that it holds for both composites of `f` with a
quasi-inverse, and two out of six gives it for `f`. Hence `X ×_Y Y_{f x/}` is weakly contractible,
as `X_{x/}` is.

## References

* J. Lurie, *Higher Topos Theory*, Definition 4.1.1.1 and Theorem 4.1.3.1.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalClosed Simplicial

namespace SSet

variable {K X Y Z : SSet.{u}}

/-! ### Fibres over equivalent vertices -/

/-- Replacing the coslice `Y_{b/}` by the source of a trivial fibration `r : E ⟶ Y_{b/}` does not
change whether its fibre product with `f` is weakly contractible. -/
private lemma isWeaklyContractible_iff_comma {f : K ⟶ Y} {b : Y _⦋0⦌} {E P : SSet.{u}}
    {r : E ⟶ coslice (const b : Δ[0] ⟶ Y)} (hr : (monomorphisms SSet.{u}).rlp r)
    {a : P ⟶ K} {c : P ⟶ E} {q : E ⟶ Y} (hq : r ≫ coslice.π _ = q) (sq : IsPullback a c f q) :
    IsWeaklyContractible P ↔ IsWeaklyContractible (comma f b) := by
  subst hq
  have w : a ≫ f = (c ≫ r) ≫ coslice.π _ := by rw [sq.w, Category.assoc]
  have h : IsPullback ((comma.isPullback f b).lift a (c ≫ r) w) c (comma.toCoslice f b) r :=
    .of_right (by simpa using sq) (by simp) (comma.isPullback f b)
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback h.flip hr)
  exact isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    ((comma.isPullback f b).lift a (c ≫ r) w)

/-- For equivalent vertices `y` and `y'` of a quasicategory `Y`, the fibre products `K ×_Y Y_{y/}`
and `K ×_Y Y_{y'/}` of a map `f : K ⟶ Y` are weakly contractible together. -/
lemma isWeaklyContractible_comma_iff_of_isEquivalence [Quasicategory Y] (f : K ⟶ Y)
    {y y' : Y _⦋0⦌} {e : Edge y y'} (he : e.IsEquivalence) :
    IsWeaklyContractible (comma f y) ↔ IsWeaklyContractible (comma f y') := by
  -- Compare both with the fibre product with the coslice under `e`.
  let p : Δ[1] ⟶ Y := yonedaEquiv.symm e.edge
  have h₁ : stdSimplex.δ 1 ≫ p ≫ 𝟙 Y = const y := by
    rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, yonedaEquiv_symm_zero]
  have h₀ : stdSimplex.δ 0 ≫ p ≫ 𝟙 Y = const y' := by
    rw [Category.comp_id, stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, yonedaEquiv_symm_zero]
  have k₁ : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 1) (𝟙 Y) h₁) := by
    generalize (const y : Δ[0] ⟶ Y) = q at h₁
    obtain rfl : stdSimplex.δ 1 ≫ p = q := by simpa using h₁
    exact (Edge.isEquivalence_iff_rlp_coslice_map e).1 he
  have k₀ : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 0) (𝟙 Y) h₀) := by
    generalize (const y' : Δ[0] ⟶ Y) = q at h₀
    obtain rfl : stdSimplex.δ 0 ≫ p = q := by simpa using h₀
    have h : (stdSimplex.δ 0 : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
        const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const]
      decide +revert
    exact coslice.rlp_map_of_rightAnodyneExtensions _ (h ▸ rightAnodyneExtensions_const_last 1)
  have sq := IsPullback.of_hasPullback f (coslice.π p)
  rw [← isWeaklyContractible_iff_comma k₁ (coslice.map_π _ _ _) sq,
    isWeaklyContractible_iff_comma k₀ (coslice.map_π _ _ _) sq]

/-! ### Maps inducing weak homotopy equivalences on the fibres of coslices -/

/-- The square of coslice projections attached to a map `f : X ⟶ Y`. -/
private lemma cosliceSq (f : X ⟶ Y) (p : Δ[0] ⟶ X) {q : Δ[0] ⟶ Y} (h : 𝟙 _ ≫ p ≫ f = q) :
    CommSq (coslice.map (𝟙 _) f h) (coslice.π p) (coslice.π q) f :=
  ⟨coslice.map_π _ _ _⟩

/-- `f : X ⟶ Y` induces weak homotopy equivalences `X_{x/} ×_X {z} ⟶ Y_{f x/} ×_Y {f z}`. -/
private def IsCosliceEquivalence (f : X ⟶ Y) : Prop :=
  ∀ (p : Δ[0] ⟶ X) (q : Δ[0] ⟶ Y) (h : 𝟙 _ ≫ p ≫ f = q) (z : X _⦋0⦌),
    IsWeakHomotopyEquivalence (fiber.mapOfCommSq (cosliceSq f p h) z)

namespace IsCosliceEquivalence

private lemma id (X : SSet.{u}) : IsCosliceEquivalence (𝟙 X) := by
  intro p q h z
  obtain rfl : p = q := by simpa using h
  have : fiber.mapOfCommSq (cosliceSq (𝟙 X) p h) z = 𝟙 (fiber (coslice.π p) z : SSet) := by
    rw [← cancel_mono (fiber (coslice.π p) z).ι]
    exact (fiber.mapOfCommSq_ι _ _).trans (by simp)
  rw [this]
  infer_instance

private lemma mapOfCommSq_comp (f : X ⟶ Y) (g : Y ⟶ Z) {p : Δ[0] ⟶ X} {q : Δ[0] ⟶ Y}
    {r : Δ[0] ⟶ Z} (h : 𝟙 _ ≫ p ≫ f = q) (h' : 𝟙 _ ≫ q ≫ g = r) (h'' : 𝟙 _ ≫ p ≫ f ≫ g = r)
    (z : X _⦋0⦌) :
    fiber.mapOfCommSq (cosliceSq (f ≫ g) p h'') z =
      fiber.mapOfCommSq (cosliceSq f p h) z ≫ fiber.mapOfCommSq (cosliceSq g q h') (f.app _ z) := by
  rw [fiber.mapOfCommSq_comp, ← cancel_mono (fiber (coslice.π r) ((f ≫ g).app _ z)).ι]
  refine (fiber.mapOfCommSq_ι _ _).trans (Eq.trans ?_ (fiber.mapOfCommSq_ι _ _).symm)
  simp [coslice.map_comp]

private lemma of_rlp_monomorphisms {g : X ⟶ Y} (hg : (monomorphisms SSet.{u}).rlp g) :
    IsCosliceEquivalence g := by
  intro p q h z
  obtain rfl : p ≫ g = q := by simpa using h
  let l := pullback.lift (coslice.π p) (coslice.map (q := p ≫ g) (𝟙 _) g h)
    (coslice.map_π _ _ _).symm
  have hl : l ≫ pullback.fst _ _ = coslice.π p := pullback.lift_fst _ _ _
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map l hl z)
      (coslice.rlp_monomorphisms_lift hg p))
  have sq := (IsPullback.of_hasPullback g (coslice.π (p ≫ g))).flip
  have e : fiber.mapOfCommSq (cosliceSq g p h) z =
      fiber.map l hl z ≫ (fiber.isoOfIsPullback sq z).hom := by
    rw [← cancel_mono (fiber (coslice.π (p ≫ g)) (g.app _ z)).ι]
    simp [l]
  rw [e]
  infer_instance

private lemma comp_iff (f : X ⟶ Y) {g : Y ⟶ Z} (hg : (monomorphisms SSet.{u}).rlp g) :
    IsCosliceEquivalence (f ≫ g) ↔ IsCosliceEquivalence f := by
  refine ⟨fun H p q h z ↦ ?_, fun H p r h z ↦ ?_⟩
  · have h₁ := H p (q ≫ g) (by simp [← h]) z
    rw [mapOfCommSq_comp f g h (by simp)] at h₁
    have := of_rlp_monomorphisms hg q (q ≫ g) (by simp) (f.app _ z)
    exact .of_postcomp (fiber.mapOfCommSq (cosliceSq f p h) z)
      (fiber.mapOfCommSq (cosliceSq g q (q := q ≫ g) (Category.id_comp _)) (f.app _ z))
  · rw [mapOfCommSq_comp f g (q := p ≫ f) (by simp) (by simpa using h)]
    have := H p (p ≫ f) (by simp) z
    have := of_rlp_monomorphisms hg (p ≫ f) r (by simpa using h) (f.app _ z)
    infer_instance

private lemma iff_of_isEquivalence [Quasicategory Y] {F G : ((ihom X).obj Y) _⦋0⦌} {α : Edge F G}
    (hα : α.IsEquivalence) :
    IsCosliceEquivalence (ihomObj₀Equiv X Y F) ↔ IsCosliceEquivalence (ihomObj₀Equiv X Y G) := by
  obtain ⟨H, hF, hG⟩ := exists_isom_factorization_of_isEquivalence α hα
  rw [hF, hG, comp_iff _ (isom.rlp_evalAt 0), comp_iff _ (isom.rlp_evalAt 1)]

private lemma of_comp_of_comp {f : X ⟶ Y} {g : Y ⟶ X} (hfg : IsCosliceEquivalence (f ≫ g))
    (hgf : IsCosliceEquivalence (g ≫ f)) : IsCosliceEquivalence f := by
  intro p q h z
  have h₁ := hfg p (q ≫ g) (by simp [← h]) z
  have h₂ := hgf q ((q ≫ g) ≫ f) (by simp) (f.app _ z)
  rw [mapOfCommSq_comp f g h (by simp)] at h₁
  rw [mapOfCommSq_comp g f (q := q ≫ g) (by simp) (by simp)] at h₂
  have := IsWeakHomotopyEquivalence.of_comp_of_comp (fiber.mapOfCommSq (cosliceSq f p h) z)
    (fiber.mapOfCommSq (cosliceSq g q (q := q ≫ g) (Category.id_comp _)) (f.app _ z))
    (fiber.mapOfCommSq (cosliceSq f (q ≫ g) (q := (q ≫ g) ≫ f) (Category.id_comp _)) _)
  exact .of_postcomp (fiber.mapOfCommSq (cosliceSq f p h) z)
    (fiber.mapOfCommSq (cosliceSq g q (q := q ≫ g) (Category.id_comp _)) (f.app _ z))

/-- The fibre product `X ×_Y Y_{f x/}` is weakly contractible, being weakly equivalent over `X` to
`X_{x/}`. -/
private lemma isWeaklyContractible_comma [Quasicategory X] [Quasicategory Y] {f : X ⟶ Y}
    (hf : IsCosliceEquivalence f) (x : X _⦋0⦌) : IsWeaklyContractible (comma f (f.app _ x)) := by
  have h : 𝟙 _ ≫ (const x : Δ[0] ⟶ X) ≫ f = const (f.app _ x) := by simp
  let l := (comma.isPullback f (f.app _ x)).lift (coslice.π _) (coslice.map (𝟙 _) f h)
    (coslice.map_π _ _ _).symm
  have hl : l ≫ comma.π f _ = coslice.π _ := (comma.isPullback f _).lift_fst _ _ _
  have hfib (z : X _⦋0⦌) : IsWeakHomotopyEquivalence (fiber.map l hl z) := by
    let e := fiber.isoOfIsPullback (comma.isPullback f (f.app _ x)).flip z
    have h₁ : fiber.map l hl z ≫ e.hom = fiber.mapOfCommSq (cosliceSq f _ h) z := by
      rw [← cancel_mono (fiber (coslice.π _) (f.app _ z)).ι]
      simp [l, e]
    have h₂ := hf _ _ h z
    rw [← h₁] at h₂
    exact .of_postcomp _ e.hom
  obtain ⟨T, i, a, b, -, -, -, ha, -, hb⟩ :=
    LeftFibration.exists_trivial_graph_factorization hl hfib
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms ha
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms hb
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence b).1
    ((isWeaklyContractible_iff_of_isWeakHomotopyEquivalence a).2 inferInstance)

end IsCosliceEquivalence

namespace QCat.IsCategoricalEquivalence

variable {X Y : QCat.{u}}

private lemma isCosliceEquivalence_iff_of_iso {f g : X ⟶ Y} (e : f ≅ g) :
    IsCosliceEquivalence f.hom ↔ IsCosliceEquivalence g.hom := by
  obtain ⟨α, hα⟩ := exists_isEquivalence_of_iso e
  simpa only [Equiv.apply_symm_apply] using IsCosliceEquivalence.iff_of_isEquivalence hα

/-- **A categorical equivalence of quasicategories is final.** -/
theorem isFinal {f : X ⟶ Y} (hf : IsCategoricalEquivalence f) : IsFinal f.hom := by
  rw [isFinal_iff]
  intro y
  obtain ⟨x, α, hα⟩ := hf.exists_isEquivalence y
  rw [← isWeaklyContractible_comma_iff_of_isEquivalence f.hom hα]
  obtain ⟨e, rfl⟩ := (isCategoricalEquivalence_iff_exists_equivalence f).1 hf
  exact (IsCosliceEquivalence.of_comp_of_comp (g := e.inv.hom)
    ((isCosliceEquivalence_iff_of_iso e.unit).1 (.id X.obj))
    ((isCosliceEquivalence_iff_of_iso e.counit).2 (.id Y.obj))).isWeaklyContractible_comma x

end QCat.IsCategoricalEquivalence

end SSet
