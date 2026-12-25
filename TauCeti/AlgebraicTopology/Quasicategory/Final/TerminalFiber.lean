/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Basic
public import TauCeti.AlgebraicTopology.Quasicategory.Final
public import TauCeti.AlgebraicTopology.Quasicategory.VertexContraction
import TauCeti.AlgebraicTopology.Quasicategory.CoCartesian.Coslice
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.Quasicategory.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.BaseChange
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.DeformationRetract
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.PushoutProduct
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.LeftRight.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Slice
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.TrivialFibration

/-!
# The fibre of a coCartesian fibration over a terminal vertex is final

Let `p : E ⟶ B` be a coCartesian fibration of quasicategories and `b` a terminal vertex of `B`. The
inclusion `E_b ⟶ E` of the fibre over `b` is final (`SSet.CoCartesianFibration.isFinal_fiber_ι`), so
that colimits of diagrams on `E` can be computed on `E_b`. For an arbitrary vertex `b` of `B`,
applied to the base change of `p` to the slice `B_{/b}`, whose identity vertex is terminal, this
shows that `E_b ⟶ E ×_B B_{/b}` is final
(`SSet.CoCartesianFibration.isFinal_lift_const_sliceModelVertex`).

## Proof

We show that `E_b ×_E E_{x/}` is weakly contractible for every vertex `x` of `E`. It is the base
change of the left fibration `E_{x/} ⟶ E ×_B B_{p x/}` along `E_b × M ⟶ E ×_B B_{p x/}`, where `M`
is the fibre of `B_{p x/} ⟶ B` over `b`. As `b` is terminal, `M` is a contractible Kan complex, so
the inclusion of any vertex `u` of `M` is right anodyne, and so are its product with `E_b` and the
base change of this product along a left fibration. Hence it suffices to find one `u` such that the
fibre of `E_{x/} ⟶ B_{p x/}` over `u` is weakly contractible.

Let `f : x ⟶ x'` be a coCartesian edge over an edge from `p x` to `b`. For a cocone `w` under `p f`,
restriction along `f` gives trivial fibrations from the fibre of `E_{f/} ⟶ B_{p f/}` over `w` to the
corresponding fibres of `E_{x/}` and of `E_{x'/}`: to the first since `f` is coCartesian, and to the
second since the target of an edge is right anodyne. Choose `w` to restrict to the constant cocone
under `b`. The fibre of `E_{x'/}` is then the coslice of `E_b` under `x'`, which is weakly
contractible.

Finality fails for the fibre over an initial vertex: for the identity of `Δ[1]`, the fibre over `0`
is the inclusion of the vertex `0`, which is not final (`SSet.stdSimplex.not_isFinal_const_zero`).

## References

* J. Lurie, *Higher Topos Theory*, Theorem 4.1.3.1 and Lemma 4.1.3.2.
-/

public section

universe u

open CategoryTheory Limits MorphismProperty MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {E B : SSet.{u}}

/-- A commutative square whose comparison map `r` to the pullback is a trivial fibration induces
weak homotopy equivalences of fibres. -/
private lemma isWeaklyContractible_fiber_iff {X Y X' Y' : SSet.{u}} {q : X ⟶ Y}
    {q' : X' ⟶ Y'} {b : Y ⟶ Y'} {r : X ⟶ pullback q' b} (hr : r ≫ pullback.snd _ _ = q)
    (h : (monomorphisms SSet.{u}).rlp r) (y : Y _⦋0⦌) :
    IsWeaklyContractible (fiber q y : SSet) ↔
      IsWeaklyContractible (fiber q' (b.app _ y) : SSet) := by
  have := isWeakHomotopyEquivalence_of_rlp_monomorphisms
    ((monomorphisms SSet.{u}).rlp.of_isPullback (fiber.isPullback_map _ hr y) h)
  exact isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (fiber.map _ hr y ≫ (fiber.isoOfIsPullback (IsPullback.of_hasPullback q' b) y).hom)

private lemma isWeaklyContractible_fiber_restrict {A A' : SSet.{u}} (p : E ⟶ B) {j : A' ⟶ A}
    {k : A ⟶ E} {k' : A' ⟶ E} {l : A ⟶ B} {l' : A' ⟶ B} (hk : j ≫ k = k') (hl : 𝟙 _ ≫ k ≫ p = l)
    (hl' : 𝟙 _ ≫ k' ≫ p = l') (hj : j ≫ l ≫ 𝟙 B = l')
    (h : (monomorphisms SSet.{u}).rlp (coslice.restrictionMap j p k)) (w : (coslice l) _⦋0⦌) :
    IsWeaklyContractible (fiber (coslice.map (𝟙 _) p hl) w : SSet) ↔
      IsWeaklyContractible (fiber (coslice.map (𝟙 _) p hl')
        ((coslice.map j (𝟙 B) hj).app _ w) : SSet) := by
  subst hk
  obtain rfl : k ≫ p = l := by simpa using hl
  obtain rfl : j ≫ k ≫ p = l' := by simpa using hj
  exact isWeaklyContractible_fiber_iff (coslice.restrictionMap_snd j p k) h w

/-- The map `E_{k/} ⟶ E ×_B B_{k ≫ p/}` of an inner fibration `p` is a left fibration. -/
private lemma leftFibration_lift {A : SSet.{u}} (p : E ⟶ B) [InnerFibration p] (a : A ⟶ E)
    {c : A ⟶ B} (h : 𝟙 _ ≫ a ≫ p = c) :
    LeftFibration (pullback.lift (coslice.π a) (coslice.map (𝟙 A) p h)
      (coslice.map_π _ _ _).symm) := by
  obtain rfl : a ≫ p = c := by simpa using h
  let j := (⊥ : A.Subcomplex).ι
  let m := coslice.map (p := j ≫ a) (q := j ≫ a ≫ p) (𝟙 _) p (Category.id_comp _)
  let r := coslice.map (p := a ≫ p) (q := j ≫ a ≫ p) j (𝟙 B) (by simp)
  have := coslice.isIso_π (p := j ≫ a) Subcomplex.not_nonempty_bot
  have := coslice.isIso_π (p := j ≫ a ≫ p) Subcomplex.not_nonempty_bot
  have hs : IsPullback (pullback.fst m r ≫ coslice.π (j ≫ a)) (pullback.snd m r) p
      (coslice.π (a ≫ p)) := by
    rw [← Category.comp_id (coslice.π (a ≫ p)),
      ← coslice.map_π j (𝟙 B) (q := j ≫ a ≫ p) (by simp)]
    exact (IsPullback.of_hasPullback m r).paste_horiz (.of_horiz_isIso ⟨(coslice.map_π _ _ _).symm⟩)
  have heq : coslice.restrictionMap j p a ≫ hs.isoPullback.hom =
      pullback.lift (coslice.π a) (coslice.map (q := a ≫ p) (𝟙 A) p h)
        (coslice.map_π _ _ _).symm := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, hs.isoPullback_hom_fst]
      exact (coslice.restrictionMap_fst_assoc j p a _).trans
        ((coslice.map_π _ _ _).trans (Category.comp_id _))
    · rw [Category.assoc, hs.isoPullback_hom_snd, pullback.lift_snd]
      exact coslice.restrictionMap_snd j p a
  rw [← heq]
  exact ⟨leftFibrations.comp_mem _ _ (mem_leftFibrations _) (mem_leftFibrations _)⟩

section

variable (p : E ⟶ B) {b : B _⦋0⦌} (x : E _⦋0⦌)

/-- The projection of the coslice `E_{x/}` to `B_{p x/}`. -/
private noncomputable abbrev cosliceProj :
    coslice (const x : Δ[0] ⟶ E) ⟶ coslice (const (p.app _ x) : Δ[0] ⟶ B) :=
  coslice.map (𝟙 _) p (by simp)

variable {p x}

/-- A commutative square of monomorphisms over a map `ℓ` is a pullback square when maps to its
base which land in one corner factor through the other. -/
private lemma isPullback_of_mono {P A D W : SSet.{u}} {g : P ⟶ A} {t : P ⟶ D} {θ : A ⟶ W}
    {ℓ : D ⟶ W} [Mono t] [Mono θ] (w : g ≫ θ = t ≫ ℓ)
    (h : ∀ ⦃Z : SSet.{u}⦄ (a : Z ⟶ A) (d : Z ⟶ D), a ≫ θ = d ≫ ℓ → ∃ l : Z ⟶ P, l ≫ t = d) :
    IsPullback g t θ ℓ := by
  choose l hl using h
  exact .of_isLimit (PullbackCone.IsLimit.mk w (fun s ↦ l _ _ s.condition)
    (fun s ↦ by rw [← cancel_mono θ, Category.assoc, w, reassoc_of% hl, s.condition])
    (fun s ↦ hl _ _ _) fun s m _ hm ↦ by rw [← cancel_mono t, hm, hl])

/-- For a terminal vertex `b`, the inclusion of a vertex into the space of edges from `y` to `b` is
right anodyne, since this space is a contractible Kan complex. -/
private lemma rightAnodyneExtensions_const_fiber [Quasicategory B] (hb : B.IsTerminalVertex b)
    (y : B _⦋0⦌) (v : (fiber (coslice.π (const y : Δ[0] ⟶ B)) b : SSet) _⦋0⦌) :
    rightAnodyneExtensions
      (const v : Δ[0] ⟶ (fiber (coslice.π (const y : Δ[0] ⟶ B)) b : SSet)) := by
  let M : SSet.{u} := fiber (coslice.π (const y : Δ[0] ⟶ B)) b
  have hM : (monomorphisms SSet.{u}).rlp (stdSimplex.isTerminalObj₀.from M) := by
    let e := (fiber.isPullback (coslice.π (const y : Δ[0] ⟶ B)) b).flip.isoIsPullback _ _
      (comma.isPullback (const b : Δ[0] ⟶ B) y)
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from M)
      (e.hom ≫ stdSimplex.isTerminalObj₀.from _),
      cancel_left_of_respectsIso (monomorphisms SSet.{u}).rlp e.hom]
    exact hb.rlp_monomorphisms_comma_const _
  have : Quasicategory M := inferInstance
  have h : (const v : Δ[0] ⟶ M) ≫ stdSimplex.isTerminalObj₀.from M = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have : Mono (const v : Δ[0] ⟶ M) := mono_of_mono_fac h
  rw [← isFinal_iff_rightAnodyneExtensions, ← isFinal_postcomp_iff_of_rlp_monomorphisms hM, h]
  exact (rightAnodyneExtensions.id_mem _).isFinal

/-- The fibre product `E_b ×_E E_{x/}` is the base change of the left fibration
`ℓ : E_{x/} ⟶ E ×_B B_{p x/}` along the inclusion `θ` of the product of `E_b` with the space of
edges from `p x` to `b`. -/
private lemma exists_isPullback_comma (p : E ⟶ B) [InnerFibration p] (b : B _⦋0⦌) (x : E _⦋0⦌) :
    ∃ (ℓ : coslice (const x : Δ[0] ⟶ E) ⟶ pullback p (coslice.π (const (p.app _ x) : Δ[0] ⟶ B)))
      (θ : (fiber p b : SSet) ⊗ (fiber (coslice.π (const (p.app _ x) : Δ[0] ⟶ B)) b : SSet) ⟶
        pullback p (coslice.π _)) (g : comma (fiber p b).ι x ⟶ (fiber p b : SSet) ⊗ _),
      LeftFibration ℓ ∧ Mono θ ∧ IsPullback g (comma.toCoslice _ x) θ ℓ ∧
        ℓ ≫ pullback.fst _ _ = coslice.π _ ∧ ℓ ≫ pullback.snd _ _ = cosliceProj p x ∧
        θ ≫ pullback.fst _ _ = fst _ _ ≫ (fiber p b).ι ∧
        θ ≫ pullback.snd _ _ = snd _ _ ≫ (fiber (coslice.π _) b).ι := by
  let i := (fiber p b).ι
  let m := (fiber (coslice.π (const (p.app _ x) : Δ[0] ⟶ B)) b).ι
  obtain ⟨ℓ, hℓ, hℓ₁, hℓ₂⟩ : ∃ ℓ : coslice (const x : Δ[0] ⟶ E) ⟶ pullback p (coslice.π _),
      LeftFibration ℓ ∧ ℓ ≫ pullback.fst _ _ = coslice.π _ ∧
        ℓ ≫ pullback.snd _ _ = cosliceProj p x :=
    ⟨_, leftFibration_lift p _ _, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  obtain ⟨θ, hθ₁, hθ₂⟩ : ∃ θ : (fiber p b : SSet) ⊗ _ ⟶ pullback p (coslice.π _),
      θ ≫ pullback.fst _ _ = fst _ _ ≫ i ∧ θ ≫ pullback.snd _ _ = snd _ _ ≫ m :=
    ⟨pullback.lift (fst _ _ ≫ i) (snd _ _ ≫ m) (by
      rw [Category.assoc, Category.assoc, fiber.ι_comp, fiber.ι_comp, comp_const, comp_const]),
      pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have : Mono θ := ⟨fun a a' h ↦ by
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, hθ₁, ← cancel_mono i] using h =≫ pullback.fst _ _
    · simpa only [Category.assoc, hθ₂, ← cancel_mono m] using h =≫ pullback.snd _ _⟩
  have : Mono (comma.toCoslice i x) := (comma.isPullback i x).mono_snd_of_mono
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : comma i x ⟶ (fiber p b : SSet) ⊗ _,
      g ≫ fst _ _ = comma.π i x ∧ g ≫ snd _ _ ≫ m = comma.toCoslice i x ≫ cosliceProj p x :=
    ⟨lift (comma.π i x) (fiber.lift (comma.toCoslice i x ≫ cosliceProj p x) _ b (by
      rw [Category.assoc, coslice.map_π, ← (comma.isPullback i x).w_assoc, fiber.ι_comp,
        comp_const])), lift_fst _ _, by rw [lift_snd_assoc, fiber.lift_ι]⟩
  refine ⟨ℓ, θ, g, hℓ, ‹_›, isPullback_of_mono (pullback.hom_ext ?_ ?_) fun Z a d h ↦
    ⟨(comma.isPullback i x).lift (a ≫ fst _ _) d ?_, (comma.isPullback i x).lift_snd _ _ _⟩,
    hℓ₁, hℓ₂, hθ₁, hθ₂⟩
  · rw [Category.assoc, Category.assoc, hθ₁, hℓ₁, reassoc_of% hg₁, (comma.isPullback i x).w]
  · rw [Category.assoc, Category.assoc, hθ₂, hℓ₂, hg₂]
  · simpa only [Category.assoc, hθ₁, hℓ₁] using h =≫ pullback.fst _ _

/-- Let `b` be a terminal vertex. If the cocones under `x` over one given cocone with cone point
`b` are weakly contractible, so are all cocones under `x` with cone point in the fibre over `b`. -/
private lemma isWeaklyContractible_comma_fiber [Quasicategory B] [InnerFibration p]
    (hb : B.IsTerminalVertex b) (u : (coslice (const (p.app _ x) : Δ[0] ⟶ B)) _⦋0⦌)
    (hu : (coslice.π _).app _ u = b)
    [IsWeaklyContractible (fiber (cosliceProj p x) u : SSet)] :
    IsWeaklyContractible (comma (fiber p b).ι x) := by
  obtain ⟨ℓ, θ, g, hℓ, hθ, sq, hℓ₁, hℓ₂, hθ₁, hθ₂⟩ := exists_isPullback_comma p b x
  let c : Δ[0] ⟶ (fiber (coslice.π (const (p.app _ x) : Δ[0] ⟶ B)) b : SSet) :=
    const ⟨u, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simpa using hu)⟩
  -- The fibre over `u` is the base change of `E_b ×_E E_{x/}` along the right anodyne map
  -- `E_b × {u} ⟶ E_b × M`, where `M` is the space of edges from `p x` to `b`.
  have hc := (rightAnodyneExtensions_const_fiber hb (p.app _ x) _ :
    rightAnodyneExtensions c).whiskerLeft (fiber p b : SSet)
  have : Mono ((fiber p b : SSet) ◁ c) :=
    anodyneExtensions_le_monomorphisms _ (rightAnodyneExtensions_le_anodyneExtensions _ hc)
  let H := fiber (cosliceProj p x) u
  let g' : (H : SSet) ⟶ (fiber p b : SSet) ⊗ Δ[0] := lift (fiber.lift (H.ι ≫ coslice.π _) p b (by
    have hπ : coslice.π _ ≫ p = cosliceProj p x ≫ coslice.π _ := (coslice.map_π _ _ _).symm
    rw [Category.assoc, hπ, fiber.ι_comp_assoc, const_comp, hu])) (stdSimplex.isTerminalObj₀.from _)
  obtain ⟨θ', hθ'⟩ : ∃ θ', θ' = (fiber p b : SSet) ◁ c ≫ θ := ⟨_, rfl⟩
  have : Mono θ' := hθ' ▸ mono_comp _ _
  have h₁ : θ' ≫ pullback.fst _ _ = fst _ _ ≫ (fiber p b).ι := by
    rw [hθ', Category.assoc, hθ₁, whiskerLeft_fst_assoc]
  have h₂ : θ' ≫ pullback.snd _ _ = const u := by
    rw [hθ', Category.assoc, hθ₂, whiskerLeft_snd_assoc, const_comp, comp_const]
    rfl
  have sq' : IsPullback g' H.ι θ' ℓ := isPullback_of_mono
    (pullback.hom_ext
      (by rw [Category.assoc, Category.assoc, h₁, hℓ₁, lift_fst_assoc, fiber.lift_ι])
      (by rw [Category.assoc, Category.assoc, h₂, hℓ₂, comp_const, fiber.ι_comp]))
    fun Z a d h ↦ ⟨fiber.lift d _ u (by
      simpa only [Category.assoc, h₂, hℓ₂, comp_const] using (h =≫ pullback.snd _ _).symm),
      fiber.lift_ι _ _ _ _⟩
  let s := sq.lift (g' ≫ (fiber p b : SSet) ◁ c) H.ι (by rw [Category.assoc, ← hθ', sq'.w])
  have hs : IsPullback g' s ((fiber p b : SSet) ◁ c) g :=
    .of_bot (by rw [sq.lift_snd, ← hθ']; exact sq') (sq.lift_fst _ _ _).symm sq
  have : LeftFibration g := .of_isPullback sq.flip
  have := (rightAnodyneExtensions_le_anodyneExtensions _
    (rightAnodyneExtensions.of_isPullback hs hc)).isWeakHomotopyEquivalence
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence s).1 inferInstance

end

/-- The coslice of the fibre `E_b` under `x` is the fibre of `E_{x/} ⟶ B_{b/}` over a constant
cocone, so the latter is weakly contractible. -/
private lemma exists_isWeaklyContractible_fiber (p : E ⟶ B) (x : E _⦋0⦌) :
    ∃ w : (coslice (const (p.app _ x) : Δ[0] ⟶ B)) _⦋0⦌, (coslice.π _).app _ w = p.app _ x ∧
      IsWeaklyContractible (fiber (cosliceProj p x) w : SSet) := by
  let b := p.app _ x
  let x' : (fiber p b : SSet) _⦋0⦌ := ⟨x, mem_fiber_of_app_eq_map _ _ _ (𝟙 _) (by simp [b])⟩
  let T := coslice (𝟙 Δ[0] : Δ[0] ⟶ Δ[0])
  have hT : IsTerminal T := coslice.isTerminal _ stdSimplex.isTerminalObj₀
  let v : T _⦋0⦌ := yonedaEquiv (hT.from Δ[0])
  let c : T ⟶ coslice (const b : Δ[0] ⟶ B) := coslice.map (𝟙 _) (const b) (by simp)
  let q : coslice (const x' : Δ[0] ⟶ (fiber p b : SSet)) ⟶ T :=
    coslice.map (𝟙 _) (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have sq : IsPullback (coslice.map (𝟙 _) (fiber p b).ι (by simp [x'])) q (cosliceProj p x) c :=
    coslice.isPullback_map (fiber.isPullback p b) _ _ _ _
  refine ⟨c.app _ v, ?_, ?_⟩
  · have := ConcreteCategory.congr_hom (congr_app (coslice.map_π (𝟙 _) (const b : Δ[0] ⟶ B)
      (by simp : 𝟙 _ ≫ 𝟙 _ ≫ const b = const b)) (Opposite.op ⦋0⦌)) v
    exact this.trans (by simp [b])
  · have : IsIso (const v : Δ[0] ⟶ T) := isIso_of_isTerminal stdSimplex.isTerminalObj₀ hT _
    have : IsIso (fiber q v).ι := (fiber.isPullback q v).isIso_fst_of_isIso
    have : IsWeaklyContractible (fiber q v : SSet) :=
      .of_iso (asIso (fiber q v).ι).symm
    exact .of_iso (fiber.isoOfIsPullback sq v)

/-- **The inclusion of the fibre of a coCartesian fibration over a terminal vertex is final.** -/
theorem CoCartesianFibration.isFinal_fiber_ι [Quasicategory B] (p : E ⟶ B) [CoCartesianFibration p]
    {b : B _⦋0⦌} (hb : B.IsTerminalVertex b) : IsFinal (fiber p b).ι := by
  rw [isFinal_iff]
  intro x
  -- Choose a coCartesian edge `f : x ⟶ x'` over an edge to `b`.
  obtain ⟨e⟩ := hb.nonempty_edge (p.app _ x)
  obtain ⟨x', f, hf, hfe⟩ := CoCartesianFibration.exists_isCoCartesian_lift (p := p) e
  obtain rfl : p.app _ x' = b := by rw [← (f.map p).tgt_eq, hfe, e.tgt_eq]
  obtain ⟨w', hw', hx'⟩ := exists_isWeaklyContractible_fiber p x'
  let k : Δ[1] ⟶ E := yonedaEquiv.symm f.edge
  have k₁ : stdSimplex.δ 1 ≫ k = const x := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq, yonedaEquiv_symm_zero]
  have k₀ : stdSimplex.δ 0 ≫ k = const x' := by
    rw [stdSimplex.δ_comp_yonedaEquiv_symm, f.tgt_eq, yonedaEquiv_symm_zero]
  have l₁ : stdSimplex.δ 1 ≫ (k ≫ p) ≫ 𝟙 B = const (p.app _ x) := by
    rw [Category.comp_id, reassoc_of% k₁, const_comp]
  have l₀ : stdSimplex.δ 0 ≫ (k ≫ p) ≫ 𝟙 B = const (p.app _ x') := by
    rw [Category.comp_id, reassoc_of% k₀, const_comp]
  have hδ : rightAnodyneExtensions (stdSimplex.δ 0 : Δ[0] ⟶ (Δ[1] : SSet.{u})) := by
    have h : (stdSimplex.δ 0 : Δ[0] ⟶ (Δ[1] : SSet.{u})) =
        const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_const]
      decide +revert
    exact h ▸ rightAnodyneExtensions_const_last 1
  -- Extend `f` by a cocone with cone point `b` which restricts to `w'` at `x'`.
  have hr : (monomorphisms SSet.{u}).rlp (coslice.map (stdSimplex.δ 0) (𝟙 B) l₀) := by
    generalize (const (p.app _ x') : Δ[0] ⟶ B) = q at l₀
    obtain rfl : stdSimplex.δ 0 ≫ k ≫ p = q := by simpa using l₀
    exact coslice.rlp_map_of_rightAnodyneExtensions _ hδ
  obtain ⟨w, rfl⟩ := app_surjective_of_rlp_monomorphisms hr _ w'
  rw [← isWeaklyContractible_fiber_restrict p k₀ (Category.id_comp _) _ l₀
      (coslice.rlp_restrictionMap _ hδ p k),
    isWeaklyContractible_fiber_restrict p k₁ (Category.id_comp _) (by simp) l₁
      ((Edge.isCoCartesian_iff_rlp_restrictionMap f p).1 hf)] at hx'
  refine isWeaklyContractible_comma_fiber hb ((coslice.map (stdSimplex.δ 1) (𝟙 B) l₁).app _ w) ?_
  rw [← hw', ← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, coslice.map_π, coslice.map_π]

/-- **For a coCartesian fibration `p : E ⟶ B` and any vertex `b` of `B`, the map
`E_b ⟶ E ×_B B_{/b}` into the fibre product with the slice over `b`, given by the identity of `b`,
is final.** Hence colimits of diagrams on `E ×_B B_{/b}` can be computed on the fibre `E_b`. -/
theorem CoCartesianFibration.isFinal_lift_const_sliceModelVertex [Quasicategory B] (p : E ⟶ B)
    [CoCartesianFibration p] (b : B _⦋0⦌) :
    IsFinal (pullback.lift (fiber p b).ι (const (sliceModelVertex b))
      (by rw [fiber.ι_comp, const_sliceModelVertex_sliceModelπ]) :
      (fiber p b : SSet) ⟶ pullback p (sliceModelπ B b)) := by
  have := quasicategory_of_innerFibration (sliceModelπ B b)
  have sq := IsPullback.of_hasPullback p (sliceModelπ B b)
  have : CoCartesianFibration (pullback.snd p (sliceModelπ B b)) := .of_isPullback sq
  -- The map is the inclusion of the fibre over the terminal vertex of the slice.
  let e := fiber.isoOfIsPullbackOfEq sq (sliceModelπ_app_sliceModelVertex b)
  have h : pullback.lift (fiber p b).ι (const (sliceModelVertex b))
      (by rw [fiber.ι_comp, const_sliceModelVertex_sliceModelπ]) =
      e.inv ≫ (fiber (pullback.snd p (sliceModelπ B b)) (sliceModelVertex b)).ι := by
    rw [Iso.eq_inv_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, fiber.isoOfIsPullbackOfEq_hom_ι]
    · rw [Category.assoc, pullback.lift_snd, comp_const, fiber.ι_comp]
  rw [h, isFinal_precomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact isFinal_fiber_ι _ (isTerminalVertex_sliceModelVertex b)

end SSet
