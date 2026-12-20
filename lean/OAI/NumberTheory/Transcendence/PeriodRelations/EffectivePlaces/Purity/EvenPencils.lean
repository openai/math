module

public import OAI.NumberTheory.Transcendence.Deep.Weil.NodeSpec
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity.Pencils
-- Reuse the pencil geometry construction and square support lemmas.
import all OAI.NumberTheory.Transcendence.Deep.Weil.PencilGeometry
import all OAI.NumberTheory.Transcendence.Deep.Weil.PencilSections
import all OAI.NumberTheory.Transcendence.Deep.Weil.PencilSquare

/-!
# Pencil geometry in arbitrary characteristic and even dimension

Two changes to `Deep.Weil.PencilGeometry`:

1. Replace `char ≠ 2` in the generic Morse perturbation theorem by
   even relative dimension, using the local model
   `∑ xᵢ yᵢ` in place of `∑ xᵢ²`.
2. Record that the two maps into the union `U` are the canonical
   ones. Needed in the weak Lefschetz calculation in lieu of hard
   Lefschetz.

Below we adapt the original proofs with these changes, reusing the
remaining lemmas. We work directly over an algebraically closed field.
-/

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity
open SFT
open Deep.Weil.Pencil hiding Geometry

variable {k : Type} [Field k]

section
open Filter Limits Scheme.Hom Scheme.pt

-- As Geo.Smooth.Difference (morse_sum_sq)
lemma morse_split {X S : Scheme.{0}} {f : X ⟶ S} {p : X.pt k}
    {ι : Type} [Fintype ι] (z : ι ⊕ ι → X.Raw)
    (c : f.Chart p.support (fun i ↦ z i p.support))
    (hz : ∀ i, p.eval (z i) = 0) :
    f.Morse p (∑ i, z (.inl i) * z (.inr i)) := by
  classical
  have D (i) :
      f.derivRaw z i (∑ j, z (.inl j) * z (.inr j)) p.support = z i.swap p.support := by
    cases i <;> simp [derivRaw_mul, c.derivRaw_coord z]
  rw [c.morse_iff z, c.critical_iff z]
  constructor
  · intro i
    rw [p.eval_congr (D i), hz]
  · intro v hv
    refine c.formal.unramCoord.ext_tangent fun i ↦ ?_
    change v.raw (z i) = 0
    rw [← i.swap_swap, ← v.raw_congr (D i.swap)]
    exact hv _

variable {X : SchFT k} {ι : Type} [Fintype ι]
local notation "V" => Params ι k

-- As Geo.Smooth.Perturb
lemma exists_morse (P : Perturbation ι X) (hr : X.Renders P.h)
    (he : ∀ x, Even (X.π.rdim x)) [Smooth X.π] (x : X.ratPt) :
    ∃ s : (V).ratPt, X.π.Morse x.val (P.fiber (Params.coord s)) := by
  obtain ⟨n,hn⟩ := he x.val.support
  obtain ⟨z, _, hz, hzx⟩ := (X.π.smoothAt _).exists_chart_eval_zero x.val
    (fun a ↦ ⟨Sp.raw a, by simp [x.property]⟩) hn
  let w := z ∘ finSumFinEquiv
  have model := morse_split w (hz.reindex _) (fun _ ↦ hzx _)
  let g := ∑ i, w (.inl i) * w (.inr i)
  obtain ⟨c, hc⟩ := hr.jet x (g x.val.support - P.g x.val.support)
  refine ⟨Params.mkPt _ c, (hz.morse_congr_cube z ?_).mp model⟩
  rw [ker_evalOs_eq_maximalIdeal, Params.coord_mkPt, Perturbation.fiber, Pi.add_apply, ← sub_sub]
  exact hc

section
variable {P : Perturbation ι X}

lemma exists_etale {P : Perturbation ι X} (M : P.Model) (hr : X.Renders P.h)
    (h2 : ∀ x, Even (X.π.rdim x)) [Smooth X.π] (x : X.ratPt) :
    ∃ z : M.C.ratPt, M.p.pt z = x ∧ M.f.hom.EtaleAt z.val.support := by
  obtain ⟨s, h⟩ := exists_morse P hr h2 x
  obtain ⟨z, rfl, rfl⟩ := M.exists_pt x s h.critical
  exact ⟨z, rfl, (M.etaleAt_iff _).mpr h⟩

variable [IsAlgClosed k] [Smooth X.π]

lemma dense_etale (M : P.Model) (hr : X.Renders P.h) (h2 : ∀ x, Even (X.π.rdim x)) :
    Dense {z | M.f.hom.EtaleAt z} := by
  refine dense_iff_inter_open.mpr fun D hD hne ↦ ?_
  obtain ⟨z, hz⟩ := exists_ratPt_mem hne hD.isLocallyClosed
  obtain ⟨z', e, hz'⟩ := exists_etale M hr h2 (M.p.pt z)
  have he : IsOpen {z | M.f.hom.EtaleAt z} :=
    isOpen_iff_mem_nhds.mpr fun _ ↦ EtaleAt.eventually
  obtain ⟨w, _, h⟩ := M.meet_fiber z z' e.symm hD he hz hz'
  exact ⟨_, h⟩

/-- Generic Morse perturbation theorem. -/
theorem simple_morse (P : Perturbation ι X) (hr : X.Renders P.h) (h2 : ∀ x, Even (X.π.rdim x)) :
    ∃ U : (V).X.Opens, Dense (U : Set (V).X) ∧
      ∀ s : (V).ratPt, s.val.support ∈ U → X.SimpleMorse (P.fiber (Params.coord s)) := by
  obtain ⟨M⟩ := P.exists_model
  exact M.shrink hr (dense_etale M hr h2)

end

-- As Geo.Proj.Renders
lemma generally_simple_morse_perturbation [IsAlgClosed k] [Smooth X.π]
    (P : Perturbation ι X) (hr : X.Renders P.h) (h2 : ∀ x, Even (X.π.rdim x)) :
    ∀ᶠ c in generalCoefficients ι k, X.SimpleMorse (P.fiber c) := by
  obtain ⟨U,hd,hU⟩ := simple_morse P hr h2
  let x : Sp (MvPolynomial ι k) := genericPoint _
  have : Nonempty (Params ι k).X := ⟨x⟩
  obtain ⟨y,hy⟩ := hd.nonempty
  filter_upwards [(tendsto_eval_support y).eventually (U.isOpen.mem_nhds hy)] with c hc
  rw [← Params.coord_mkPt (Sp.pt (.id k)) c]
  apply hU
  rw [← Sp.pt_toRingHom (Params.mkPt _ c).val, Params.toRingHom,
    Sp.toRingHom_pt, Params.coord_mkPt]
  exact hc

lemma generally_simple_morse [IsAlgClosed k] [Smooth X.π]
    {h : ι → X.X.Raw} (hr : X.Renders h)
    (reg : ∀ i, X.X.RegOn Set.univ (h i)) (h2 : ∀ x, Even (X.π.rdim x)) :
    ∀ᶠ c in generalCoefficients ι k, X.SimpleMorse (X.π.linCombo c h) := by
  let P : Perturbation ι X := ⟨0,h,X.X.regOn_zero _,reg⟩
  simpa [P,Perturbation.fiber] using generally_simple_morse_perturbation P hr h2

-- As Deep.Weil.PencilSections
private lemma generally_ratio [IsAlgClosed k] [Smooth X.π]
    {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (hs : PSpace.HasCoords g s)
    {h : (Fin 2 → ι) → X.X.Raw} (eh : ∀ j, h j = ∏ a, s (j a))
    {L : X.X.Line} (hr : ∀ j, L.Reg (h j))
    {t : X.X.Raw} (ht : L.Reg t) (h2 : ∀ x, Even (X.π.rdim x)) :
    ∀ᶠ c in generalCoefficients _ k, MorseRatio (Sp.pt (.id k)) (X.π.linCombo c h) t := by
  let U := X.X.unitOpen t
  let B := X.openSub U
  let i : B ⟶ X := X.openImm U
  have : Smooth B.π := by rw [← i.over]; infer_instance
  have : Mono (prod.lift B.π (i.hom ≫ g)) := by
    rw [← i.over]
    rw [← prod.comp_lift]; infer_instance
  have tu (x : B.X) : IsUnit (i.hom.rawMap t x) :=
    (i.hom.isUnit_rawMap ..).mpr (ht.mem_unitOpen.mp x.property)
  let u := B.X.rinv (i.hom.rawMap t)
  have render : B.Renders (fun j ↦ i.hom.rawMap (h j) * u) := by
    simp_rw [eh, map_prod]
    exact renders_quadratic (hs.comp i.hom) _ fun x ↦
      IsUnit.of_mul_eq_one _ ((mul_comm ..).trans (Scheme.mul_rinv (tu x)))
  have he (x : B.X) : Even (B.π.rdim x) := by
    have et := i.hom.etaleAt x
    rw [← i.over, et.smoothAt.rdim_comp (X.π.smoothAt _), et.rdim, zero_add]
    exact h2 _
  filter_upwards [generally_simple_morse render (fun j x _ ↦
    ((hr j).pull i.hom x).mul_rinv (ht.pull i.hom x) (tu x)) he] with c hc
  refine simple_open U ?_ _ ?_
  · change B.SimpleMorse (i.hom.rawMap _)
    rw [map_mul, rawMap_rinv, X.π.rawMap_linCombo' c h i.hom B.π i.over,
      ← B.π.linCombo_mul]
    exact hc
  · intro x hx
    exact ht.mem_unitOpen.mpr ((isUnit_map_iff x.val.evalOs _).mp (isUnit_iff_ne_zero.mpr hx))

private lemma exists_pair_field [IsAlgClosed k] [Smooth X.π]
    {g : X.X ⟶ PSpace ι} [Mono (prod.lift X.π g)]
    {s : ι → X.X.Raw} (hs : PSpace.HasCoords g s)
    {h : (Fin 2 → ι) → X.X.Raw} (eh : ∀ j, h j = ∏ a, s (j a))
    {L : X.X.Line} (hr : ∀ j, L.Reg (h j))
    (h2 : ∀ x, Even (X.π.rdim x)) :
    ∃ c d, GoodPair (Sp.pt (.id k)) (X.π.linCombo c h) (X.π.linCombo d h) := by
  have hj (x : X.X) : X.π.JetSeparatesAt x h := by
    rw [funext eh]; exact (hs.jetSeparatesAt X.π x).pow (by decide)
  have first : X.π.SNC (fun _ : Empty ↦ ⊥) := snc_empty.mpr inferInstance
  -- Choose denominator `t` by Bertini.
  obtain ⟨d,I,eI,snc⟩ := (first.bertini (LineBundle.reg_zero L) hr hj).exists
  let t := X.π.linCombo d h
  have ht : L.Reg t := X.π.reg_sum_spCoord hr d
  -- Simultaneously impose the Morse condition and Bertini
  -- for the numerator against t.
  obtain ⟨c,hm,J,eJ,both⟩ := ((generally_ratio hs eh hr ht h2).and
    (snc.bertini (LineBundle.reg_zero L) hr hj)).exists
  refine ⟨c,d,?_,hm⟩
  intro x a b
  simp only [zero_add] at eI eJ
  obtain ⟨v,hv⟩ := transverse_snc both (fun j ↦ j.elim (X.π.linCombo c h) (fun _ ↦ t))
    (by rintro (_ | (_ | j)); exact eJ; exact eI; cases j)
    x.val (fun j ↦ j.elim a (fun _ ↦ b))
  exact ⟨v, hv none, hv (some none)⟩

lemma exists_pair [IsAlgClosed k]
    (X : SchFT k) [IsProjective X.π] [Smooth X.π] (he : ∀ x, Even (X.π.rdim x)) :
    ∃ (L : X.X.Line) (r t : X.X.Raw), L.IsVeryAmple X.π ∧ L.Reg r ∧ L.Reg t ∧
      GoodPair (Sp.pt (.id k)) r t := by
  obtain ⟨L,hL⟩ := IsProjective.exists_isVeryAmple X.π
  obtain ⟨ι,_,s,hs,hg⟩ := LineBundle.isVeryAmple_iff.mp hL
  let := Fintype.ofFinite ι
  let h (j : Fin 2 → ι) := ∏ a, s (j a)
  have hr (j) : (L ^ 2).Reg (h j) := by
    unfold h
    rw [pow_two, Fin.prod_univ_two]
    exact (hs.reg _).mul (hs.reg _)
  obtain ⟨c,d,pair⟩ := exists_pair_field hs.hasCoords (fun _ ↦ rfl) hr he
  exact ⟨_,_,_,hL.pow (by decide), X.π.reg_sum_spCoord hr c, X.π.reg_sum_spCoord hr d, pair⟩

end
-- As PencilSquare; strengthen union_square to remember ambient arrows.
section
variable {S : Scheme.{0}} {A D L B Y Z : SFT S}

private lemma union_square [IsAffine S]
    {i : Y ⟶ D} (cut : AffineCut i)
    {r s : A ⟶ D} {g : D ⟶ L}
    {f : B ⟶ Y} {j k : B ⟶ A} {p q : Z ⟶ Y}
    (hrs : IsPullback r s g g)
    (hj : IsPullback f j i r) (hk : IsPullback f k i s)
    (hpq : IsPullback p q (i ≫ g) (i ≫ g)) :
    ∃ (U : SFT S) (u : U ⟶ A) (v w : B ⟶ U) (a b : Z ⟶ B),
      AffineCut u ∧ IsProperExcision v.hom w.hom ∧ IsPullback a b v w ∧
      v ≫ u = j ∧ w ≫ u = k := by
  have := cut.closed
  have : IsClosedImmersion j.hom :=
    MorphismProperty.of_isPullback (isPullback_hom hj) this
  have : IsClosedImmersion k.hom :=
    MorphismProperty.of_isPullback (isPullback_hom hk) cut.closed
  obtain ⟨a,b,hab⟩ := cross_square hrs hj hk hpq
  obtain ⟨U,v,w,u,hu,rfl,rfl,h⟩ := exists_union j k
  refine ⟨U,u,v,w,a,b,⟨hu, ?_⟩, ?_, ?_, rfl, rfl⟩
  case refine_2 =>
    have := isClosedImmersion_of_comp v u (by assumption)
    have := isClosedImmersion_of_comp w u (by assumption)
    exact .of_closed_cover _ _ h
  case refine_3 =>
    have := mono_of_hom u
    refine .of_right ?_ ?_ (.of_horiz_isIso_mono (fst := 𝟙 B) (g := u) ⟨Category.id_comp _⟩)
    · simpa
    · rw [← cancel_mono u, Category.assoc, Category.assoc, hab.w]
  have e : (Set.range u.hom) =
      r.hom ⁻¹' Set.range i.hom ∪ s.hom ⁻¹' Set.range i.hom := by
    have ej : Set.range (v ≫ u).hom = r.hom ⁻¹' Set.range i.hom := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback (isPullback_hom hj) Set.univ
    have ek : Set.range (w ≫ u).hom = s.hom ⁻¹' Set.range i.hom := by
      simpa only [Set.preimage_univ, Set.image_univ] using
        Scheme.image_preimage_eq_of_isPullback (isPullback_hom hk) Set.univ
    have h' : Set.range v.hom ∪ Set.range w.hom = Set.univ := Set.eq_univ_of_forall h
    rw [← ej, ← ek]
    change _ = Set.range (u.hom ∘ v.hom) ∪ Set.range (u.hom ∘ w.hom)
    rw [Set.range_comp, Set.range_comp, ← Set.image_union, h', Set.image_univ]
  convert! affine_pullback L.π (isPullback_hom hrs) cut.affine cut.affine
  apply SetLike.coe_injective
  change (u.hom.ker.support : Set A.X)ᶜ =
    (r.hom ⁻¹' (i.hom.ker.support : Set D.X))ᶜ ∩ (s.hom ⁻¹' (i.hom.ker.support : Set D.X))ᶜ
  rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker,
    u.hom.isClosedEmbedding.isClosed_range.closure_eq,
    i.hom.isClosedEmbedding.isClosed_range.closure_eq, e, Set.compl_union]

end

private lemma union_exists {X Y L Z : SchFT k}
    {i : Y ⟶ X.prod L} (cut : AffineCut i) {p q : Z ⟶ Y}
    (hpq : IsPullback p q (i ≫ snd _ _) (i ≫ snd _ _)) :
    ∃ (U : SchFT k) (u : U ⟶ (X.prod L).prod X) (v w : Y.prod X ⟶ U) (a b : Z ⟶ Y.prod X),
      AffineCut u ∧ IsProperExcision v.hom w.hom ∧ IsPullback a b v w ∧
      v ≫ u = prodMap i (𝟙 X) ∧
      w ≫ u = prodMap i (𝟙 X) ≫ reverse X L := by
  have h := cross_pb (snd X L) X
  have h' := cross_pb (i ≫ snd _ _) X
  refine union_square cut h (isPullback_of_hom (isPullback_prodMap_id i X).flip) ?_ hpq
  apply IsPullback.of_bot _ _ h.flip
  · convert! h' using 1
    exact prod_ext (by simp [reverse]) (by simp [reverse])
  · exact prod_ext (by simp [reverse]) (by simp [reverse])

theorem exists_setup_of_pencil
    {X Y Z : SchFT k} {d : ℕ}
    [IsProjective X.π] [Smooth Y.π] [IsProjective Z.π]
    {i : Y ⟶ X.prod (Line k)} (cut : AffineCut i)
    (dim : ∀ y : Y.X, Y.π.rdim y = d)
    {p q : Z ⟶ Y} (product : IsPullback p q (i ≫ snd _ _) (i ≫ snd _ _))
    (g : Resolution Z d) :
    ∃ s : Setup X d,
      s.u₁ ≫ s.iU = prodMap s.iY (𝟙 X) ∧
      s.u₂ ≫ s.iU = prodMap s.iY (𝟙 X) ≫ reverse X _ := by
  obtain ⟨U,iU,u₁,u₂,l₁,l₂,cutU,exc,pb,e₁,e₂⟩ := union_exists cut product
  have := projective_product X (Line k)
  have := projective_product (X.prod (Line k)) X
  exact ⟨{ g with
    Y := Y
    Z := Z
    U := U
    projY := cut.projective
    projZ := inferInstance
    projU := cutU.projective
    smoothY := inferInstance
    dimY := dim
    iY := i
    cutY := cut
    iU := iU
    cutU := cutU
    f := i ≫ snd _ _
    p₁ := p
    p₂ := q
    product := isPullback_hom product
    l₁ := l₁
    l₂ := l₂
    u₁ := u₁
    u₂ := u₂
    union_pb := isPullback_hom pb
    union_exc := exc }, e₁, e₂⟩
-- As PencilGeometry and PencilNodes
open Limits Scheme Scheme.Hom in
public theorem Geometry.assemblyStep [NodeResolution] : Geometry where
  setup {R} _ _ X _ _ d _ he hd := by
    let σ := RingHom.id R
    obtain ⟨M,r,t,hM,hr,ht,h⟩ := exists_pair X (fun x ↦ (hd x).symm ▸ he)
    have hj : ∀ x, (Line R).π.JetSeparatesAt x (PSpace.relX (Sp R)) := by
      have : Mono (Limits.prod.lift Limits.prod.fst Limits.prod.snd :
          (Sp R ⨯ PSpace (Fin 2)) ⟶ _) := by
        rw [Limits.prod.lift_fst_snd]; infer_instance
      exact (PSpace.hasCoords_relX _).jetSeparatesAt Limits.prod.fst
    obtain ⟨Y,i,cut,lefschetz,hy⟩ := exists_pencil (L := Line R) hM
      (PSpace.isVeryAmple_relO1 _ _) hr ht h (PSpace.reg_relX _) hj d hd
      (fun _ ↦ by rw [PSpace.rdim_rel, Nat.card_fin])
    have := projective_product X (Line R)
    have := cut.projective
    have := IsProjective.isProper Y.π
    have all := smoothDim_all σ d hy
    have : Smooth Y.π := smooth_iff_forall_smoothAt.mpr fun y ↦ (all y).1
    have dim := fun y ↦ (all y).2
    let f := i ≫ snd _ _
    have sq := IsPullback.of_hasPullback f f
    let Z := Limits.pullback f f
    let j : Z ⟶ Y.prod Y := pair (Limits.pullback.fst f f) (Limits.pullback.snd f f)
    have := projective_product Y Y
    have : IsClosedImmersion j.hom := closed_pair sq
    have := IsProjective.of_isClosedImmersion j.hom
    have : IsProjective Z.π := by rw [← j.over]; infer_instance
    have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := by
      rw [IsLocalRing.maximalIdeal_eq_bot]; infer_instance
    obtain ⟨g⟩ := NodeResolution.resolve σ Function.surjective_id Z d
      (lefschetz.local_model sq dim (fun _ ↦ by rw [PSpace.rdim_rel, Nat.card_fin]))
    exact exists_setup_of_pencil cut dim sq g

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.Purity
