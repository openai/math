module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PacketsProof
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureCanonical
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Normalization
import OAI.NumberTheory.Transcendence.MixedTate.Modular.Values

/-! # Proof of the zeta extension theorem from examples -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups MumfordTate Matrix

/-- Some archimedean consequences. -/
class ZetaDeck : Prop extends PacketDeck where
  const {a : Type} [DecidableEq a] [Fintype a] {V : RSys ⊥ HT a} :
    ArchGeometric ⊥ V → ConstCosets V
  real {a : Type} [DecidableEq a] [Fintype a] {V : RSys ⊥ HT a} :
    ArchGeometric ⊥ V → IsRationalPoint ℚ (V.jump conjGal).val

variable {O : Orbit} {m : ℕ} {H G : HomologyData O m} {x y : O → ℂ}

namespace HomologyData

lemma real_jump (H : HomologyData O m) : H.V.jump conjGal = O.c := H.W.jump_conj

lemma real_iff (H : HomologyData O m) (u : O.Ax → ℂ) :
    O.c.val *ᵥ u = starRingEnd ℂ ∘ u ↔
    (H.V.jump conjGal).val *ᵥ twist conjGal u = u := by
  rw [real_jump]
  have sq (x) : O.c.val *ᵥ (O.c.val *ᵥ x) = x := by
    ext (_|_) <;> simp [Orbit.c_mulVec_inl, Orbit.c_mulVec_inr]
  rw [← (mbij_gl O.c).injective.eq_iff, sq]
  exact eq_comm

lemma minus_sub (H : HomologyData O m) (u v : O.Ax → ℂ) :
    (H.V.jump conjGal).val *ᵥ (u-v) = u-v ↔ u ∘ Sum.inr = v ∘ Sum.inr := by
  rw [real_jump]
  constructor
  · intro h
    exact funext fun i => sub_eq_zero.mp (neg_eq_self.mp
      ((O.c_mulVec_inr (u-v) i).symm.trans (congrFun h _)))
  · intro h
    ext (i|i)
    · exact O.c_mulVec_inl ..
    · rw [O.c_mulVec_inr, Pi.sub_apply, show u (.inr i) = v (.inr i) from congrFun h i, sub_self, neg_zero]

lemma const [ZetaDeck] (H G : HomologyData O m) :
    ConstCosets ((arH H.V).sum (arH G.V)) :=
  ZetaDeck.const (.sum H.geometric G.geometric)

lemma iso_hom [ZetaDeck] (H G : HomologyData O m) :
    H.V.IsHom G.V (H.W.iso G.W).val :=
  lift (H.W.iso_hom G.W (H.const G) (H.point.sync G.point))

lemma coeff_hom [ArDeck] (H : HomologyData O m) {a} (ha : O.Equivariant a) :
    H.V.IsHom H.V (H.W.coeff a) :=
  lift (H.W.coeff_hom ha)

end HomologyData

namespace Example

variable (e : Example H x)

include e

lemma move [ZetaDeck] (hx : H.W.MinusGenerator x) (hy : G.W.MinusGenerator y) :
    Nonempty (Example G y) := by
  obtain ⟨F,hF,r,f⟩ :=
    e.calibration.move e.real hx hy (H.const G) (H.point.sync G.point)
  have hz : IsRationalPoint ℚ (F.val *ᵥ e.u - F.val *ᵥ e.u) := by
    rw [sub_self]; exact isRationalPoint_zero
  obtain ⟨s,hc,hs⟩ := RSys.transport_extension (HomologyData.lift hF) hz e.centered
  exact ⟨⟨_,s,hc,r,f,
    (tensorClosed_isArNori ..).iso e.nori (hs.isomorphic (mbij_gl _)),
    RegPathTest.tensorClosed_generate.iso e.path
      ((hs.restrict bot_le resQ).isomorphic (mbij_gl _))⟩⟩

lemma extension : ∃ U : UnitExtension H, U.Calibrated x ∧ RegPathTest.Generate U.E.geom :=
  ⟨⟨_,_,e.nori,.affine ..⟩,
    ⟨_,RSys.UnitSequence.affine_hasValue e.centered ((H.real_iff _).mp e.real),e.calibration⟩,
    e.path⟩

end Example

variable [ZetaDeck]

section

variable {a : Type} [DecidableEq a] [Fintype a] {V : AQ a}

section

omit [ZetaDeck]
variable {I : Type*} (A : RSys ⊥ I a) (h : HT → I)

private lemma F : A.F h = (A.restrict ⊥ h).F id := rfl
private lemma FdR : A.FdR h = (A.restrict ⊥ h).FdR id := rfl

private lemma transfer
    (hx : (A.restrict ⊥ h).Exhausts id) : A.Exhausts h :=
  hx

end

omit [ZetaDeck] in
lemma F_arH : V.F hg = (arH V).F id := F ..

lemma exhausts_ar (hv : ar V) : V.Exhausts hg :=
  transfer _ _ (PacketDeck.bot.exhausts (geom_arH hv))

lemma defined_ar (hv : ar V) (p) :
    DefinedOver (⊥ : IntermediateField ℚ ℂ) (SetLike.coe (V.FdR hg p)) :=
  FdR V hg ▸ (geom_arH hv).isMHS.defined_FdR p

lemma real_ar (hv : ar V) : IsRationalPoint ℚ (V.jump conjGal).val := by
  rw [← V.restrict_jump ⊥ hg]
  exact ZetaDeck.real (geom_arH hv)

end

namespace UnitExtension

variable (U : UnitExtension H)

private lemma regular : RSys.UnitSequence.Regular H.V U.E hg where
  exV := exhausts_ar H.nori
  exE := exhausts_ar U.nori
  negative := by rw [F_arH]; exact H.W.negative
  defined := defined_ar U.nori 0
  real := real_ar U.nori

private lemma intrinsic (c : U.Calibrated x) (u) :
    U.S.HasValue hg u ↔
      H.W.ExactFormula x u ∧ ArchGeometric ⊥ ((arH H.V).centeredExtension u) := by
  obtain ⟨_,h,f⟩ := c
  exact H.W.exact_values PacketDeck.bot (RSys.Pred.tensorClosed_generate _)
    U.regular (geom_arH U.nori) h f

lemma facts : ExtensionFacts U where
  real := U.regular.realLift U.S
  filtered := U.regular.filteredLift U.S
  rational := U.regular.rat U.S
  value {a b} ha hb := by
    have hz : U.S.π *ᵥ ((U.E.P⁻¹).val *ᵥ a - b) = 0 := by
      have t := ha.1
      rw [RSys.dR, RSys.unit_P, Units.val_one, Matrix.one_mul] at t
      rw [mulVec_sub, mulVec_mulVec, t, hb.1, sub_self]
    obtain ⟨u,hu⟩ := (U.S.exactness _).mp hz
    exact ⟨u,hu,fun _ h => U.S.inj (h.trans hu.symm)⟩
  conjugate h := (H.real_iff _).mpr (U.regular.real_value h)
  values h v := (U.regular.hasValue_iff h v).trans (and_congr Iff.rfl (H.minus_sub ..))
  intrinsic := U.intrinsic
  minus c hx h := ((U.intrinsic c _).mp h).1.broad hx
  cover h hm F r := by
    obtain ⟨_,c,_,hom,bij,-⟩ := U.regular.normal h
    have n := (tensorClosed_isArNori ..).iso U.nori (hom.isomorphic bij).symm
    obtain ⟨p,L,rfl,-,e⟩ := Packet.of_affine
      ((H.real_iff _).mpr (U.regular.real_value h)) c n hm
    obtain ⟨q,hq,plus⟩ := p.rebase_plus F r
    obtain ⟨K,k⟩ := hq.transport L
    refine ⟨q,plus,K.isGood,K,k.symm.trans ?_⟩
    rw [e]
    exact (hom.restrict bot_le resQ).isomorphic bij

end UnitExtension

theorem ZetaExtensions.assemblyStep (h : Examples) : ZetaExtensions where
  data O m := ⟨(h O m).choose⟩
  generators H x := by
    refine ⟨fun hx => ⟨hx.1,?_⟩, fun a => H.W.minusGenerator_of_ne a.1 a.2⟩
    rintro rfl
    exact hx.2 Classical.ofNonempty (by rw [mulVec_zero]; rfl)
  existence H _ hx := by
    obtain ⟨_,-,_,hy,⟨e⟩⟩ := h _ _
    exact (e.move hy hx).some.extension
  facts := UnitExtension.facts

end OAI.NumberTheory.Transcendence.MixedTate.Modular
