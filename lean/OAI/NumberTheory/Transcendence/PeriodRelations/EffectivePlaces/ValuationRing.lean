module

public import OAI.NumberTheory.Transcendence.Arith.Local.Defs
import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
# Valuation ring on the algebraic numbers

Conventions `Arith.Local` (existing local field API). Use a full embedding
`ι : qbar →+* Qpbar p`. The residue field target of reduction is
`res (Qpbar p)`, independent of `ι`; this allows easy transport to
the local base.

See also:

* `Arith.Local.Place` (density)
* `Deep.Primitive.ValEt` (strict henselian)
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Transcendence.Arith.Local IsLocalRing

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

/-- Valuation ring determined by an embedding. -/
def Oalg : ValuationSubring qbar := (integers (Qpbar p)).comap ι

lemma mem_Oalg (x : qbar) : x ∈ Oalg ι ↔ ‖ι x‖ ≤ 1 := Iff.rfl

namespace Oalg

/-- Lift from valuation ring to local integers. -/
def lift : Oalg ι →+* integers (Qpbar p) :=
  (ι.comp (Oalg ι).subtype).codRestrict _ (fun x => x.property)

@[simp] lemma coe_lift (x : Oalg ι) : (lift ι x : Qpbar p) = ι x := rfl

lemma lift_injective : Function.Injective (lift ι) :=
  fun _ _ e => Subtype.ext (ι.injective (congrArg Subtype.val e))

lemma integral :
    Valuation.Integers (R := qbar) (NormedField.valuation.comap ι) (Oalg ι) :=
  Valuation.integer.integers _

lemma dvd_iff (x y : Oalg ι) : x ∣ y ↔ ‖ι y‖ ≤ ‖ι x‖ :=
  (integral ι).dvd_iff_le

lemma unit_iff (x : Oalg ι) : IsUnit x ↔ ‖ι x‖ = 1 :=
  (integral ι).isUnit_iff_valuation_eq_one.trans NNReal.coe_inj.symm

lemma mem_maximalIdeal (x : Oalg ι) :
    x ∈ maximalIdeal (Oalg ι) ↔ ‖ι x‖ < 1 :=
  (not_congr (unit_iff ι x)).trans ⟨lt_of_le_of_ne x.property, ne_of_lt⟩

instance : IsLocalHom (lift ι) :=
  ⟨fun x h => (unit_iff ι x).mpr (isUnit_iff_norm.mp h)⟩

lemma p_mem_maximalIdeal : (p : Oalg ι) ∈ maximalIdeal (Oalg ι) := by
  rw [mem_maximalIdeal]
  simpa using norm_p_lt_one p (Qpbar p)

lemma denseRange : DenseRange (lift ι) := by
  rw [Metric.denseRange_iff]
  intro x ε hε
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp (denseRange_qbar ι)
    (x : Qpbar p) (min 1 ε) (lt_min one_pos hε)
  refine ⟨⟨y, (mem_Oalg ι y).mpr ?_⟩, lt_of_lt_of_le hy (min_le_right _ _)⟩
  simpa using (IsUltrametricDist.norm_add_le_max (ι y - x) x.val).trans (max_le
    (by rw [← dist_eq_norm, dist_comm]; exact hy.le.trans (min_le_left _ _)) x.property)

/-- Reduction to residue field. -/
def reduce : Oalg ι →+* res (Qpbar p) :=
  (residue _).comp (lift ι)

instance : IsLocalHom (reduce ι) := by unfold reduce; infer_instance

lemma reduce_apply (x : Oalg ι) :
    reduce ι x = residue (integers (Qpbar p)) (lift ι x) := rfl

lemma reduce_zero (x : Oalg ι) :
    reduce ι x = 0 ↔ ‖ι x‖ < 1 :=
  residue_eq_zero_iff_norm

lemma reduce_eq (x y : Oalg ι) :
    reduce ι x = reduce ι y ↔ ‖ι x - ι y‖ < 1 :=
  residue_eq_iff_norm

lemma reduce_surjective : Function.Surjective (reduce ι) := by
  intro x
  obtain ⟨x, rfl⟩ := residue_surjective x
  obtain ⟨y, h⟩ := Metric.denseRange_iff.mp (denseRange ι) x 1 one_pos
  rw [dist_eq_norm] at h
  exact ⟨y, (residue_eq_iff_norm.mpr h).symm⟩

lemma map_residue_surjective :
    Function.Surjective (ResidueField.map (lift ι)) := by
  intro x
  obtain ⟨y, rfl⟩ := reduce_surjective ι x
  exact ⟨residue _ y, rfl⟩

/-- Canonical isomorphism of residue fields. -/
def residueEquiv : ResidueField (Oalg ι) ≃+* res (Qpbar p) :=
  RingEquiv.ofBijective (ResidueField.map (lift ι))
    ⟨(ResidueField.map (lift ι)).injective, map_residue_surjective ι⟩

lemma residueEquiv_residue (x : Oalg ι) :
    residueEquiv ι (residue _ x) = reduce ι x := rfl

section Quotient

variable {a : Oalg ι} {b : integers (Qpbar p)}

lemma span_eq_comap (h : lift ι a = b) :
    Ideal.span {a} = Ideal.comap (lift ι) (Ideal.span {b}) := by
  ext x
  rw [Ideal.mem_comap, Ideal.mem_span_singleton, dvd_iff, mem_span_iff_norm_le, ← h]
  rfl

lemma bijective_mod (h : lift ι a = b) (hb : b ≠ 0) :
    Function.Bijective (Ideal.quotientMap (Ideal.span {b}) (lift ι) (span_eq_comap ι h).le) := by
  refine ⟨Ideal.quotientMap_injective' (span_eq_comap ι h).ge, fun x => ?_⟩
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨z, hz⟩ := Metric.denseRange_iff.mp (denseRange ι) y ‖b‖ (norm_pos_iff.mpr hb)
  rw [dist_eq_norm] at hz
  refine ⟨Ideal.Quotient.mk _ z, ?_⟩
  symm
  exact Ideal.Quotient.eq.mpr (mem_span_iff_norm_le.mpr hz.le)

/-- Modulo matching nonzero elements, lift is an isomorphism. -/
def modEquiv (h : lift ι a = b) (hb : b ≠ 0) :
    Oalg ι ⧸ Ideal.span {a} ≃+* integers (Qpbar p) ⧸ Ideal.span {b} :=
  RingEquiv.ofBijective _ (bijective_mod ι h hb)

lemma modEquiv_mk (h : lift ι a = b) (hb : b ≠ 0) (x : Oalg ι) :
    modEquiv ι h hb (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (lift ι x) := rfl

end Quotient

lemma away (a : Oalg ι) (ha : a ∈ maximalIdeal (Oalg ι)) (hne : a ≠ 0) :
    IsLocalization.Away a qbar := by
  refine IsLocalization.Away.mk _ (isUnit_iff_ne_zero.mpr ?_) ?_ ?_
  · exact fun h => hne (Subtype.ext h)
  · intro x
    rw [mem_maximalIdeal] at ha
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) ha).const_mul ‖ι x‖
    rw [mul_zero] at ht
    obtain ⟨n, hn⟩ := (ht.eventually (ge_mem_nhds zero_lt_one)).exists
    refine ⟨n, ⟨x * (a : qbar)^n, (mem_Oalg ..).mpr ?_⟩, rfl⟩
    rw [map_mul, map_pow, norm_mul, norm_pow]
    exact hn
  · intro x y h
    exact ⟨0, by rw [show x = y from Subtype.ext h]⟩

lemma away_p : IsLocalization.Away (p : Oalg ι) qbar :=
  away ι _ (p_mem_maximalIdeal ι)
    (Nat.cast_ne_zero.mpr (Fact.out (p := p.Prime)).ne_zero)

end Oalg

end OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces
