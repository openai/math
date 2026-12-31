module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sound
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Total
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Breath

/-!
Station assembly. The price of crossings between well-separated
packets splits into a bounded potential charge and a local fee.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory ArithmeticIntersections FundamentalCurve TimeGroup LieQuotient Tiles Angular
open scoped ENNReal

open Shutter

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

variable [B.Valid] [T.Valid] [HaveStabilizers] {h : q ≤ c.q} {C a u M : ℝ}
  {S : Static} {F : Surface c.sky S} {X : Shape c.sky} {A : T.Atlas}
  (d : Air h C) (hx : Thin X a u)
  (P : Probe (c.seat A) F X d.v (2 * C * u * a * M)) (hp : P.Sound)

namespace Air

variable {p r : Shutter c.sky}

variable [A.Valid] [A.Unit]

include hp

theorem island {e : d.v.Eval} (he : ∀ x ∈ p.set, ∀ y ∈ r.set, ¬ (d.walk e).r x y)
    (I : Alphabet) :
    P.sensor.ol (p.cut (⊤ : (F.slot X).Cut I)) (r.cut ⊤) e = 0 := by
  have hd : Disjoint p.set r.set :=
    Set.disjoint_left.mpr fun x h₁ h₂ => he x h₁ x h₂ ((d.walk e).refl x)
  apply le_antisymm _ (hp.toCalibrated.nn ..)
  rw [← ENNReal.ofReal_eq_zero, hp.patch]
  have hl := (d.overlapLaw A e).length (patch_disjoint X hd) ((patch_pair X hd).trans P.wide.le)
  have hz := d.zero X he
  unfold crossing at hz
  rw [hz,mul_zero] at hl
  apply nonpos_iff_eq_zero.mp
  apply le_trans _ hl.le
  exact le_iSup₂_of_le _ P.width le_rfl

include hx

theorem fee (hm : 1 ≤ M) (hd : Disjoint p.set r.set) (hs : Sep h M p r)
    (I : Alphabet) (e) :
    (crossing X p r).fee (d.arch e) =
      ENNReal.ofReal (P.sensor.ol (p.cut (⊤ : (F.slot X).Cut I)) (r.cut ⊤) e) := by
  obtain ⟨U,hc,hb⟩ := d.cap hx hm hs e
  rw [hp.patch, (d.overlapLaw A e).at_cap (patch_disjoint X hd) hc
    ((patch_pair X hd).trans P.wide.le) P.width hb, ENNReal.ofReal_one, one_mul]; rfl

theorem responds (hm : 1 ≤ M) (hw : P.walk = d.walk) :
    P.sensor.Responds (M * (2 * C * u * a ^ 2)) := by
  have := d.nn
  have := hx.up
  have := d.good
  apply hp.toCalibrated.responds (by positivity)
  · intro I x y le
    rw [P.rk_read, P.rk_read]
    exact (mul_le_mul_of_nonneg_left (hx.gap P.law le) P.width).trans_eq (by ring)
  · intro p r e he
    rw [hw] at he
    exact d.island P hp he

variable [WaveTheory.{0}] [HaveLevelWave] [HavePureJump]

theorem rest_le (hm : 1 ≤ M) (hd : Disjoint p.set r.set) (hs : Sep h M p r)
    (h₁ : (p.shape X).Regular) (h₂ : (r.shape X).Regular)
    (h₃ : ((p ⊔ r).shape X).Regular) (I : Alphabet) :
    P.sensor.rest (p.cut (⊤ : (F.slot X).Cut I)) (r.cut ⊤) ≤
      (d.fuel X M p r).toReal := by
  have hb : d.fuel X M p r ≠ ∞ :=
    ((d.fuel_le hx hm ..).trans_lt ENNReal.ofReal_lt_top).ne
  rw [Sensor.rest, sub_le_iff_le_add,
    ← ENNReal.ofReal_le_ofReal_iff (add_nonneg ENNReal.toReal_nonneg
      (integral_nonneg (hp.toCalibrated.nn _ _))),
    ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg (hp.toCalibrated.nn _ _)),
    ENNReal.ofReal_toReal hb, total_fee P.law hd P.reg h₁ h₂ h₃, d.sum, d.fuel_eq hx hs,
    ofReal_integral_eq_lintegral_ofReal (P.ol_int ..) (.of_forall (hp.toCalibrated.nn _ _))]
  simp_rw [d.fee hx P hp hm hd hs I]
  exact le_rfl

theorem station (hm : 1 ≤ M) (hw : P.walk = d.walk) :
    Nonempty (Station h F X M (2 * C * u * a ^ 2)) := by
  refine ⟨{
    E := d.v.Eval
    μ := d.v.law
    sensor := P.sensor
    walks := fun e => (show P.walk e ∈ (zones h 1).walks by rw [hw]; exact d.walks e)
    responds := d.responds hx P hp hm hw
    pot := fun p => (d.fuel X M p p).toReal
    nn := fun _ => ENNReal.toReal_nonneg
    bound := fun p => ?_
    covers := ?_
  }⟩
  · have := d.nn
    have := hx.up
    simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * C * u * a ^ 2)]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top (d.fuel_le hx hm p p)
  · intro p r hd hs h₁ h₂ h₃ I
    refine (add_le_add le_rfl (d.rest_le hx P hp hm hd hs h₁ h₂ h₃ I)).trans ?_
    have hb (p r) : d.fuel X M p r ≠ ∞ :=
      ((d.fuel_le hx hm ..).trans_lt ENNReal.ofReal_lt_top).ne
    rw [← ENNReal.toReal_add (hb _ _) (hb _ _),
        ← ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hb _ _,hb _ _⟩) (hb _ _)]
    exact ENNReal.toReal_mono (hb _ _) (d.fuel_sup hd)

end Air

variable [WaveTheory.{0}] [HaveLevelWave] [HavePureJump]

theorem on_air (hs : ∀ [B.R.NeutralTensor], Audited B.R)
    (ha : ∀ [B.R.NeutralTensor], ∃ C ≥ 0, ∀ {c : Backdrop T} [c.Valid]
      (h : q ≤ c.q), Nonempty (Air h C)) :
    ∃ L ≥ 0, Reception q L := by
  by_cases hn : B.R.NeutralTensor
  swap
  · exact ⟨0,le_rfl,fun {_} => (hn inferInstance).elim⟩
  obtain ⟨C,hc,hc'⟩ := ha
  refine ⟨2 * C * Real.exp 1, by positivity, ?_⟩
  intro _ c _ h S F hf a hv A _ _ D hd r s b hb hr M hm
  obtain ⟨d⟩ := hc' h
  have := d.good
  have hx := thin_slot r s hb
  rw [rate, show 2 * C * Real.exp 1 * (Real.exp b.t * amp r s b ^ 2) =
    2 * C * (Real.exp 1 * Real.exp b.t) * amp r s b ^ 2 by ring]
  have := hx.nn
  exact d.station hx (A := A)
    ⟨a,D,hv,hd,hf,hr, _, lt_add_one _, by positivity, d.weight,d.rat,d.walk⟩ (hs _) hm rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
