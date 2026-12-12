module

public import OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests.ProductFormula
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.PlaceWeights
public import OAI.NumberTheory.Transcendence.MixedTate.Obstruction.RelaySpec
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Label
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Agreement
import all OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.BoundExtension

-- for `finisher`

/-!
## Redeeming the labels

Now exploit the product formula inequality of a Fund.
Everywhere on its support (so in particular, simultaneously for all
places and site sets), the label prices saturate the upper cap.
In this file: binary labels.

### Proof in brief

At a place in question let f be the deficit in a label price.
We'll have an integral tensor, not zero, with
gain bounded above by −f there, and by zero elsewhere.
Actually, with some tiny positive error allowed there and at archimedean places;
and with f replaced by a sum of translates
(and error scale multiplied correspondingly).

Take expectations and apply the product formula.
By stationarity, we conclude that f has to have zero expectation.

Use the existing redemption theorems, from the PeriodRelations ThermalPrice protocol at
infinity, and PadicSchanuel.LocalWeights at finite places.
Here it's important that we chose this particular mall of quotes:
we're able to apply the archimedean redemption theorem, which
benefits from the randomized deals.

### Credits

Adapting Balance in Schanuel.ThermalPrice
and Realise in PadicSchanuel.LocalWeights. Also small adaptations:
as in Arith.Gauge.SinglePlace for the single term bound,
as in PeriodBounds.FieldComparison.Ultralimits for the vanishing on support,
and as in PeriodBounds.HodgeBounds.EmbeddingPackets for applying `exists_extend`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests

open Tensor Tensor.Flat OAI.NumberTheory.Transcendence.Schanuel ThermalPrice ExactCosts HeightBound Arith
open scoped Classical Matrix Kronecker

variable {K : Type} [Field K]
variable {I X Y Z : Type}

open MeasureTheory OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay OAI.NumberTheory.Transcendence.PadicSchanuel

variable [NumberField K]
variable {B : ConicProfile K}

namespace Whole

variable (w : Whole B) (a : NumberField.InfinitePlace K) (c : FinPlace K)

lemma coin_exists :
    ∃ P, P.TriangleBound ∧ ray B a P = w.slip (.inf a) :=
  (w (.inf a)).property

lemma note_exists :
    ∃ P, P.HasTriangleBound ∧ dust B c P = w.slip (.fin c) :=
  (w (.fin c)).property

def coin := (w.coin_exists a).choose
def note := (w.note_exists c).choose

lemma coin_spec : (w.coin a).TriangleBound ∧ ray B a (w.coin a) = w.slip (.inf a) :=
  (w.coin_exists a).choose_spec

lemma note_spec : (w.note c).HasTriangleBound ∧ dust B c (w.note c) = w.slip (.fin c) :=
  (w.note_exists c).choose_spec

variable (v : Place K)

section
variable [Finite X] [Nonempty X] (L : Layout Plane X)

/-- KernelBound for a tensor over core. -/
def ask' (y : X → core B) := w.ask v L (recv B ∘ y)

lemma ask'_spin (y : X → core B) (z) :
    (w.spin z).ask' v L y = w.ask' v (L.map (z + ·)) y :=
  rfl

lemma ask'_coin (y : X → core B) :
    w.ask' (.inf a) L y = (w.coin a).log L y := by
  have e : send B ∘ (recv B ∘ y) = y := funext fun _ => send_recv ..
  rw [ask', ask, ← (w.coin_spec a).2, ray_val,e,LocalPrice.log]

lemma ask'_note (y : X → core B) :
    w.ask' (.fin c) L y = (w.note c).log L y := by
  have e : send B ∘ (recv B ∘ y) = y := funext fun _ => send_recv ..
  rw [ask', ask, ← (w.note_spec c).2, dust_val,e,LocalWeights.CoefficientWeight.log]

def rent (y : X → core B) := w.ask' v L y - frost B.z L y

lemma rent_eq (y : X → core B) :
    w.rent v L y = w.gain v L (recv B ∘ y) := by
  have e : send B ∘ (recv B ∘ y) = y := funext fun _ => send_recv ..
  exact congrArg (w.ask' v L y - ·) (congrArg (frost B.z L) e.symm)

lemma sturdy {y : X → core B} (h : NonzeroIntegral y) :
    w.rent (.fin c) L y ≤ 0 := by
  rw [rent,ask'_note,sub_nonpos]
  exact (w.note c).sturdy L h

end

private lemma arch_realises :
    ∃ σ, LocalWeights.realises (core B) σ = sun B a := by
  let D : IntermediateField ℚ ℂ :=
    (core B).toIntermediateField (by intro; simp)
  have : NumberField D := inferInstanceAs (NumberField (core B))
  obtain ⟨σ, e⟩ := Fields.exists_extend
    (show D →ₐ[ℚ] ℂ from (sun B a).toRatAlgHom)
    (.inl (Eq.trans_lt (trdeg_eq_zero (R := ℚ) (A := D)) Cardinal.aleph0_pos))
  exact ⟨σ,RingHom.ext e⟩

lemma bill [Fintype X] [Nonempty X] (L : Layout Plane X)
    {y : X → core B} (hy : y ≠ 0) {r : ℝ} (hr : LocalWeights.ArchimedeanNormBound y r) :
    w.rent (.inf a) L y ≤ r := by
  obtain ⟨σ,e⟩ := arch_realises (B := B) a
  have u : send B ∘ (recv B ∘ y) = y := funext fun _ => send_recv ..
  have hn := comp_nonzero (recv B) hy
  rw [rent_eq]
  refine (w.gain_le _ L hn).trans ((Real.log_le_iff_le_exp (F_pos _ hn)).mpr ?_)
  rw [F_sun B,u,← e]
  exact hr σ

end Whole

/-- Payable deficit at a place. There are integral test tensors
with rents at this place capturing the deficit; while at all archimedean
places the rents obey some bound too. A small error is allowed. -/
private def Payable (v : Place K) (f : Whole B → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (z : I → Plane)
      (X : Type) (_ : Finite X) (_ : Nonempty X)
      (L : Layout Plane X) (y : X → core B),
      NonzeroIntegral y ∧
      (∀ w : Whole B, ∀ a, w.rent (.inf a) L y ≤ Fintype.card I * ε) ∧
      ∀ w : Whole B, (∑ i, f (w.spin (z i))) ≤
        Fintype.card I * ε - w.rent v L y

lemma allowance (K : Type) [Field K] [NumberField K] (r : ℝ) :
    HasSum (fun v : Place K => v.weight * (if v.IsInf then r else 0)) r := by
  have h := (Gauge.light_arch (P := Place K) r).hasSum
  rw [Gauge.mean_arch] at h
  exact h

variable (d : Fund B)

private lemma paid (v) {f : Whole B → ℝ} (hf : Continuous f) (hp : Payable v f) :
    ∫ w, f w ∂d.law ≤ 0 := by
  rw [← mul_le_mul_iff_right₀ v.weight_pos, mul_zero]
  refine le_of_forall_pos_le_add fun δ hd => ?_
  rw [zero_add]
  let ε := δ/2
  have he := half_pos hd
  obtain ⟨I,_,_,z,X,_,_,L,y,hy,up,due⟩ := hp ε he
  let x := recv B ∘ y
  let n : ℝ := Fintype.card I
  let g (u : Place K) := if u.IsInf then n * ε else 0
  simp only [Whole.rent_eq] at due
  have income : n * (∫ w, f w ∂d.law) ≤ n * ε - d.earned L x v := by
    have each i := d.int (hf.comp (Whole.continuous_spin (z i)))
    have earn := d.int (Whole.continuous_gain v L x)
    have avg := integral_mono
      (integrable_finsetSum _ fun i _ => each i)
      ((integrable_const (n * ε)).sub' earn) due
    rw [integral_finsetSum _ (fun i _ => each i),integral_sub (integrable_const _) earn,
      integral_const] at avg
    simpa [Fund.earned,n,Function.comp,d.expectation_spin _ hf] using avg
  have nn (u : Place K) : 0 ≤ u.weight * g u - d.net L x u := by
    refine sub_nonneg.mpr (mul_le_mul_of_nonneg_left ?_ u.weight_pos.le)
    refine d.earned_le L x u (fun w => ?_)
    unfold x
    rw [← Whole.rent_eq]
    cases u with
    | inf a => exact (up w a).trans_eq (ite_eq_left rfl).symm
    | fin c => exact (w.sturdy _ L hy).trans_eq (ite_eq_right (by simp)).symm
  obtain ⟨s,h⟩ := d.pf L (comp_nonzero (recv B) hy.ne)
  rw [← mul_le_mul_iff_right₀ (show 0 < n by unfold n; positivity),mul_left_comm]
  calc
    _ ≤ v.weight * (n * ε - d.earned L x v) := mul_le_mul_of_nonneg_left income v.weight_pos.le
    _ = v.weight * (n * ε) + -d.net L x v := mul_sub ..
    _ ≤ n * ε + (v.weight * g v - d.net L x v) := by
      refine add_le_add (mul_le_of_le_one_left ?_ v.weight_le_one)
        (le_add_of_nonneg_left (mul_nonneg v.weight_pos.le ?_))
      · unfold n ε; positivity
      · unfold g n ε; split <;> positivity
    _ ≤ n * ε + n * ε := add_le_add le_rfl ((le_hasSum ((allowance K (n * ε)).sub s.hasSum)
      v (fun _ _ => nn _)).trans (sub_le_self _ h))
    _ = _ := by unfold ε; ring

/-- Payable deficit vanishes on support. -/
private lemma no_dent (v) {f : Whole B → ℝ} (hf : Continuous f)
    (nn : ∀ w, 0 ≤ f w) (hp : Payable v f)
    {w} (hw : w ∈ d.law.support) : f w = 0 :=
  Measure.support_subset_of_isClosed
    (isClosed_eq hf continuous_const)
    ((integral_eq_zero_iff_of_nonneg nn (d.int hf)).mp
      ((paid d v hf hp).antisymm (integral_nonneg nn))) hw

variable {s : Finset Plane}

section Rays

private def hue (s : Finset Plane) (a : NumberField.InfinitePlace K) (w : Whole B) :=
  par 1 s - w.ask' (.inf a) (die s) (face (core B) s)

variable (a : NumberField.InfinitePlace K)

private lemma hue_nn (hs : s.Nonempty) (w : Whole B) :
    0 ≤ hue s a w := by
  rw [hue, Whole.ask'_coin]
  exact sub_nonneg.mpr (die_le B.tight hs _)

private lemma hue_pay (relay : Principle) (hs : s.Nonempty) :
    Payable (.inf a) (hue (B := B) s a) := by
  intro ε he
  obtain ⟨I,_,_,z,X,_,_,L,y,hy,h⟩ :=
    Agreement.exists_labels (core B) relay B.tight zero_lt_one s hs ε he
  have key (w : Whole B) b : (∑ i, hue (B := B) s b (w.spin (z i))) ≤
      Fintype.card I * ε - w.rent (.inf b) L y := by
    rw [le_sub_comm, Whole.rent, Whole.ask'_coin]
    refine (h ..).trans_eq ?_
    simp only [hue, Whole.ask'_spin]
    simp only [Whole.ask'_coin, Finset.sum_add_distrib,
      Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    abel
  exact ⟨I,inferInstance,inferInstance,z,X,inferInstance,inferInstance,L,y,hy,
    fun w b => sub_nonneg.mp
      ((Finset.sum_nonneg (fun _ _ => hue_nn b hs _)).trans (key w b)),
    fun w => key w a⟩

lemma Fund.coin_sharp (relay : Principle) {w} (hw : w ∈ d.law.support) :
    (w.coin a).Sharp := by
  intro s hs
  have h := no_dent d (.inf a)
    (continuous_const.sub (Whole.continuous_ask ..)) (hue_nn a hs)
    (hue_pay a relay hs) hw
  change hue s a w = 0 at h
  rw [hue, Whole.ask'_coin, sub_eq_zero] at h
  change (w.coin a).ρ (die s) (face (core B) s) = _
  rw [← LocalPrice.exp_log _ _ (label_ne _ _),← h,par,two_exp]

end Rays

section Dust

open LocalWeights

private def soot (s : Finset Plane) (c : FinPlace K) (w : Whole B) :=
  width s * Real.log 2 - w.ask' (.fin c) (die s) (face (core B) s)

variable (c : FinPlace K)

private lemma soot_nn (s : Finset Plane) (w : Whole B) :
    0 ≤ soot s c w := by
  rw [soot, Whole.ask'_note, sub_nonneg, ← Real.exp_le_exp, two_exp,
    CoefficientWeight.exp_log _ _ (label_ne _ _)]
  simpa [CoefficientWeight.label,ZMod.card] using (w.note c).label_le B.tight s (ZMod 2)

open OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost Tile ThermalPrice.Agreement

-- Adapted especially from LocalWeights.penalty
private lemma soot_pay (relay : Principle) (hs : s.Nonempty) :
    Payable (.fin c) (soot (B := B) s c) := by
  intro ε he
  let δ := ε / Real.log 2
  have hd : 0 < δ := by unfold δ; positivity
  have eq : ε = δ * Real.log 2 := (div_mul_cancel₀ _ (by positivity)).symm
  let T := slip hs
  obtain ⟨r,m,hr,hm,cash⟩ := T.cash relay hd
  rw [← T.size] at cash
  let : NeZero r := ⟨by omega⟩
  let : NeZero m := ⟨by omega⟩
  let I := T.Slots r m
  let z : I → Plane := fun l => loc T.site l.2
  let N l := T.layout.map (z l + ·)
  let x := tpi (fun _ : I => ink (core B) T)
  have send (σ : core B →+* ℂ) b :
      ∑ j, σ (x j) * T.box r m (j,b) = T.copied r m b := by
    have e j : σ (x j) = tpi (fun _ => T.Y) j := by simp [x,tpi,ink,Y,apply_ite σ]
    simp_rw [e]
    exact T.box_send r m b
  obtain ⟨A,_,_,L,y,hy,arch_y,gain⟩ := finisher (LX := Layout.pi N) B.tight
    (T.box r m) (by intro; unfold box OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.gate; split <;> simp) (T.free r m)
    (sturdy_prod (fun _ => ink_sturdy (core B) T))
    (t := T.copied r m) (by intro; unfold copied; split <;> simp) send cash
  refine ⟨I,inferInstance,inferInstance,z,A,inferInstance,inferInstance,L,y,hy,?_,?_⟩
  · intro w a
    exact (w.bill a L hy.ne arch_y).trans_eq (by rw [eq]; dsimp only [I]; ring)
  intro w
  rw [le_sub_comm, Whole.rent, Whole.ask'_note]
  refine (gain ..).trans_eq ?_
  have read l : (w.spin (z l)).ask' (.fin c) (die s) (face (core B) s) =
      (w.note c).log (N l) (ink (core B) T) := by
    rw [Whole.ask'_spin, Whole.ask'_note]
    simp only [CoefficientWeight.log, CoefficientWeight.ρ, N,T,planeTensor_map,Agreement.planeTensor_agree (core B) hs]
  rw [(w.note c).log_prod N (fun _ => (ink_sturdy (core B) T).ne),show T.w = _ from value hs]
  simp only [soot,read,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [eq]
  dsimp only [I]
  ring

lemma Fund.note_sharp (relay : Principle) {w} (hw : w ∈ d.law.support) :
    (w.note c).IsExtremal := by
  intro s hs
  have h := no_dent d (.fin c)
    (continuous_const.sub (Whole.continuous_ask ..)) (soot_nn c s)
    (soot_pay c relay hs) hw
  change soot s c w = 0 at h
  rw [soot, Whole.ask'_note, sub_eq_zero] at h
  change (w.note c).ρ (die s) (face (core B) s) = _
  rw [← CoefficientWeight.exp_log _ _ (label_ne _ _),← h,two_exp]

end Dust

end OAI.NumberTheory.Transcendence.PeriodBounds.RationalTests
