module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PanelCharges
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Forecast.ForecastValid
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ForecastCap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.ForecastLayer
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Soft
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Hub
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.OctaveFrame
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.NegligibleParameters
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Weather comparison laws follow from the aperture cut forecasts
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open Analysis.Langlands ArithmeticIntersections

open Filter _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Frame
namespace Forecast

section
variable {s : Scale} {g : Geo} {A B : Alphabet} {y : g.F.board.Flag A}

lemma low_pay (sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) (h : g.F.Sound) {r} (hy : s.Activated g r y) :
    (g.F.cost .low).pay y ≤ ↑(2*r*r : ℝ) := by
  obtain ⟨p,L,x,l,rfl,hx⟩ := hy
  have small := h.cross l.active x _ hx
  rw [l.1,mul_div_cancel_right₀ _ l.active.pos.ne'] at small
  have b := inRange_scale (h.range_resp l.active x)
    (show 0 ≤ 2*r by positivity)
  refine (sub _ ⟨_,_,b⟩
    (show (Score2.constant (-r)).Bounded from ⟨-r,-r,le_rfl,le_rfl⟩)).trans ?_
  rw [Fee.pay_scale _ _ (by positivity), Fee.pay_constant, h.cost_total, mul_zero,
    EReal.coe_zero, add_zero,EReal.coe_mul]
  exact mul_le_mul_of_nonneg_left small (EReal.coe_nonneg.mpr (by positivity))

def coeff (T : ℝ) := 2*(2*T)*(2*(2*T))
def error (r T : ℝ) := 16 * (2*(2*T)*(2*r*r))

lemma d_oct : 1 ≤ octave s.m * s.d := by
  rw [Scale.d, ← Real.exp_log (octave_pos _), octave, ← Real.exp_add,Real.log_pow]
  apply Real.one_le_exp
  unfold Scale.M
  nlinarith [half_log_two, Nat.cast_nonneg (α := ℝ) s.m]

def cushion (s : Scale) (r T ε : ℝ) :=
  ε + (coeff T * s.M + error r T) * s.d

lemma approximate (sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) (h : g.F.Sound)
    {k : Skyview g} (ks : k.Sound) (kf : k.Forecasts) (hs : s.Large)
    (w : Window) (good : g.K.good w.p) {r} (hy : s.Activated g r y)
    (t : Reading g A) (op : t.Opposed) {T ε : ℝ} (tr : r ≤ T) (pε : 0 ≤ ε)
    (cap : ∀ c i, |t.price y (k w c) i - (t.clipAt T).price y (k w c) i| ≤ ε)
    (sl : 10 * cushion s r T ε ≤ (1/s.M)*s.winterError) (a : Arc) :
    ∃ H C E, Approx s w H C E (cushion s r T ε) (t.weather y k w a) := by
  have pr := hy.1
  have T0 := pr.le.trans tr
  let q := t.clipAt T
  have d : q.D.InRange (-T) T := clip_range T0 _
  have opp : q.Opposed := fun τ => clip_opp (op τ) T0
  have yb := widen_sym (hy.range h) tr
  have b : (g.F.board.adjoin y q.D).InRange (-(2*T)) (2*T) := by
    rw [two_mul,neg_add]
    exact Screen.adjoin_inRange _ yb d
  have pay := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.toll_adjoin sub (g.F.cost .low) d ⟨_,_,yb⟩ (low_pay sub h hy) (2*T)
  rw [h.cost_total,mul_zero,add_zero] at pay
  have tt : T ≤ 2*T := by linarith
  obtain ⟨E,he,f⟩ := Reading.forecast ks kf w good (T0.trans tt) opp b
    (fun _ => widen_sym (clip_range T0 _) tt) (fun _ => widen_sym (clip_range T0 _) tt) pay

  have c : 0 ≤ coeff T := by unfold coeff; positivity
  have cm := mul_nonneg c hs.pos.le
  have v : 0 ≤ error r T := by unfold error; positivity
  have εle : ε ≤ cushion s r T ε :=
    le_add_of_nonneg_right (mul_nonneg (add_nonneg cm v) s.d_pos.le)
  have guard : coeff T * s.M + error r T ≤ octave s.m * cushion s r T ε := by
    unfold cushion
    linarith [le_mul_of_one_le_right (add_nonneg cm v) (d_oct (s := s)),
      mul_nonneg (octave_pos s.m).le pε]
  refine ⟨_, coeff T, E, f, hs,
    fun _ _ _ => Reading.price_nonneg _ _ op (ks w good _).sound,rfl,c,pε.trans εle,
    (le_add_of_nonneg_right v).trans guard,
    he.trans ((le_add_of_nonneg_left cm).trans guard), sl, ?_⟩
  intro b i x px
  unfold Reading.table
  rw [← mul_sub, abs_mul, abs_of_pos (mul_pos px b.len_pos)]
  exact mul_le_mul (mul_le_of_le_one_right px.le (len_le _))
    ((cap _ _).trans εle) (abs_nonneg _) px.le

end

variable {I : Type} {U : UFrame I} {s : Frame U}

lemma tiny {r T ε : I → ℝ} (mr : Moderate s.M (U.cls r))
    (mT : Moderate s.M (U.cls T)) (nε : Negligible s.M (U.cls ε)) :
    Negligible s.M (U.cls fun i => cushion (s i) (r i) (T i) (ε i)) := by
  have two := _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 2
  have x := two.mul (two.mul mT)
  have m := ((x.mul x).mul moderate_self).add
    ((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 16).mul (x.mul ((two.mul mr).mul mr)))
  refine _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.cast_small (nε.add (m.mul_negligible (_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.dneg s))) ?_
  unfold Frame.M Frame.d
  ultra with i
  rfl

lemma slack {e : I → ℝ} (n : Negligible s.M (U.cls e)) :
    ∀ᶠ i in U.f, 10*e i ≤ (1/(s i).M)*(s i).winterError := by
  have sm := le_trans (le_abs_self _) (s.m_huge.negligible_iff.mp
    ((_root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.num s 10).mul_negligible n) 101)
  unfold Frame.M at sm
  ultra [sm] with i hi
  simpa only [Scale.winterError, one_div, show (101:ℕ)=100+1 from rfl,
    pow_succ _ 100, mul_inv_rev] using hi

theorem envelope (sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) {g : I → Geo} {A : I → Alphabet}
    {y : ∀ i, (g i).F.board.Flag (A i)} {k : ∀ i, Skyview (g i)}
    (law : ∀ᶠ i in U.f, (g i).F.Sound)
    (ks : ∀ᶠ i in U.f, (k i).Sound) (kf : ∀ᶠ i in U.f, (k i).Forecasts)
    (ground : s.Grounded g y) (w : Window)
    (good : ∀ᶠ i in U.f, (g i).K.good w.p) (a : Arc)
    {t : ∀ i, Reading (g i) (A i)} (ht : s.Clear t) :
    ∃ e : I → ℝ, Negligible s.M (U.cls e) ∧ ∀ᶠ i in U.f,
      ∃ H C E, Approx (s i) w H C E (e i) (report y k t w a i) := by
  obtain ⟨r,mr,act⟩ := ground
  have yr : ∀ᶠ i in U.f, (y i).InRange (-r i) (r i) := by
    filter_upwards [act,law] with i hi li
    exact hi.range li
  obtain ⟨T,ε,tr,mT,_,nε,pε,cap⟩ := Forecast.cap ks w good yr mr ht
    (pitchedBox w.p a 0 1)
  have n := tiny mr mT nε
  refine ⟨_,n,?_⟩
  change ∀ᶠ i in U.f, r i ≤ T i at tr
  filter_upwards [law,ks,kf,s.large,good,act,ht.opp,tr,cap,slack n]
    with i h hs hf l g' hy ho hr hc sl
  exact approximate sub h hs hf l w g' hy _ ho hr (pε i) hc sl a

end Forecast

public theorem weather_of_add (sub : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.AuxiliaryRecurrence.PayAdd) : WeatherProof := by
  constructor
  intro I U s g A y k law ks kf ground
  constructor
  · intro w good a t ht cheap
    obtain ⟨_,_,env⟩ := Forecast.envelope sub law ks kf ground w good a ht
    unfold Cheap Frame.M at cheap
    unfold Valid
    ultra [env, s.small a.len_pos, cheap] with i es wi ci
    obtain ⟨_,_,_,apx⟩ := es
    exact apx.valid wi (ci.trans (pow_le_pow_right₀ apx.large.one (by decide)))
  · intro w good a t ht j
    obtain ⟨e,n,env⟩ := Forecast.envelope sub law ks kf ground w good a ht
    have m : Moderate s.M (U.cls fun _ => 5/a.len) :=
      moderate_self.of_le (by ultra with i; exact div_nonneg (by norm_num) a.len_pos.le)
        (s.eventually_M_ge _)
    apply CostLE.of_bound (m.mul_negligible n)
    ultra [env,s.depth_margin w.p a j w.len] with i es dep
    obtain ⟨_,_,_,apx⟩ := es
    let z := (s i).depth w.p a j
    have ho : 0 ≤ overhead w.p w.len a 0 := div_nonneg w.pos.le
      (mul_nonneg ((show (0:ℝ) ≤ 1/2 by norm_num).trans (half_log_prime _))
        (Real.exp_pos _).le)
    have ahead : Ahead w a 0 ((s i).deep w.p j) ((s i).Q ((s i).m ^ 70)) z.age :=
      ⟨apx.large.Q_pos _, (le_add_of_nonneg_right (le_max_of_le_left ho)).trans dep.1,dep.1⟩
    have hx := apx.large.oct_le_Q
      (Nat.le_self_pow (by decide : 70 ≠ 0) (s i).m)
    have box_eq : pitchedBox w.p a ((s i).deep w.p j) z.age = z := by
      exact Box.ext rfl (pitch_age _ _ _ z.pos)
    have bound := apx.deeper hx ahead dep.2
    dsimp only [report,Reading.weather] at bound
    rw [box_eq] at bound
    exact bound

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
