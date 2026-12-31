module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Station
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Stub
import OAI.NumberTheory.Langlands.GaloisReciprocity.Defect
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.SoftGaussian
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.StubLevel

/-!
# Wind coupons

Stage cost guarantee on the physical row and column tags of each station,
with a pad fixed in advance.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Scale} {P : Season m}

def Coupon {S} {X : Screen S} (p : Fee X) {A} (w : X.Flag A)
    (r c ε : ℝ) : Prop :=
  ∃ R ≥ r, ∃ v : X.Flag A, v.InRange (-R) R ∧ p.toll R v ≤ ↑c ∧ dist w v ≤ ε

abbrev Modem.duo (m : Modem E) (s : Scale) := (m.foyer s).prod (m.pack s).Solo

namespace Station

variable (r : Station m s)

def action (q : Side) (i : r.g.Addr) : (m.duo s).Gate (m.duo s) :=
  match q with
  | .low => shove (r.f.row i)
  | .high => stroke (r.f.col i)

def ping (q : Side) (i : r.g.Addr) : r.g.S.Flag (m.duo s) :=
  r.T.tag (Thermal.target (r.action q i)) (Thermal.polarity q)

abbrev duoPort := r.p.prod (Port.refl (m.pack s).Solo)

lemma strike_eq (q i) : r.strike q i = r.duoPort.engage (r.action q i) := by cases q <;> rfl

lemma sparkle_eq (q i) :
    (r.drum q).sparkle (r.strike q i) = r.g.S.run r.duoPort (r.ping q i) := by
  rw [drum, Thermal.drum_sparkle, strike_eq, ping, Thermal.run_tag]
  unfold Thermal.target
  rw [Port.trans_assoc, ← Port.trans_engage, ← Port.trans_assoc]
  simp [duoPort]

/-- Coupons for the duo endpoint, with passive pad. -/
def Offers (pad : Alphabet) (l a c ε : ℝ) : Prop :=
  ∀ q b, s.Mid b → l ≤ b.band.len →
    Coupon (r.g.F.fee (r.g.box .low b))
      ((r.low b).run (.left _ pad) ((r.low b).draw (r.ping q)))
      a (c * formatCost b) ε

end Station

namespace Network

variable {I : Type} {U : UFrame I} {s : Frame U} (z : Network m s)

/-- Bandwidth no smaller than a fixed `l`. All constants of approximation
may depend on `l`. Pad may not. -/
def Offers (pad : I → Alphabet) : Prop :=
  ∀ (l a ε : ℝ), 0 < l → 1 ≤ a → 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ i in U.f, (z.r i).Offers (pad i) l a c ε

end Network

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-! Estimating fees with coupons. -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coupon
open Pitch
variable {S : Static} {X : Screen S} {A B : Alphabet}
variable {p : Fee X} {w w' : X.Flag A} {r r' c c' ε ε' : ℝ}

lemma mono (h : Coupon p w r c ε)
    (hr : r' ≤ r) (hc : c ≤ c') (he : ε ≤ ε') : Coupon p w r' c' ε' := by
  obtain ⟨R,a,v,t,g,e⟩ := h
  exact ⟨R,hr.trans a,v,t,g.trans (EReal.coe_le_coe hc),e.trans he⟩

lemma near (h : Coupon p w' r c ε') (d : dist w w' ≤ ε) : Coupon p w r c (ε + ε') := by
  obtain ⟨R,a,v,t,g,e⟩ := h
  exact ⟨R,a,v,t,g,(dist_triangle ..).trans (add_le_add d e)⟩

lemma run (h : Coupon p w r c ε) (f : Port A B) : Coupon p (X.run f w) r c ε := by
  obtain ⟨R,a,v,t,g,e⟩ := h
  exact ⟨R,a,_,X.run_inRange f t,by rwa [Fee.toll_run],by rwa [Rack.dist_run]⟩

lemma add (h : Coupon p w r c ε) (k : Coupon p w' r' c' ε') :
    Coupon p (w+w') (r+r') (c+c') (ε+ε') := by
  obtain ⟨R,a,v,t,g,e⟩ := h
  obtain ⟨R',a',v',t',g',e'⟩ := k
  refine ⟨R+R',add_le_add a a',v+v',?_,?_,?_⟩
  · rw [neg_add]
    exact inRange_add t t'
  · rw [EReal.coe_add]
    exact (p.toll_add_le _ _ ⟨_,_,t⟩ ⟨_,_,t'⟩).trans (add_le_add g g')
  · rw [← Score2.coneAdd_eq, ← Score2.coneAdd_eq]
    exact (dist_coneAdd_le ..).trans (add_le_add e e')

lemma scale (h : Coupon p w r c ε) {t} (ht : 0 ≤ t) :
    Coupon p (w.scale t) (t*r) (t*c) (t*ε) := by
  obtain ⟨R,a,v,b,g,e⟩ := h
  refine ⟨t*R,by gcongr,v.scale t,?_,?_,?_⟩
  · rw [← mul_neg]
    exact inRange_scale b ht
  · rw [Fee.toll, Fee.pay_scale _ _ ht, mul_assoc, EReal.coe_mul, EReal.coe_mul t c,
      ← EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr ht) (EReal.coe_ne_top _)]
    exact mul_le_mul_of_nonneg_left g (EReal.coe_nonneg.mpr ht)
  · rw [← Score2.dilate_eq, ← Score2.dilate_eq, dist_dilate _ _ ht]
    exact mul_le_mul_of_nonneg_left e ht

lemma play (p : Fee X) {d : S.Flag A} (h : d.InRange (-r) r) :
    Coupon p (X.play d) r (2*r*p.total) 0 := by
  refine ⟨_,le_rfl,_,X.play_inRange h,?_,(dist_self _).le⟩
  rw [Fee.toll, Fee.pay_play, ← EReal.coe_add]
  refine EReal.coe_le_coe ?_
  rw [← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ p.total_nonneg
  rw [two_mul]
  refine add_le_add ?_ le_rfl
  simpa using Score.mean_monotone d.l2.l1 (Score.bounded_constant _).l2.l1 h.2

lemma play_hum (p : Fee X) (d : S.Flag A) {v} (h : Hum d v)
    (t m : ℝ) (ht : 0 < t) (hv : v ≤ t^2) (hm : 0 ≤ m) :
    Coupon p (X.play d) (m*t) (2*(m*t)*p.total) (√(12*t^2*Real.exp (-m))) := by
  let f := clip (m*t) d
  have hf := clip_range (mul_nonneg hm ht.le) d
  rw [← add_zero (√(_))]
  refine (play p hf).near ?_
  have q : dist d f ^ 2 ≤ _ :=
    clip_gaussian h.law hm ht (by rwa [Real.coe_toNNReal _ h.nonneg])
  rw [Screen.dist_play]
  exact (mul_le_of_le_one_left dist_nonneg X.rank_le_one).trans
    (Real.le_sqrt_of_sq_le q)

open ProbabilityTheory _root_.MeasureTheory

lemma threshold (t : ℝ) (h : 0 < ε) :
    ∃ a ≥ 1, ∃ δ > 0, ∃ k > 0, ∀ (C : ℝ), 0 < C →
      ∀ (g : Geo) (b : Box) {B : Alphabet} (d : (g.F.slot (g.box .low b)).Flag B),
      Hum d 1 → Coupon (g.F.fee _) d a (C * formatCost b) δ →
        g.Stub b (d.ge t) ε (C/k) := by
  let G := gaussianReal 0 1
  have : NullSingletonClass G := nullSingletonClass_gaussianReal one_ne_zero
  obtain ⟨U,su,op,lu⟩ := Set.exists_isOpen_lt_of_lt (μ := G) {t} (ENNReal.ofReal (ε/2))
    (by rw [measure_singleton]; positivity)
  obtain ⟨r,rp,s⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (op.mem_nhds (su rfl))
  let k := r/2
  have kp : 0 < k := half_pos rp
  refine ⟨max 1 (|t|+k),le_max_left ..,√(ε/2)*k, by positivity,k,kp,
    fun C cp g b B d hd q => ?_⟩
  obtain ⟨R,a,v,vt,cost,dv⟩ := q
  have hi := (le_max_right _ _).trans a
  refine g.stub_level b d v kp (by positivity)
    (by linarith [neg_le_abs t]) (by linarith [le_abs_self t]) vt ?_ ?_
  · rwa [← mul_assoc, mul_div_cancel₀ _ kp.ne']

  · rw [hd.law, Real.toNNReal_one, show 2*k = r by dsimp [k]; ring, ← Real.closedBall_eq_Icc]
    refine (add_le_add (show G.real _ ≤ ε/2 from ?_) (show _ ≤ ε/2 from ?_)).trans
      (by linarith)
    · exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((measure_mono s).trans lu.le)
    · rw [div_le_iff₀ (by positivity)]
      simpa only [mul_pow,Real.sq_sqrt (show 0 ≤ ε/2 by positivity)]
        using pow_le_pow_left₀ dist_nonneg dv 2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Coupon
