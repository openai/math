module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChartAPI
public import OAI.NumberTheory.Langlands.Space
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Fund
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Capacity via funded bands

Increase the entropy radius parameter from R to 3R (with budget
constant absorbing this). The auxiliary horizontal width W is

* H + wR in the normal case,
* H + wR + wc(M + 3R) in the tiny case,

within which we fill width B = H + wR by the request band and its
partner.
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet

open Filter Real Thick Fold

variable {K P : GField} {r : Request K P} {s : Press r} {J : Band K.G}
    {c H d T w M R S Z err : ℝ}

/-- S: extra width factor; Z: residual leakage factor. -/
private def Mode (J : Band K.G) (c M R S Z : ℝ) : Prop :=
  (Budget.Coarse J M ∧ S = 0 ∧ Z = c*(M+(3*R)^8)+1) ∨
  (log (NumberField.rootDiscr K) ≤ M ∧ S = c*(M+3*R) ∧ Z = exp (-(3*R)))

private lemma select (hc : 1 ≤ c) (hd : 0 ≤ d) (hw : 0 ≤ w)
    (hj : r.world.Short J)
    (hb : r.budget (10000*c) H d T w J err) :
    ∃ M R S Z, Budget.Fits (10000*c) (logPrime r.anchor) H d T w J M R ∧
      Mode J c M R S Z ∧ 0 ≤ S ∧ S ≤ c*(M+3*R) ∧
      w^2 * exp J.right * (Z + (R+S+1)*J.span) + d*w*S ≤ err := by
  obtain ⟨M,R,hf,hor⟩ := hb
  change J.span ≤ 1/10 at hj
  have hc0 : 0 ≤ c := by linarith
  have hR1 : 1 ≤ R := by linarith [hf.threshold]
  have hR : 0 ≤ R := by linarith
  have hp := le_mul_of_one_le_left hR hc
  have hm := hf.nonneg
  have hm0 := mul_nonneg hc0 hm
  rcases hor with ⟨hcj,rfl⟩ | ⟨hrt,rfl⟩
  · refine ⟨_,_,_,_,hf,.inl ⟨hcj,rfl,rfl⟩,le_rfl,by positivity,?_⟩
    rw [mul_zero, add_zero, add_zero, Budget.normal, mul_left_comm (10000*c)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h8 : R ≤ R^8 := by simpa using pow_le_pow_right₀ hR1 (by decide : 1 ≤ 8)
    linarith [mul_le_mul_of_nonneg_left h8 hc0,
      mul_le_mul_of_nonneg_left hj (add_nonneg hR zero_le_one)]
  · refine ⟨_,_,_,_,hf,.inr ⟨hrt,rfl,rfl⟩,by positivity,le_rfl,?_⟩
    rw [Budget.tiny, mul_add (10000*c), mul_left_comm (10000*c), mul_left_comm (10000*c) (d*w)]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add (10000*c), ← mul_assoc (10000*c)]
      exact add_le_add ((exp_le_exp.mpr (by linarith : -(3*R) ≤ -R)).trans
        (le_mul_of_one_le_left (exp_pos _).le (by linarith)))
        (mul_le_mul_of_nonneg_right (by linarith) J.span_nonneg)
    · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private lemma width (hc : 1 ≤ c) (hw : 0 ≤ w)
    (hf : Budget.Fits (10000*c) (logPrime r.anchor) H d T w J M R)
    (hS : S ≤ c*(M+3*R)) : H + w*R + w*S ≤ w * exp (3*R) := by
  refine (add_le_add (add_le_add hf.width le_rfl) le_rfl).trans ?_
  rw [← mul_add, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ hw
  have hR := add_one_le_exp R
  have hex : 1 ≤ exp R := by linarith [hf.threshold]
  have hel : 2 + 4*c ≤ exp R * exp R :=
    (show _ ≤ exp R by linarith [hf.threshold]).trans (le_mul_of_one_le_left (exp_pos _).le hex)
  have hm := mul_le_mul_of_nonneg_left
    (show M + 3*R ≤ 4*exp R by linarith [hf.cap]) (by linarith : 0 ≤ c)
  rw [show 3*R = R + R + R by ring, exp_add, exp_add]
  linarith [mul_le_mul_of_nonneg_right hel (exp_pos R).le]

private lemma invoice
    {ε W Y L : ℝ} (hW : W = H + w*R + w*S)
    (hw : 0 ≤ w) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (ht : T ≤ w * exp J.right * exp R)
    (hy : w*J.mass + Y = K.d * (H + w*R))
    (hl : L ≤ W*w*J.cost + K.d * w^2 * exp J.right * Z)
    (he : w^2 * exp J.right * (Z + (R+S+1)*J.span) + d*w*S ≤ err) (hε : 0 < ε) :
    L + (K.d * W - Y)*d + T*((J.profile w).mass * exp (-R)) <
      K.d * (H * cost w J + d * mass w J + err + ε) := by
  have hd : 0 < (K.d:ℝ) := by rw [← K.card_G]; exact_mod_cast Nat.card_pos
  have hm := J.mass_le_span
  rw [K.card_G] at hm
  have hc : J.cost ≤ K.d * J.span * exp J.right :=
    (Band.cost_le J.le_hull).trans (by gcongr)
  have hh : T * exp (-R) ≤ w * exp J.right := by
    refine (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans ?_
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  have ha := mul_le_mul hh hm J.mass_nonneg (by positivity)
  have hf (x y : ℝ) : (K.d:ℝ) * (x * (w * (y / K.d))) = x * (w * y) := by
    rw [mul_left_comm, mul_left_comm (K.d:ℝ), mul_div_cancel₀ _ hd.ne']
  subst W
  rw [Band.mass_profile, max_eq_left hw, cost, mass, K.card_G]
  simp only [mul_add (K.d:ℝ), hf]
  have hh1 := mul_le_mul_of_nonneg_left he hd.le
  have hh2 := mul_le_mul_of_nonneg_left hc (show 0 ≤ w^2*(R+S) by positivity)
  have hh3 := mul_le_mul_of_nonneg_left ha hw
  linarith only [hl, hh1, hh2, hh3, congrArg (d * ·) hy, mul_pos hd hε]

public lemma Press.Law.mark_disjoint [OrbitLaw] (hs : s.Law)
    {B W} {x y : StepProfile K.G} (h : FitsPeak s B (x ⊔ y))
    (hle : B ≤ W) (hd : Disjoint x y) :
    s.ink.mark W y ⊓ s.ink.mark W x = ⊥ := by
  have hx := (h.mono hs le_sup_left).cost hs
  have hy := (h.mono hs le_sup_right).cost hs
  apply Eq.symm
  apply eq_of_le_of_rk_ge bot_le
  have he := rk_sup_add_rk_inf (s.ink.mark W x) (s.ink.mark W y)
  rw [← hs.paint.join, hs.mass_at ((h.cost hs).trans hle), hs.mass_at (hx.trans hle),
    hs.mass_at (hy.trans hle), StepProfile.sup_eq_add hd, StepProfile.mass_add] at he
  rw [inf_comm, rk_bot]
  exact (add_eq_left.mp he).le

private lemma leakage [OrbitLaw] {B W : ℝ} {y : StepProfile K.G}
    (hs : s.Law) (hp : s.Price c)
    (hc : 1 ≤ c) (hw : 0 < w) (hj : r.world.Short J)
    (hf : Budget.Fits (10000*c) (logPrime r.anchor) H d T w J M R)
    (hm : Mode J c M R S Z)
    (hWW : W = B + w*S)
    (hB : w * logPrime r.anchor ≤ B) (hle : B ≤ W)
    (hW : 0 ≤ W) (hW' : W ≤ w * exp (3*R))
    (h : FitsPeak s B (J.profile w ⊔ y)) (hd : Disjoint (J.profile w) y) :
    (scorch s.R (w * exp J.right * exp (3*R)) (s.ink.mark W (J.profile w))).pair
        (.ind (s.ink.mark W y)) ≤
      W*w*J.cost + K.d * w^2 * exp J.right * Z := by
  have hr : R ≤ 3*R := by linarith [hf.threshold]
  have hpa {F : GField} {I : Band F.G} (f : K.G → F.G) (hf' : Function.Surjective f)
      (e : J = I.comap f) (hrd : log (NumberField.rootDiscr F) ≤ M) :
      Ink.Params r.anchor c W w I J.right (3*R) M := by
    refine ⟨hW,hw,?_,by linarith [hf.threshold],hf.anchor.trans hr,hW',
      hf.cap.trans (exp_le_exp.mpr hr),?_,hrd⟩
    · change J.right - J.left ≤ 1/10 at hj
      rintro ⟨b,g⟩ hbg
      obtain ⟨g,rfl⟩ := hf' g
      have hJ : (b, g) ∈ J := e.symm ▸ hbg
      have hh : b ∈ Set.Ico J.left J.right := J.le_hull hJ
      exact ⟨(show J.right - 1 / 8 ≤ J.left by linarith).trans hh.1,hh.2⟩
    · intro g
      obtain ⟨g,rfl⟩ := hf' g
      exact (show (I.comap f).PiecesLE (exp M) from e ▸ hf.pieces) g
  have hk : 0 ≤ w * exp J.right * exp (3*R) := by positivity
  rcases hm with ⟨⟨F,hF,hrd,I,e⟩,_,rfl⟩|⟨hrd,rfl,rfl⟩
  · obtain ⟨u,hu,hb⟩ := hp.coarse F hF _ _ I _ _ _
      (hpa _ (GField.surjective_res hF) e hrd)
    rw [← e] at hu hb
    refine (scorch_leak hs.flat hk (hs.mark_disjoint h hle hd) hb hu).trans ?_
    have ex : exp (3*R) * exp (-(3*R)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    apply le_of_eq
    linear_combination w^2 * exp J.right * (K.d:ℝ) * ex
  · exact hp.leakage W w J J.right (3*R) M
      (hpa id Function.surjective_id rfl hrd) B hB
      (le_of_eq (by rw [hWW]; ring)) y hd.eq_bot
      (h.mono hs le_sup_right) _ hk le_rfl _ (scorch_optim hk)

public theorem chart_capacity [OrbitLaw] [PitchAPI] (hc : 1 ≤ c) :
    Capacity c (10000*c) := by
  intro K P r H d T w J err ε hH hd hT hw hj hb hε
  obtain ⟨M,R,S,Z,hf,hm,hS,hS',he⟩ := select hc hd hw.le hj hb
  let B := H + w*R
  let W := B + w*S
  have hR1 : 1 ≤ R := by linarith only [hc,hf.threshold]
  have hR : 0 ≤ R := zero_le_one.trans hR1
  have hB : w * logPrime r.anchor ≤ B :=
    (mul_le_mul_of_nonneg_left hf.anchor hw.le).trans (le_add_of_nonneg_left hH)
  have hHB : H ≤ B := le_add_of_nonneg_right (by positivity)
  have hle : B ≤ W := le_add_of_nonneg_right (by positivity)
  have hW : 0 ≤ W := hH.trans (hHB.trans hle)
  have hW' : W ≤ w * exp (3*R) := width hc hw.le hf hS'
  have ht : T ≤ w * exp J.right * exp R := (le_add_of_nonneg_left hd).trans hf.height
  have hη : 1 - exp (-R) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hR)), sub_le_self _ (exp_pos _).le⟩
  have hk : 2*T ≤ exp (-R) * (w * exp J.right * exp (3*R)) := by
    rw [mul_left_comm, ← exp_add, show -R + 3*R = R + R by ring, exp_add,
      ← mul_assoc, mul_comm _ (exp R)]
    exact mul_le_mul (by linarith only [hR1,add_one_le_exp R]) ht hT (exp_pos _).le
  filter_upwards [eventually_ge_atTop W]
  intro D hWD s Ω A l C ν hp ha hC hν hrest
  have hs := ha.law
  have hJ : J.span ≤ logPrime r.anchor := by
    rw [← hs.star_L]
    exact (show J.span ≤ 1/10 from hj).trans ((by norm_num : (1:ℝ)/10 ≤ 1/2).trans
      s.phase_valid.L_bound)
  obtain ⟨y,hxy,hmass,h⟩ := hs.partner hw.le hJ hB
  have hl := leakage hs hp hc hw hj hf hm rfl hB hle hW hW' h hxy
  rw [Band.mass_profile, max_eq_left hw.le] at hmass
  have hin := invoice rfl hw.le hR hS ht hmass hl he hε
  have hx := h.mono hs le_sup_left
  have hy := h.mono hs le_sup_right
  exact hC.fund ha hν (hrest.trans_le (hHB.trans hle)) hWD
    (hx.admit hs (hle.trans hWD)) ((hx.cost hs).trans hle)
    (hy.admit hs (hle.trans hWD)) ((hy.cost hs).trans hle)
    (by positivity) hd hT hη hk hin

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet
