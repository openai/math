module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.WindowOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.PayOps

/-!
# Deep synthesis: buying Handy flags

Given synthesis stubs and a target amplitude, bound range and error
on a working window.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Analysis.Langlands

open Logic.Langlands.Pulse Real

lemma toll_scaled {S : Static} {Y : Screen S} (p : Fee Y)
    {A : Alphabet} (x : Y.Flag A) (R : ℝ) {a : ℝ} (h : 0 ≤ a) :
    p.toll (a*R) (x.scale a) = (a:EReal) * p.toll R x := by
  rw [Fee.toll,Fee.toll,p.pay_scale x h,mul_assoc,EReal.coe_mul]
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr h) (EReal.coe_ne_top _)]


variable {M : Mission}

lemma Stage.Stub.resize {L : Stage M} {s : Side} {b : Band}
    {A : Alphabet} {x : (L.slot s b).Flag A} {cost R err : ℝ}
    (w : L.Stub s b cost R err x) {a : ℝ} (h : 0 ≤ a) :
    L.Stub s b (a*cost) (a*R) (a*err) (x.scale a) := by
  obtain ⟨y,r,c,d⟩ := w
  refine ⟨y.scale a, ?_, ?_, ?_⟩
  · rw [← mul_neg]; exact r.scale h
  · rw [toll_scaled _ _ _ h,EReal.coe_mul]
    exact mul_le_mul_of_nonneg_left c (EReal.coe_nonneg.mpr h)
  · rw [← Score2.dilate_eq, ← Score2.dilate_eq, dist_dilate _ _ h]
    exact mul_le_mul_of_nonneg_left d h

lemma Stage.Synth.resize {L : Stage M} {s : Side} {b : Band} {P : ℝ}
    (h : L.Valid P) {A X B : Alphabet} {N J K : ℕ} {T R : ℝ}
    {r : L.pane s b → Port X B} (w : L.Synth s b K T R N J A r)
    (p : 0 < J * log N) {u : ℝ} (hu : 0 ≤ u) :
    let a := u * √(J * log N)
    L.Stub s b (a * b.cost s K R) (a*R) (a * (K * (√(T / log N) + R⁻¹)))
      ((L.pix s b).paint L.F (fun i =>
        L.tag ((r i).trans (.left _ A)) (if s = .low then -u else u))) := by
  intro a
  have ha : 0 ≤ a := by unfold a; positivity
  have e : a * ((if s = .low then -1 else 1) / √(J * log N)) =
      if s = .low then -u else u := by
    rw [← mul_div_assoc]
    split <;> dsimp [a] <;> field_simp
  have g := Stage.Stub.resize w ha
  unfold Stage.tag at *
  rw [← Pixel.paint_run _ h.sound.toSlotLaw, ← Pixel.paint_scale _ h.sound.toSlotLaw] at g
  simpa only [← Climate.tag_trans,h.climate.scale_tag _ _ ha,e] using g


variable [Scope] [Clock] {L : ∀ [Tick], Stage M} {P : ∀ [Tick], ℝ}
  {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
  {N J : ∀ [Tick], ℕ} {u T : ∀ [Tick], ℝ}

section

lemma synth_haze {R : ∀ [Tick], ℝ} (wide : Wide R)
    (m : Moderate base (glim (u * √(J * log N))))
    (p : Often (0 < log N)) (t : Often (0 ≤ T))
    (small : Negligible base (glim (u^2 * J * T))) (K : ℕ) :
    Negligible base (glim (u * √(J * log N) * (K * (√(T / log N) + R⁻¹)))) := by
  have e : Negligible base (glim (u * √(J*log N) * √(T/log N))) := by
    apply negligible_of_sq
    convert small using 1
    pulse [p,t] with p t
    rw [mul_pow,mul_pow,sq_sqrt (by positivity),sq_sqrt (by positivity)]
    field_simp
  convert (limited_std K).moderate.mul_negligible
    (e.add (m.mul_negligible wide.invNegl)) using 1
  pulse; ring

lemma synth_gain
    (p : Often (0 < log N)) (m : Moderate base (glim (u^2 * (J * log N)))) :
    Moderate base (glim (u * √(J * log N))) := by
  refine (moderate_one.add m).of_abs_le ?_
  pulse [p] with pos
  set a := u * √(J * log N)
  rw [show u^2 * (J * log N) = a^2 by dsimp [a]; rw [mul_pow,sq_sqrt (by positivity)]]
  rw [abs_of_pos (show 0 < 1 + a^2 by positivity)]
  linarith [sq_nonneg (|a| - (1/2)), sq_abs a]

end

lemma sqrt_cap_le [Tick] : √cap ≤ cap :=
  by nlinarith [cap_ge,sq_sqrt (zero_le_one.trans cap_ge)]

lemma sqrt_cap_budget : Wide (√cap) ∧ Moderate rate (glim (√cap)) := by
  have m : Moderate rate (glim cap) := by rw [glim_cap]; exact moderate_self
  refine ⟨⟨?_,?_⟩,m.of_le (by pulse; positivity) (by pulse; exact sqrt_cap_le)⟩
  · pulse; exact Real.sqrt_pos.mpr (one_pos.trans_le cap_ge)
  · apply not_moderate.mp
    intro e
    have := e.pow 2
    have eq : glim (√cap) ^ 2 = rate := by rw [← glim_cap]; pulse; exact sq_sqrt (by linarith [cap_ge])
    exact between.not_moderate (eq ▸ this)

lemma sqrt_cap_range (pay : rate ≤ (glim T).exp) :
    Often (√cap ∈ Set.Icc 1 (exp T)) := by
  rw [← glim_cap] at pay
  pulse [pay] with e
  exact ⟨one_le_sqrt.mpr cap_ge,sqrt_cap_le.trans e⟩



omit [Scope] [Clock] in
lemma Stage.Stub.allow {L : Stage M} {s : Side} {b : Band}
    {A : Alphabet} {x : (L.slot s b).Flag A} {cost R R' err : ℝ}
    (w : L.Stub s b cost R err x) (p : 0 ≤ R) (le : R ≤ R') :
    L.Stub s b (cost + R' * (L.fee s b).total) R' err x := by
  obtain ⟨y,r,c,d⟩ := w
  refine ⟨y,r.mono (neg_le_neg le) le,?_,d⟩
  rw [EReal.coe_add,Fee.toll]
  have : 0 ≤ (R * (L.fee s b).total : ℝ) := mul_nonneg p (Fee.total_nonneg _)
  exact add_le_add (le_trans (le_add_of_nonneg_right (EReal.coe_nonneg.mpr this)) c) le_rfl

lemma World.total_price (w : World L P) (hb : Window b) :
    Price b s (cap * (L.fee s b).total) := by
  have h := w.bench hb s
  have p : Price b s (b.shape L.D s).energy := h.energy
  have c := p.mono (g := (L.fee s b).total) (by
    pulse [works_slot w.works,h.reg] with f r
    exact ⟨Fee.total_nonneg _,(f.fee_total r).le⟩)
  exact c.mul (by rw [glim_cap]; exact moderate_self)

lemma handy_of_synth (w : World L P) (hb : Window b) {A X B : ∀ [Tick], Alphabet}
    {r : ∀ [Tick], L.pane s b → Port X B} {K : ℕ}
    (hu : Often (0 ≤ u)) (size : Moderate base (glim (u^2 * log (Nat.card X))))
    (p : Often (0 < log N)) (j : Often (0 < J)) (t : Often (0 ≤ T))
    (m : Moderate base (glim (u^2 * (J * log N))))
    (small : Negligible base (glim (u^2 * J * T)))
    (buy : Often (L.Synth s b K T (√cap) N J A r)) :
    Handy ((L.pix s b).paint L.F (fun i =>
      L.tag ((r i).trans (.left _ A)) (if s = .low then -u else u))) := by
  have g := synth_gain p m
  obtain ⟨wide,c⟩ := sqrt_cap_budget
  apply handy_of_stub hb _
    (((hb.price s K c).mul (between.moderate.trans g)).add (w.total_price hb))
    (synth_haze wide g p t small K)
  · pulse [buy,p,j,hu,w.valid,wide.top g] with a lp jp up v e
    exact (a.resize v (by positivity) up).allow (by positivity)
      ((mul_le_mul_of_nonneg_right e (by positivity)).trans_eq
        (mul_self_sqrt (by linarith [cap_ge])))
  · apply Mild.paint _ (works_slot w.works)
    intro i
    exact mild_tag w.climate _ (by
      convert size using 1
      pulse
      split
      · rw [neg_sq]
      · rfl)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
