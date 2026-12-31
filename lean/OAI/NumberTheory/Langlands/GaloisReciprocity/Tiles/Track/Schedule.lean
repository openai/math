module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Ticket
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Tower

/-!
# Schedule parameters and budgets
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands
open Logic.Langlands.Pulse Real

variable [Scope] {T : ∀ [Tick], ℝ} {κ : HR}

lemma stride_glim : glim (stride T) = (glim T).log ^ 8 / 8 := by pulse; rfl

lemma stops_glim : glim (stops T).P = (glim (stride T) / 8).exp := by pulse; rfl

private lemma eighth {x y : HR} (h : x ≺ₙ y) : x ≺ₙ y / 8 :=
  h.trans_le (by
    rw [leO_iff]
    exact ⟨8,by rw [abs_div]; norm_num; linarith⟩)

lemma stride_log (h : Huge (glim T)) : (glim T).log ≺ₙ glim (stride T) := by
  have l := huge_log h
  rw [stride_glim]
  apply eighth
  have l' := l.mono (le_self_pow₀ (limited_one.lt l).le (show 7 ≠ 0 by decide))
  have e := (mul_ltO_mul_right l.pos.ne').mpr l'.2
  rw [pow_succ _ 7]
  simpa only [one_mul] using e

lemma stride_huge (h : Huge (glim T)) : Huge (glim (stride T)) := by
  apply (huge_log h).mono ((stride_log h).lt _).le
  rw [stride_glim]
  positivity

lemma stride_gap (h : Huge (glim T)) : PowerGap (glim (stride T)) (glim T) := by
  rw [stride_glim]
  apply (gap_log h).mono_left
  apply (moderate_self.pow 8).of_le (by positivity)
  exact div_le_self (by positivity) (by norm_num)

lemma stops_gap (h : Huge (glim T)) : PowerGap (glim T) (glim (stops T).P) := by
  have e := powerGap_ex (huge_log h)
    (div_pos (stride_huge h).pos (by norm_num)) (eighth (stride_log h))
  rwa [ex_log h.pos,← stops_glim] at e

lemma slow_stats (h : Huge (glim T)) :
    Huge (glim (Pack.slow T)) ∧ PowerGap (glim (Pack.slow T)) (glim (stride T)) := by
  have e : glim (Pack.slow T) = (glim T).log.log.log.log.log := by pulse; rfl
  rw [e]
  have h₁ := huge_log h
  have h₂ := huge_log h₁
  have h₃ := huge_log h₂
  have h₄ := huge_log h₃
  exact ⟨huge_log h₄,
    ((gap_log h₄).trans ((gap_log h₃).trans ((gap_log h₂).trans (gap_log h₁)))).mono_right
      (stride_log h).le.moderate⟩

lemma pick_season (h : Huge (glim T)) (g : Huge κ) (small : Moderate (glim T) κ) :
    ∃ _ : Clock, Season T ∧ base = κ ∧ PowerGap (glim T) rate := by
  have s := stops_gap h
  have n := h.mono (s.ltO.lt (by rw [stops_glim]; exact (ex_pos _).le)).le
  obtain ⟨r,hr,tr,rp⟩ := between_gap h n s
  obtain ⟨f,hf,rf,fp⟩ := between_gap hr n rp
  let : Clock := ⟨κ,r,f,g,hr,tr.mono_left small,hf,rf⟩
  exact ⟨inferInstance,⟨h,fp⟩,rfl,tr⟩

lemma slow_season (h : Huge (glim T)) (hk : Infinitesimal κ) :
    ∃ _ : Clock, Season T ∧ Negligible base κ := by
  let x := |κ| + (glim T)⁻¹
  have p : 0 < x := add_pos_of_nonneg_of_pos (abs_nonneg _) (inv_pos.mpr h.pos)
  have g := huge_inv.mpr ⟨p,hk.abs.add h.infinitesimal_inv⟩
  have le : x⁻¹ ≤ glim T := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr h.pos)
      (le_add_of_nonneg_left (abs_nonneg _))
  obtain ⟨clk,s,e,_⟩ := pick_season h (huge_log g)
    ((leO_of_le g.pos.le le).moderate.trans (gap_log g).moderate)
  refine ⟨clk,s,?_⟩
  rw [e]
  apply ((negligible_iff p.ne').mpr (gap_log g).not_moderate).mono
  apply leO_of_abs_le
  rw [abs_of_pos p]
  exact le_add_of_nonneg_right (inv_nonneg.mpr h.pos.le)

variable [Clock]

lemma tiny_ink (m : Moderate base κ) {x : ∀ [Tick], ℝ} :
    Negligible κ (ink x) ↔ Negligible κ (glim x) := by
  have g := m.of_negligible (ink_gap x)
  constructor
  · intro h; simpa only [sub_add_cancel] using g.add h
  · intro h; simpa only [sub_sub_cancel] using h.sub g

lemma stride_huge' (h : Season T) : Huge (glim (stride T)) := stride_huge h.time

lemma stride_small (h : Season T) : glim (stride T) ≺ₙ glim T := (stride_gap h.time).ltO

lemma Season.log_fuel (h : Season T) : fuel.log ≺ₙ glim (stride T) := by
  have hp : Huge (glim (stops T).P) :=
    h.time.mono ((stops_gap h.time).ltO.lt (by rw [stops_glim]; exact (ex_pos _).le)).le
  have e := ltO_log flush hp h.tall
  rw [stops_glim, log_ex] at e
  exact e.trans_le (leO_of_abs_le (by rw [abs_div]; apply div_le_self (abs_nonneg _); norm_num))

omit [Clock] in
lemma wide_good {M : Mission} (g : {p | ¬M.good p}.Finite) {x : ∀ [Tick], ℝ} (h : Huge (glim x)) :
    Often (∀ p : Nat.Primes, x - 2 ≤ log p.val → M.good p) := by
  let f (p : Nat.Primes) := log p.val
  obtain ⟨B,hB⟩ := (g.image f).bddAbove
  pulse [(limited_std (B+2)).lt h] with hb
  intro p hp
  by_contra e
  have : log p.val ≤ B := hB (Set.mem_image_of_mem f e)
  linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
