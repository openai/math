module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Maiden
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Half

/-!
# Joint cone pull from static evaluations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

section
variable {X : RatSlot} {d : ℕ} {c : Table}

lemma recover_mass (box : X.Boxes d c) (z : ℍ) {x r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    {h : ℝ} (hh : 0 ≤ h) (B : X.Act)
    (bound : ∀ u : ℚ, |↑u - x| < r → X.Q.mass ((X.Γ u).obj B) ≤ h) :
    (X.P z).mass B ≤ c.recover z x r δ * h := by
  obtain ⟨s, near, recover⟩ := box.recover_lower z x hr hδ
  obtain ⟨_, p, _, k⟩ := (X.P z).bounded B
  have := recover B (p + (d*(1 - angle z x) + δ)) hh
    (fun u hu => (X.Q.mass_lower_le ..).trans (bound u (near u hu)))
  rwa [add_sub_cancel_right, (X.P z).mass_lower_low k] at this

lemma recover_low (box : X.Boxes d c) (z : ℍ) {x r δ : ℝ}
    (hr : 0 < r) (hδ : 0 < δ)
    (B : X.Act) (q : ℝ)
    (bound : ∀ u : ℚ, |↑u - x| < r → X.Q.Low q ((X.Γ u).obj B)) :
    (X.P z).Low (q + (d * angle z x + δ)) B := by
  obtain ⟨s, near, recover⟩ := box.recover_upper z x hr hδ
  rw [((X.P z).cut _ B).low_iff, ← (X.P z).mass_eq_zero_iff]
  have := recover B q le_rfl (fun u hu =>
    (X.Q.mass_eq_zero_iff.mpr (X.Q.upper_zero (bound u (near u hu)))).le)

  rw [mul_zero] at this
  exact this.antisymm ((X.P z).mass_nonneg _)
end

private lemma tail_r {C : TriCat.{0}} (Q : Price C)
    {p f : ℝ} (hf : activeFloor p f) {K : C} (hk : Q.Ge (p - 2/25) K) :
    Q.mass (Q.lower (p + 19/128) K) ≤ 128 * Q.r f K := by
  rcases hf with ⟨lo, hi⟩
  have cut := Q.cut (p+19/128) K
  have h := Q.mass_le_r_margin (δ := 1/128) (by norm_num) (by norm_num) (p := f)
    ⟨((cut.ge_of_ge hk).2).weaken (by linarith), Q.low_mono cut.low (by linarith)⟩
  norm_num only [one_div, inv_inv] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  linarith [Q.r_split f cut, Q.r_nonneg f (Q.upper (p+19/128) K)]

variable {X : RatSlot} {d : ℕ} {b : Book} {w : Watch} {t : ℝ} {y : ℚ}
  {A B K : X.Act} {β : A ⟶ B} {g : B ⟶ K}
  {p f e h : ℝ}

lemma miss_nonneg_any {C : TriCat.{0}} (Q : Price C) (p : ℝ)
    {A B : C} (β : A ⟶ B) : 0 ≤ miss Q p β :=
  sub_nonneg.mpr (Q.rk_le_target ..)

lemma Static.nonneg (hβ : Static X w t y β p f e h) : 0 ≤ e :=
  (miss_nonneg_any ..).trans hβ.start

lemma Static.eval_r (hβ : Static X w t y β p f e h)
    (ty : t ≤ y) (hf : activeFloor p f)
    (tri : X.Act.tri β g) (book : b.Allows d X)
    {u : ℚ} (yu : y ≤ u) (ut : (u : ℝ) ≤ t + 3*w.r) :
    X.Q.r f ((X.Γ u).obj K) ≤ b.bpfCost 4 * e := by
  have hp := w.pos
  have near (s : ℚ) (ts : t-w.r ≤ s) (su : s ≤ u) :
      |(s : ℝ)-t| ≤ 7*w.r := by
    have : (s : ℝ) ≤ u := by exact_mod_cast su
    rw [abs_le]
    constructor <;> linarith
  have lo : t-w.r < y := by linarith
  have ft : f < p - 2/25 := by linarith [hf.2]
  have source (s) (ys : y ≤ s) (su : s ≤ u) :
      X.Q.High f ((X.Γ s).obj A) :=
    hβ.source s (near s (lo.le.trans (by exact_mod_cast ys)) su) ys ft
  apply book.bpf.propagate tri.ext lo yu (by linarith) source
  · intro s ts su
    exact (X.Q.mass_eq_zero_iff.mpr (X.Q.lower_zero
      ((hβ.target s (near s ts su)).1 ft))).le.trans hβ.nonneg
  · rw [← miss_eq (book.budget.exact y tri) (source _ le_rfl yu)]
    exact hβ.start

def Book.turn (b : Book) (w : Watch) (d : ℕ) (t : ℝ) : ℝ :=
  b.rates.recover (w.spot d t) (t + 2*w.r) w.r (1/512) *
    (1 + 128 * |b.bpfCost 4|)

lemma Book.turn_pos (b : Book) (w : Watch) (d : ℕ) (t : ℝ) :
    0 < b.turn w d t :=
  mul_pos (b.rates.recover_pos ..) (by positivity)

lemma Static.prepare (hβ : Static X w t y β p f e h)
    (ty : t ≤ y) (yt : (y : ℝ) ≤ t + w.r) (hf : activeFloor p f)
    (tri : X.Act.tri β g) (book : b.Allows d X) :
    Prepare (X.P (w.spot d t)) B K p
      (b.turn w d t * e) (b.turn w d t * h) := by
  have hp := w.pos
  have near {u : ℚ} (hu : |(u:ℝ) - (t + 2*w.r)| < w.r) :
      |(u:ℝ)-t| ≤ 7*w.r ∧ y ≤ u ∧ (u:ℝ) ≤ t + 3*w.r := by
    rw [abs_lt] at hu
    rw [abs_le]
    have : (y:ℝ) ≤ u := by linarith
    exact ⟨⟨by linarith, by linarith⟩, by exact_mod_cast this, by linarith⟩
  have hh := (X.Q.mass_nonneg _).trans (hβ.mass y
    (by rw [abs_le]; constructor <;> linarith))
  have he := hβ.nonneg
  let z := w.spot d t
  have hd : (0:ℝ) < 1/512 := by norm_num

  have box := book.budget.toBoxes
  have bp := book.bpf.pos 4
  constructor
  · have rc := recover_low box z (x := t+6*w.r) hp hd B (p+2/25) fun u hu =>
      (hβ.target u (by rw [abs_lt] at hu; rw [abs_le]; constructor <;> linarith)).2
    exact (X.P z).low_mono rc (by dsimp [z]; linarith [w.right d t])
  · refine (recover_mass box z hp hd hh B (fun u hu => hβ.mass u (near hu).1)).trans ?_
    dsimp [Book.turn]
    apply mul_le_mul_of_nonneg_right _ hh
    exact le_mul_of_one_le_right (b.rates.recover_pos ..).le (by linarith [abs_nonneg (b.bpfCost 4)])
  · obtain ⟨s, hs, recov⟩ := box.recover_lower z (t + 2*w.r) hp hd
    unfold Book.turn
    rw [mul_assoc, abs_of_pos bp]
    specialize recov K (p + 19/128) (e := (1 + 128 * b.bpfCost 4) * e) (by positivity) (by
      intro u hu
      obtain ⟨near, yu, ut⟩ := near (hs u hu)
      have ht := X.Q.ge_right (box.exact u tri).ext (hβ.target u near).1
        (hβ.source u near yu) (by linarith)
      refine (tail_r _ hf ht).trans ?_
      linarith [hβ.eval_r ty hf tri book yu ut])
    refine ((X.P z).monotone_mass_lower K ?_).trans recov
    dsimp [z]
    linarith [w.left d t]

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
