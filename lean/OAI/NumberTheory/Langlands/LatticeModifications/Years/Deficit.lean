module

public import OAI.NumberTheory.Langlands.LatticeModifications.GlassDuet

/-!
# Pitch-release and duet deficit estimates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Years

set_option autoImplicit false

open FieldSetup MGL Filter Crystal Glass
open scoped _root_.Topology

universe u

lemma pitch_slack {f m : Melody} (h : f.Below m) (x : ℝ) :
    f.pitch x ≤ m.pitch (x+1) := by
  have a : x ≤ x+1 := by linarith
  simpa using ((f.le_tune_sub a).trans (h a)).trans (m.tune_sub_le a)

private lemma deficit {f g m n : Melody} {e d h : ℝ}
    (hh : 0 ≤ h) (hf : f.Below m) (hg : g.Below n)
    (he : m.tune h - f.tune h ≤ e)
    (hd : n.tune h - g.tune h ≤ d) (he' : 0 ≤ e) :
    m.duo n h - f.duo g h ≤ n.pitch (h+1) * e + m.pitch (h+1) * d := by
  have h' : h ≤ h+1 := by linarith
  have a : m.duo g h - f.duo g h ≤ g.pitch h * e :=
    g.duo_bound hh le_rfl fun t ht => by linarith [hf ht]
  have b : m.duo n h - m.duo g h ≤ m.pitch (h+1) * d := by
    rw [m.duo_comm, m.duo_comm]
    exact m.duo_bound (hh.trans h') h' fun t ht => by linarith [hg ht]
  linarith [mul_le_mul_of_nonneg_right (pitch_slack hg h) he']

lemma duet_delta (u v : ℝ) {h ε : ℝ} (hh : 0 ≤ h) (he : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {f g m n : Melody} {a b : ℝ}, f.Below m → g.Below n →

      0 ≤ a → 0 ≤ b →
      m.pitch (h+1) = a * u → n.pitch (h+1) = b * v →
      m.tune h - f.tune h ≤ δ * a → n.tune h - g.tune h ≤ δ * b →
      m.duo n h - f.duo g h ≤ ε * (a * b) := by
  let C := |u| + |v| + 1
  have hc : 0 < C := by unfold C; positivity
  refine ⟨ε/C, div_pos he hc, ?_⟩
  intro f g m n a b hf hg ha hb hm hn he' hd
  refine (deficit hh hf hg he' hd (mul_nonneg (div_pos he hc).le ha)).trans ?_
  rw [hm, hn]
  calc
    _ = (u + v) * (ε/C) * (a*b) := by ring
    _ ≤ C * (ε/C) * (a*b) := by
      have : u + v ≤ C := by unfold C; linarith [le_abs_self u, le_abs_self v]
      gcongr
    _ = _ := by rw [mul_div_cancel₀ _ hc.ne']

variable {I : Type*} {l : Filter I} {f m : I → Melody}

/-- Per-family eventual secant release. `m` may vary with sites and have zero mass. -/
def Lessons (l : Filter I) (f m : I → Melody) : Prop :=
  ∀ {a b h : ℝ}, 0 < a → a < b → b < h → ∀ ε > (0 : ℝ), ∀ᶠ i in l,
    (1-ε) * (h-b) * (m i).pitch a ≤ (f i).tune h - (f i).tune b

lemma Lessons.school (p : Lessons l f m) {d : ℝ} (hd : 0 < d) (k : ℕ)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    ∀ᶠ i in l, (1-η) * (m i).tune (d*k) ≤ (f i).tune (d*((k:ℝ)+2)) := by
  induction k with
  | zero =>
    refine Eventually.of_forall fun i => ?_
    rw [Nat.cast_zero, mul_zero, Melody.tune_nonpos _ le_rfl, mul_zero]
    exact ((f i).tune_nonpos le_rfl).ge.trans ((f i).tune_mono (by positivity))
  | succ k ih =>
    rw [Nat.cast_succ]
    let a := d * (k+1)
    let b := d * ((k:ℝ)+2)
    let h := d * (k+1+2)
    have ha : 0 < a := by unfold a; positivity
    have hb : a < b := by unfold a b; gcongr; norm_num
    have hh : b < h := by unfold b h; gcongr; linarith
    filter_upwards [ih, p ha hb hh η hη] with i hi s
    change _ ≤ (f i).tune b at hi
    change (1-η) * (m i).tune a ≤ (f i).tune h
    have : d*k ≤ a := by unfold a; gcongr; linarith
    have t := mul_le_mul_of_nonneg_left ((m i).tune_sub_le this)
      (sub_nonneg.mpr hη')
    rw [show a - d * k = h - b by unfold a b h; ring, ← mul_assoc] at t
    linarith

lemma Lessons.cost (p : Lessons l f m)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (φ : ℝ → ℝ) (c : Continuous φ)
    (hm : ∀ i t, (m i).tune t = w i * φ t)
    {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) :
    ∀ᶠ i in l, (m i).tune h - (f i).tune h ≤ ε * w i := by
  let d (k : ℕ) := h / ((k:ℝ)+2)
  have hd k : 0 < d k := by unfold d; positivity
  have eq (k : ℕ) : d k * ((k:ℝ)+2) = h := div_mul_cancel₀ _ (by positivity)
  have ds : Tendsto d atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have hs : Tendsto (fun k => d k * (k:ℝ)) atTop (𝓝 h) := by
    have : Tendsto (fun k => h - d k * 2) atTop (𝓝 h) := by
      simpa using (ds.mul_const 2).const_sub h
    exact this.congr (fun k => by linarith [eq k])
  have lim : Tendsto (fun k => (1-d k) * φ (d k*(k:ℝ))) atTop (𝓝 (φ h)) := by
    simpa using (ds.const_sub 1).mul ((c.tendsto h).comp hs)
  obtain ⟨k,hk,hk'⟩ := ((lim.eventually (Ici_mem_nhds (show φ h - ε < φ h by linarith))).and
    (ds.eventually (Iic_mem_nhds zero_lt_one))).exists
  change φ h - ε ≤ (1-d k) * φ (d k*(k:ℝ)) at hk

  filter_upwards [p.school (hd k) k (hd k) hk'] with i hi
  rw [eq k, hm] at hi
  rw [hm]
  linarith [mul_le_mul_of_nonneg_left hk (hw i)]

end OAI.NumberTheory.Langlands.LatticeModifications.Years
