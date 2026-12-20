module

public import OAI.NumberTheory.RankCircuits.Freeze.Column

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Matrix MatTrop


@[internal] def slack (t : ℝˢ) : ℝˢ :=
  (hexp (U^5500+t*W))⁻¹

section
variable {t u : ℝˢ}

theorem slack_range (ht : |t| ≤ clockCap) :
    (expU 5500)⁻¹ ≤ slack t ∧ slack t ≤ (expU 5498)⁻¹ := by
  have h : U^(5498+1) ≤ U^5500+t*W ∧ U^5500+t*W ≤ U^(5500+1) := by
    rw [show 5498+1=5499 from rfl,show 5500+1=5501 from rfl]; trop
  unfold expU slack
  standardize with h
  exact ⟨inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h.2),
    inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h.1)⟩

theorem slack_retreat (h : u+1 ≤ t) : slack t ≤ slack u / expU 1023 := by
  have a : (U^5500+u*W)+U^(1023+1) ≤ U^5500+t*W := by
    change _ + W ≤ _
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ W by trop)]
  unfold slack expU
  standardize with a
  rw [← inv_mul_eq_div, ← _root_.mul_inv_rev, ← Real.exp_add]
  exact inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr a)

@[internal] def Aimed (t : ℝˢ) (z : Pole) (v : Glow) : Prop :=
  ∀ b, hvnorm (beam t z b - v) ≤ slack t

theorem aimed_snap (ht : |t| ≤ clockCap) (v : Glow) : Aimed t (snap t v) v := by
  intro b; trop [snap_error t v b,slack_range ht,clock_bound ht]

theorem Aimed.tracks {z : Pole} {v : Glow} (h : Aimed t z v) (ht : |t| ≤ clockCap)
    (m : gS.Mod (hvnorm v)) : Tracks t z v :=
  .all m (fun b => by trop [h b,slack_range ht])

theorem tracks_snap (ht : |t| ≤ clockCap) {v : Glow} (m : gS.Mod (hvnorm v)) :
    Tracks t (snap t v) v := (aimed_snap ht _).tracks ht m

theorem accurate_follow {a : HGL Marker ℝ} (det : |hdet (hm a)| = 1)
    (m : Mild gS a) {b : Tile} (hb : b ∈ frameGood a) :
    HardNear (Scale.of S) (physical (follow a) b) (wide a) := by
  have x : HardNear (Scale.of S) (a * frame b) (frame (framePerm a b) * hzg (frameU a b)) := by
    trop [(frameClose det hb).1.1]
  have f : Mild (Scale.of S) (frame b) := by trop [frame_mild b]
  have ma : Mild (Scale.of S) a := by trop
  have y := x.symm.mul (HardNear.refl _) f.inv (ma.mul f)
  rw [mul_inv_cancel_right] at y
  rw [physical_follow]
  exact blockGL_near (by trop) y (by rw [sub_self]; trop) (HardNear.refl _)

open Classical in
@[internal] def retreat (u : ℝˢ) (z : Pole) (v : Glow) (a : HGL Marker ℝ) : Pole :=
  ★[g := frameGood a, p := pullPole (follow a) z, w := snap u v](
    fun b => if g b then p b else w b)

theorem retreat_good (u : ℝˢ) (z : Pole) (v : Glow) (a : HGL Marker ℝ)
    (b : Tile) (hb : b ∈ frameGood a) :
    retreat u z v a b = pullPole (follow a) z b := by standardize with hb; exact ite_eq_left hb

theorem Aimed.retreater {z : Pole} {v : Glow} {a : HGL Marker ℝ} (h : Aimed t z v)
    (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (gap : u + 1 ≤ t)
    (mv : gS.Mod (hvnorm v)) (det : |hdet (hm a)| = 1) (m : Mild gS a)
    (aim : hexp ((u-t)/2) • swing (wide a) v = v) :
    Aimed u (retreat u z v a) v := by
  intro b
  by_cases hb : b ∈ frameGood a
  · have e : beam u (retreat u z v a) b = beam u (pullPole (follow a) z) b := by
      unfold beam shine; rw [retreat_good _ _ _ _ _ hb]
    have p : 0 < hexp ((u-t)/2) ∧ hexp ((u-t)/2) ≤ 1 := by
      standardize with gap; exact ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩
    rw [e,beam_shift u t,beam_pull, ← swing]
    conv_lhs => arg 1; rhs; rw [← aim]
    have mulSub (s : ℝˢ) (x y : Glow) : s • x - s • y = s • (x-y) := by
      standardize; rw [smul_sub]
    rw [mulSub,swing_sub]
    unfold swing
    trop [h (moveTile (follow a) b),slack_range ht,slack_range hu,slack_retreat gap,
      accurate_follow det m hb,(realizes_follow det m).tiles b]
  · have e : retreat u z v a b = snap u v b := by standardize with hb; exact ite_eq_right hb
    have r : beam u (retreat u z v a) b = beam u (snap u v) b := by
      unfold beam shine; rw [e]
    rw [r]; exact aimed_snap hu _ b
end

variable (E : Env)

abbrev Gamma := Pixel E ⟶ᵢ Pole

@[internal] def beacon (i : Pixel E) : Glow :=
  hsingle (markCol (active E i)) 1

theorem beacon_norm (i : Pixel E) : hvnorm (beacon E i) = 1 := by
  rw [beacon,hvnorm_hsingle,abs_one]

@[internal] def Ready (t : ℝˢ) (Γ : Gamma E) : Prop :=
  ∀ i, Aimed t (Γ i) (beacon E i)

theorem exists_ready (t : ℝˢ) (ht : |t| ≤ clockCap) : ∃ Γ, Ready E t Γ := by
  have p : ∀ i, ∃ z, Aimed t z (beacon E i) := fun i => ⟨_,aimed_snap ht _⟩
  standardize with p
  exact Classical.skolem.mp p

variable {E} {t u : ℝˢ} {Γ : Gamma E}

theorem Ready.tracks (h : Ready E t Γ) (ht : |t| ≤ clockCap) (i : Pixel E) :
    Tracks t (Γ i) (beacon E i) :=
  (h i).tracks ht (by rw [beacon_norm]; trop)

theorem Ready.retreat_exists (h : Ready E t Γ)
    (ht : |t| ≤ clockCap) (hu : |u| ≤ clockCap) (gap : u + 1 ≤ t)
    {a : HGL Marker ℝ} (det : |hdet (hm a)| = 1) (m : Mild gS a)
    (aim : ∀ i, hexp ((u-t)/2) • swing (wide a) (beacon E i) = beacon E i) :
    ∃ Γ', Ready E u Γ' ∧ MostTiles (fun b =>
      ∀ i, Γ' i b = pullPole (follow a) (Γ i) b) := by
  obtain ⟨Γ',e⟩ : ∃ Γ' : Gamma E, ∀ i, Γ' i = retreat u (Γ i) (beacon E i) a := by
    have v : ∀ (A B : Type) (f : A → B), ∃ g : A → B, ∀ i, g i = f i :=
      fun _ _ f => ⟨f, fun _ => rfl⟩
    standardize; apply v
  refine ⟨Γ',fun i => ?_,(mostTiles_frameGood det).mono (fun b hb i => ?_)⟩
  · rw [e]
    exact (h i).retreater ht hu gap (by rw [beacon_norm]; trop) det m (aim i)
  · rw [e]; exact retreat_good _ _ _ _ _ hb

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
