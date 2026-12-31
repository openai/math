module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.Paste
import OAI.NumberTheory.Langlands.GaloisReciprocity.Split.SplitOps

/-!
# Mosaic operations

Through a splitting we can mix alternatives and also apply
pane-dependent ports. To always have such operations (even if junk),
let the splitting carry its own index type with map to the requested
index type.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel


structure Mosaic {S : Static} (X : Screen S) (ι : Type) where
  cells : Type
  [fin : Fintype cells]
  ix : cells → ι
  Y : cells → Screen S
  p : ∀ i, Beam X (Y i)
  wt : cells → ℝ
  split : Split X Y p wt

namespace Mosaic

open Analysis.Langlands

attribute [instance] fin

section
variable {S : Static} {X : Screen S} {ι : Type} {A B : Alphabet}

/-- Fallback. -/
def fallback (i : ι) : Mosaic X ι where
  cells := Unit
  ix _ := i
  Y _ := X
  p _ := Beam.id _
  wt _ := 1
  split := {
    nonneg := fun _ => zero_le_one
    pos := fun _ _ => zero_lt_one
    rk_eq := by intros; simp
    exact := fun _ _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    onto := fun x => ⟨x (), fun | () => rfl⟩
  }

/-- Standard mosaic from a splitting. -/
def ofSplit [Fintype ι] {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {wt : ι → ℝ}
    (s : Split X Y p wt) : Mosaic X ι :=
  { cells := ι, ix := id, Y := Y, p := p, wt := wt, split := s }

variable (m : Mosaic X ι)

/-- Paste by cells, choosing a different flag on each. -/
def pick (x : ι → X.Flag A) : X.Flag A :=
  m.split.paste (fun i => (m.p i).flag (x (m.ix i)))

lemma flag_pick (x : ι → X.Flag A) (i : m.cells) :
    (m.p i).flag (m.pick x) = (m.p i).flag (x (m.ix i)) :=
  m.split.flag_paste _ i

lemma flag_pick_ofSplit [Fintype ι]
    {Y : ι → Screen S} {p : ∀ i, Beam X (Y i)} {wt : ι → ℝ}
    (s : Split X Y p wt) (x : ι → X.Flag A) (i : ι) :
    (p i).flag ((ofSplit s).pick x) = (p i).flag (x i) :=
  s.flag_paste _ i

lemma pick_const (x : X.Flag A) : m.pick (fun _ => x) = x :=
  m.split.paste_flag x

lemma pick_pick (x : ι → ι → X.Flag A) :
    m.pick (fun i => m.pick (x i)) = m.pick (fun i => x i i) := by
  apply m.split.flag_inj; intro i; rw [flag_pick, flag_pick, flag_pick]

lemma pick_run (q : Port A B) (x : ι → X.Flag A) :
    m.pick (fun i => X.run q (x i)) = X.run q (m.pick x) := by
  apply m.split.flag_inj; intro i; rw [flag_pick, Beam.flag_run, Beam.flag_run, flag_pick]

lemma pick_add (x y : ι → X.Flag A) :
    m.pick (fun i => x i + y i) = m.pick x + m.pick y := by
  apply m.split.flag_inj; intro i
  simp only [flag_pick, (m.split.exact i).flag_add]

lemma pick_scale (x : ι → X.Flag A) (t : ℝ) :
    m.pick (fun i => (x i).scale t) = (m.pick x).scale t := by
  apply m.split.flag_inj; intro i
  simp only [flag_pick, Beam.flag_scale]

/-- Mix two alternatives. -/
def mix (c : ι → Bool) (x : Bool → X.Flag A) : X.Flag A :=
  m.pick (fun i => x (c i))

lemma mix_const (c : ι → Bool) (x : X.Flag A) : m.mix c (fun _ => x) = x :=
  m.pick_const x

lemma mix_run (c : ι → Bool) (x : Bool → X.Flag A) (q : Port A B) :
    m.mix c (fun k => X.run q (x k)) = X.run q (m.mix c x) :=
  m.pick_run _ _

lemma mix_add (c : ι → Bool) (x y : Bool → X.Flag A) :
    m.mix c (fun k => x k + y k) = m.mix c x + m.mix c y :=
  m.pick_add _ _

lemma mix_scale (c : ι → Bool) (x : Bool → X.Flag A) (t : ℝ) :
    m.mix c (fun k => (x k).scale t) = (m.mix c x).scale t :=
  m.pick_scale _ _

lemma mix_dist (c : ι → Bool) (x y : Bool → X.Flag A) :
    dist (m.mix c x) (m.mix c y) ≤ dist (x false) (y false) + dist (x true) (y true) := by
  have both (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) : a^2 + b^2 ≤ (a+b)^2 := by
    nlinarith
  apply le_of_sq_le_sq _ (add_nonneg dist_nonneg dist_nonneg)
  apply le_trans _ (both _ _ dist_nonneg dist_nonneg)
  rw [m.split.dist_sq_eq, m.split.dist_sq_eq (x _), m.split.dist_sq_eq (x true),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro i _
  rw [mix, mix, flag_pick, flag_pick, ← mul_add]
  apply mul_le_mul_of_nonneg_left _ (m.split.nonneg _)
  cases c (m.ix i)
  · exact le_add_of_nonneg_right (sq_nonneg _)
  · exact le_add_of_nonneg_left (sq_nonneg _)

/-- Pane-dependent ports. -/
def channels (q : ι → Port A B) (x : X.Flag A) : X.Flag B :=
  m.pick (fun i => X.run (q i) x)

variable (q : ι → Port A B)

lemma channels_const (p : Port A B) (x : X.Flag A) :
    m.channels (fun _ => p) x = X.run p x :=
  m.pick_const _

lemma channels_run {C} (p : Port C A) (x : X.Flag C) :
    m.channels q (X.run p x) = m.channels (fun i => p.trans (q i)) x := by
  simp only [channels, Rack.run_trans]

lemma channels_add (x y : X.Flag A) :
    m.channels q (x+y) = m.channels q x + m.channels q y := by
  simp only [channels, Rack.run_add, pick_add]

lemma channels_scale (x : X.Flag A) (t : ℝ) :
    m.channels q (x.scale t) = (m.channels q x).scale t := by
  simp only [channels, Rack.run_scale, pick_scale]

lemma channels_zero : m.channels q 0 = 0 := by
  simp only [channels, Rack.run_zero, pick_const]

lemma channels_dist (x y : X.Flag A) :
    dist (m.channels q x) (m.channels q y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [m.split.dist_sq_eq, m.split.dist_sq_eq x y]
  simp only [channels, flag_pick, Beam.flag_run, Rack.dist_run]

lemma channels_pairing (x y : X.Flag A) :
    pairing (m.channels q x) (m.channels q y) = pairing x y := by
  unfold pairing; rw [← m.channels_zero q, channels_dist, channels_dist, channels_dist]

end

open Logic.Langlands.Pulse

variable [Scope] [Clock]
  {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}
  {ι : ∀ [Tick], Type} {A B : ∀ [Tick], Alphabet}
  (m : ∀ [Tick], Mosaic X ι)
  (c : ∀ [Tick], ι → Bool) (q : ∀ [Tick], ι → Port A B)

lemma channels_gap (x y : ∀ [Tick], X.Flag A) :
    gap (m.channels q x) (m.channels q y) = gap x y := by simp_rw [gap, channels_dist]

lemma channels_dot (x y : ∀ [Tick], X.Flag A) :
    dot (m.channels q x) (m.channels q y) = dot x y := by simp_rw [dot, channels_pairing]

lemma channels_hazy {x y : ∀ [Tick], X.Flag A} (h : Hazy x y) :
    Hazy (m.channels q x) (m.channels q y) :=
  (channels_gap ..).trans h

lemma channels_tame {x : ∀ [Tick], X.Flag A} (h : Tame x) :
    Tame (m.channels q x) := by
  unfold Tame; simpa only [channels_zero] using
    show Moderate base (gap (m.channels q x) (m.channels q 0)) from by
      rw [channels_gap]; exact h

lemma mix_gap (x y : ∀ [Tick], Bool → X.Flag A) :
    gap (m.mix c x) (m.mix c y) ≤ gap (x false) (y false) + gap (x true) (y true) := by
  rw [gap, gap, gap, ← ink_add]
  apply ink_le; pulse; exact m.mix_dist _ _ _

lemma mix_hazy {x y : ∀ [Tick], Bool → X.Flag A}
    (h : ∀ k, Hazy (x k) (y k)) :
    Hazy (m.mix c x) (m.mix c y) := by
  unfold Hazy at h
  refine le_antisymm ((mix_gap ..).trans_eq ?_) (gap_nonneg _ _)
  rw [h, h, add_zero]

lemma mix_tame {x : ∀ [Tick], Bool → X.Flag A} (h : ∀ k, Tame (x k)) :
    Tame (m.mix c x) := by
  have d := mix_gap m c x (fun _ => 0)
  simp only [mix_const] at d
  exact ((h false).self.add (h true).self).of_le (gap_nonneg _ _) d

end Mosaic

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
