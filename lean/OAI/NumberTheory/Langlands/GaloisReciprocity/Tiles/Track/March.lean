module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Trail
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track.Road

/-!
# Tracks of length one or many

Short range at scale Δ; the motion from −z to 0.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track

open Analysis.Langlands
open Logic.Langlands.Pulse

private def place (z Δ : ℝ) (i : ℕ) : ℝ := min 0 (i * Δ - z)

private lemma bounds {z Δ : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ Δ) (i : ℕ) :
    -z ≤ place z Δ i ∧ place z Δ i ≤ 0 :=
  ⟨le_min (by linarith) (by linarith [show (0:ℝ) ≤ i*Δ by positivity]),min_le_left ..⟩

private lemma step {z Δ : ℝ} (hd : 0 ≤ Δ) {i j : ℕ} (h : i ≤ j ∧ j ≤ i+1) :
    place z Δ i ≤ place z Δ j ∧ place z Δ j ≤ place z Δ i + Δ := by
  unfold place
  constructor
  · gcongr; exact h.1
  · rw [← min_add_add_right]
    have a : (j:ℝ) ≤ i+1 := by exact_mod_cast h.2
    exact min_le_min (by linarith) (by linarith [mul_le_mul_of_nonneg_right a hd])

private lemma start {z Δ : ℝ} (hz : 0 ≤ z) : place z Δ 0 = -z := by simp [place,hz]

private lemma last {z Δ : ℝ} {n : ℕ} (h : z ≤ n * Δ) : place z Δ n = 0 :=
  min_eq_left (sub_nonneg.mpr h)

private def trail (o : Arena) (Δ : ℝ) (n : ℕ) : Trail where
  n := n
  b i := o.low (place o.z Δ i - Δ)
  c i := o.high (place o.z Δ i + Δ)

variable [Scope] [Clock]

variable {o : ∀ [Tick], Arena} {L : ∀ [Tick], Mill}
  {C : ∀ [Tick], Climate L.S} {A : ∀ [Tick], Alphabet}
  {D : ∀ [Tick], Drum A} {J : Type} [Fintype J] [Nonempty J]
  {Q : ∀ [Tick], Kit o L D J}

/-- Nearby primes usable. -/
def Short (P : ∀ [Tick], Nat.Primes → Prop) (Δ : ∀ [Tick], ℝ) : Prop :=
  Often (∀ g, Δ ≤ g → g ≤ 3*Δ → ∀ p, zone g p → P p)

structure March (o : ∀ [Tick], Arena) (L : ∀ [Tick], Mill)
    (Δ : ∀ [Tick], ℝ) : Prop where
  clear : Clear o L Δ
  short : Short o.near Δ
  range : Often (1 ≤ Δ ∧ Δ ≤ o.span)

variable {Δ : ∀ [Tick], ℝ} {d : ∀ [Tick], Shot}
  (m : March o L Δ) {κ ε : HR}
include m

private lemma go {g : ∀ [Tick], ℝ} {P : ∀ [Tick], Nat.Primes → Prop}
    (s : Short P Δ) (hg : Often (Δ ≤ g ∧ g ≤ 3*Δ)) :
    Road o L P g := by
  apply m.clear.safe (by pulse [hg] with h; exact h.1)
  unfold Short at s
  pulse [s,hg] with s h
  exact s g h.1 h.2

private lemma pier (loaded : Stops.Loaded o.toStops) {a b : ∀ [Tick], ℝ}
    (x : Often (a = -Δ)) (y : Often (|b| ≤ o.span))
    (endgame : Road o L o.small (b - -o.z)) :
    Pier o L (o.low a) (o.high b) := by
  refine Road.pier o loaded ?_ y (go m m.short ?_) (go m m.short ?_) endgame
  · pulse [x,m.range] with x r; exact abs_le.mpr (by constructor <;> linarith)
  all_goals pulse [x,m.range] with x r; constructor <;> linarith

/-- Single step; needs small test on a narrow interval around z. -/
theorem corner [CornerAPI] (a : Aim o L d) (h : Stock C Q ε) (f : Fine D κ ε)
    (endgame : Road o L o.small (0 - -o.z)) :
    Passes C Q d κ := by
  have y : Often (|(0:ℝ)| ≤ o.span) := by pulse [m.range] with r; rw [abs_zero]; linarith
  exact h.direct f a (pier m a.loaded (a:= -Δ) (by pulse; rfl) y endgame)
    (Road.jump o a.loaded
      (by pulse [m.range] with r; exact abs_le.mpr (by constructor <;> linarith)) y
      (go m m.short (by pulse [m.range] with r; constructor <;> linarith)))

/-- Many steps; only short-scale tests. -/
theorem many [CornerAPI] [FrameAPI] [∀ [Tick], AddCommGroup A]
    (a : Aim o L d) (h : Stock C Q ε) (f : Fine D κ ε) (tilt : Tilt C Q ε)
    (s : Short o.small Δ) (range : Often (o.z + Δ ≤ o.span))
    (n : ∀ [Tick], ℕ) (len : Often (o.z ≤ n * Δ))
    (size : Moderate base (glim ((n:ℝ)+1)))
    (fee : Negligible κ (ink ((n:ℝ)+1) * ε)) :
    Passes C Q d κ := by
  have hz := a.gap
  have hd : Often (0 ≤ Δ) := by pulse [m.range] with r; linarith
  have v (i : ∀ [Tick], ℕ) : Often (|place o.z Δ i + Δ| ≤ o.span) := by
    pulse [hz,hd,range] with hz hd r
    exact abs_le.mpr (by constructor <;> linarith [bounds hz hd i])
  apply h.chain (t := trail o Δ n) f a tilt _ fee
  refine ⟨size, ?_, pier m a.loaded ?_ (v 0) (go m s ?_)⟩
  · intro i j next
    simp only [trail]
    refine Road.jump o a.loaded ?_ (v _) (go m m.short ?_)
    · pulse [hz,hd,range] with hz hd r
      exact abs_le.mpr (by constructor <;> linarith [bounds hz hd i])
    · pulse [hd,next] with hd next
      constructor <;> linarith [step (z:=o.z) hd next]
  · pulse [len] with len
    simp [trail,last len]
  · pulse [hz,hd] with hz hd
    simp only [Fin.val_zero,start hz]
    constructor <;> linarith

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Track
