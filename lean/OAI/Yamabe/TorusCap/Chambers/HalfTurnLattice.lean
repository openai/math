module

public import OAI.Yamabe.TorusCap.Chambers.Labels
import Mathlib.Tactic.FieldSimp

/-!
Expressing angles in units of half a turn divided by the meridian multiplicity converts
character constraints into parity conditions.
-/

namespace OAI

@[expose] public section

namespace Yamabe.TorusCap.Chambers.HalfTurnLattice
open Yamabe.Monopole

@[ext]
structure Point where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def Parity (x : Point) : Prop :=
  (x.a + x.b + x.c) % 2 = 1 ∧ (x.a + x.d) % 2 = 1

noncomputable def angle (p : ℕ) (x : Point) : TorusAngles :=
  ![x.a / (2 * p), x.b / (2 * p), x.c / (2 * p), x.d / (2 * p)]

def CharacterConstraint (p : ℕ) (t : TorusAngles) : Prop :=
  ∀ w : Weight, ∃ n : ℤ, p * w.eval t = n + (1 / 2 : ℝ)

variable {p : ℕ}

theorem lattice (hp : 0 < p) {t : TorusAngles} (h : CharacterConstraint p t) :
    ∃ x : Point, Parity x ∧ angle p x = t := by
  obtain ⟨m, hm⟩ := h (.inl (0, 0, 0))
  obtain ⟨n, hn⟩ := h (.inl (1, 0, 0))
  obtain ⟨r, hr⟩ := h (.inl (0, 1, 0))
  obtain ⟨s, hs⟩ := h (.inr (0, 1, 0))
  refine ⟨⟨m - n, m - r, n + r + 1, 2 * s + 1 - (m - n)⟩, ?_, ?_⟩
  · dsimp [Parity]
    omega
  · simp [eval_expand, Weight.coeff] at hm hn hr hs
    funext i
    fin_cases i <;> dsimp [angle] <;> rw [div_eq_iff (by positivity)] <;>
      push_cast <;> linarith only [hm, hn, hr, hs]

private theorem odd_numerator {x : Point} (h : Parity x) (w : Weight) :
    (w.coeff 0 * x.a + w.coeff 1 * x.b + w.coeff 2 * x.c + w.coeff 3 * x.d) % 2 = 1 := by
  unfold Parity at h
  rcases w with (⟨i, j, k⟩ | ⟨i, j, k⟩) <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [Weight.coeff] <;> omega

theorem characterConstraint_angle (hp : 0 < p) {x : Point} (h : Parity x) :
    CharacterConstraint p (angle p x) := by
  intro w
  obtain ⟨n, hn⟩ := Int.odd_iff.mpr (odd_numerator h w)
  use n
  rw [eval_expand]
  dsimp [angle]
  field_simp
  exact_mod_cast hn

theorem angle_injective (hp : 0 < p) : Function.Injective (angle p) := by
  intro x y h
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  have h₃ := congrFun h 3
  dsimp [angle] at h₀ h₁ h₂ h₃
  field_simp at h₀ h₁ h₂ h₃
  norm_cast at h₀ h₁ h₂ h₃
  exact Point.ext h₀ h₁ h₂ h₃

/-! ## Small-box labels -/

def Box (p : ℕ) (x : Point) : Prop :=
  (0 ≤ x.a ∧ x.a ≤ p) ∧ (0 ≤ x.b ∧ x.b ≤ p) ∧
  (0 ≤ x.c ∧ 2 * x.c ≤ p) ∧ 2 * |x.d| ≤ p

def Label (p : ℕ) (x : Point) : Prop := Parity x ∧ Box p x

private theorem angle_smallBox_iff (hp : 0 < p) (x : Point) :
    angle p x ∈ smallBox ↔ Box p x := by
  rw [smallBox_iff]
  simp only [Set.mem_Icc]
  dsimp [angle]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * p by positivity)]
  field_simp
  norm_cast
  simp only [zero_mul, Box]
  omega

theorem p_ge_three (k : ℕ) : 3 ≤ (Slope.new k).multiplicity := by
  change 3 ≤ 8 * k + 3
  omega

theorem p_pos (k : ℕ) : 0 < (Slope.new k).multiplicity :=
  lt_of_lt_of_le (by decide) (p_ge_three k)

theorem p_odd (k : ℕ) : (Slope.new k).multiplicity % 2 = 1 := by
  change (8 * k + 3) % 2 = 1
  omega

theorem labelsNew_image (k : ℕ) :
    labelsNew k =
      angle (Slope.new k).multiplicity '' {x | Label (Slope.new k).multiplicity x} := by
  ext t
  have hp := p_pos k
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := lattice hp h.2
    exact ⟨x, ⟨hx, (angle_smallBox_iff hp x).mp h.1⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(angle_smallBox_iff hp x).mpr hx.2, characterConstraint_angle hp hx.1⟩

theorem strict {k : ℕ} {t : TorusAngles} (ht : t ∈ labelsNew k) :
    t 2 < 1 / 4 ∧ |t 3| < 1 / 4 := by
  have hp := p_pos k
  have ho := p_odd k
  rw [labelsNew_image] at ht
  obtain ⟨x, ⟨_, _, _, hc, hd⟩, rfl⟩ := ht
  dsimp [angle]
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * (Slope.new k).multiplicity by positivity)]
  field_simp
  norm_cast
  omega

theorem finite_label (p : ℕ) : {x | Label p x}.Finite := by
  have inj : Function.Injective (fun x : Point => (x.a, x.b, x.c, x.d)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    exact Point.ext h.1 h.2.1 h.2.2.1 h.2.2.2
  have f := Set.finite_Icc (0 : ℤ) (p : ℤ)
  have g := Set.finite_Icc (-(p : ℤ)) (p : ℤ)
  apply ((f.prod (f.prod (f.prod g))).preimage inj.injOn).subset
  rintro x ⟨_, ha, hb, hc, hd⟩
  exact ⟨ha, hb, ⟨hc.1, by dsimp; omega⟩, abs_le.mp (show |x.d| ≤ p by omega)⟩

theorem characterConstraint_active (hp : 0 < p) :
    CharacterConstraint p ![1 / (2 * p), 1 / (2 * p), 1 / (2 * p), 0] := by
  simpa [angle] using characterConstraint_angle hp (x := ⟨1, 1, 1, 0⟩) ⟨rfl, rfl⟩

end Yamabe.TorusCap.Chambers.HalfTurnLattice

end

end OAI
