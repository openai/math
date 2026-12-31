module

public import OAI.NumberTheory.Langlands.Param.Embedding
public import OAI.NumberTheory.Langlands.Tower.TiltFn

/-!
# Moving a parameter over a tower
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tower

variable {p : ℕ} [Fact p.Prime] {S : Set (Cp p)}

local notation "F" => Tilt p (Cp p)

def FixConstants (y : F →+* F) : Prop :=
  ∀ a : F, ∀ n : ℕ, 1 < n → a ^ n = a → y a = a

/-- Specialization of a parameter to any admissible analytic function on T. -/
def Moves (T : Tower (Cp p) S) : Prop :=
  ∀ {t : F}, 0 < ‖t‖ → ‖t‖ < 1 → Param.Generates t →
    ∀ {z : T.X → F}, T.TiltFn z → T.TiltFn z⁻¹ →
      ∀ {c : T.X → ℝ}, (∃ δ : ℝ, 0 < δ ∧ ∀ x, δ ≤ c x) → (∀ x, ‖z x‖ = ‖t‖ ^ c x) →
        ∃ y : T.X → F →+* F,
          (∀ a, T.TiltFn (fun x => y x a)) ∧
          (∀ x a, ‖y x a‖ = ‖a‖ ^ c x) ∧
          (∀ x, FixConstants (y x)) ∧
          ∀ x, y x t = z x

def Coord (T : Tower (Cp p) S) : Prop :=
  ∃ u : T.X → F, T.TiltFn u ∧ T.TiltFn u⁻¹ ∧ ∀ x, (u x).sharp = T.proj x

class MoveAPI : Prop where
  region {p : ℕ} [Fact p.Prime] {S : Set (Cp p)} :
    IsClosed S → ∀ {r R : ℝ}, 0 < r → (∀ x ∈ S, r ≤ ‖x‖ ∧ ‖x‖ ≤ R) →
      ∃ T : Tower (Cp p) S, T.Coord ∧ T.Moves

theorem MoveAPI.substitute [MoveAPI] {t : F} (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (h : Param.Generates t) {z : F} (hz : ‖z‖ = ‖t‖) :
    ∃ y : F →+* F, (∀ a, ‖y a‖ = ‖a‖) ∧ FixConstants y ∧ y t = z := by
  obtain ⟨T, _, hm⟩ := MoveAPI.region (S := {(1 : Cp p)}) isClosed_singleton
    zero_lt_one (R := 1) (by simp)
  obtain ⟨x, _⟩ := T.proj_range.ge (Set.mem_singleton _)
  obtain ⟨y, _, hy, hy', hy''⟩ := hm ht ht' h (z := fun _ => z)
    (fun _ => T.const_mem _) (fun _ => T.const_mem _) (c := fun _ => 1) ⟨1, zero_lt_one, fun _ => le_rfl⟩
    (fun _ => hz.trans (Real.rpow_one _).symm)
  exact ⟨y x, fun a => (hy x a).trans (Real.rpow_one _), hy' x, hy'' x⟩

end OAI.NumberTheory.Langlands.Tower
