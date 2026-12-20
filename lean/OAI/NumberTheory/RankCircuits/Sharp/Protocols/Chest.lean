module

public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Batches
public import OAI.NumberTheory.RankCircuits.Sharp.Protocols.Mixing
public import OAI.NumberTheory.RankCircuits.Analytic.Box
public import OAI.NumberTheory.RankCircuits.Sharp.Encoder

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open DeskTheory
open scoped NumberField

variable {F : Type} [Field F] [NumberField F] {S : Scene} {P : Setup F S}

open Real Module
open Flow (Test)

namespace Sharp.Protocols

variable {α β γ A B : Type}

theorem alphabet_cap [Finite A] [Finite α] [Nonempty α] (f : α → A) :
    Config.rangeLog f ≤ log (Nat.card A) :=
  log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ (Subtype.val_injective (p := Set.range f)))

theorem H_cap [Laws P] [Finite A] (x : Desk P α) (f : α → A) :
    x.H f ≤ log (Nat.card A) :=
  have := x.finite
  have := x.nonempty
  x.H_le f |>.trans (alphabet_cap _)

variable {N : Type}

theorem H_support [Laws P] [Fintype N] (x : Desk P α) (f : α → N → A) (s : Finset A)
    (h : ∀ a i, f a i ∈ s) :
    x.H f ≤ Fintype.card N * log s.card := by
  classical
  let g (a : α) (i) : ↥s := ⟨f a i, h a i⟩
  have cut : x.H f ≤ x.H g :=
    x.ctx.ent_comp_le (fun (v : N → ↥s) i => (v i).val) g
  apply (cut.trans (H_cap _ _)).trans_eq
  simp [Nat.card_eq_fintype_card, log_pow]

variable {K : Type} [Field K] [NumberField K]

/-- Vector signal in a Hartley cube. -/
def Cubic (v : ℝ) (X : α → N → 𝓞 K) := ∀ a i, Encoder.Cube v (X a i)


theorem deg_one (K : Type) [Field K] [NumberField K] : (1:ℝ) ≤ finrank ℚ K :=
  by exact_mod_cast (Module.finrank_pos (R := ℚ) (M := K))

attribute [scoped cash_rule rhs] deg_one rdLog_nonneg HR.one_le_rad Batch.N_pos


@[scoped cash_rule rhs] theorem lane_pos (N : Type) [Fintype N] [Nonempty N] :
    (0 : ℝ) < Fintype.card N := by positivity

scoped notation:max "dimℚ " K:arg => ((finrank ℚ K : ℕ) : ℝ)
scoped notation:max "lanes " N:arg => (Fintype.card N : ℝ)

def chest (K : Type) [Field K] [NumberField K] (w : ℝ) :=
  HR.ball (K := K) 0 (exp w)

variable {u v w : ℝ}

theorem mem_chest {a : 𝓞 K} : a ∈ chest K w ↔ Encoder.Cube w a := by
  simp [chest,HR.mem_ball,Encoder.Cube]

theorem chest_exp (h : 4 * HR.rad K ≤ exp w) :
    (chest K w).Nonempty ∧
    |log (chest K w).card - dimℚ K * (w - rdLog K / 2)| ≤
      dimℚ K * (4 * HR.rad K / exp w) :=
  HR.ball_exp 0 w h

namespace Cubic
variable {X : α → N → 𝓞 K} {Y : β → N → 𝓞 K}

section
omit [NumberField K]

theorem comp (h : Cubic w X) (f : β → α) : Cubic w (X ∘ f) :=
  fun _ => h _

theorem mono (h : Cubic u X) (le : u ≤ v) : Cubic v X := by
  intro a i σ
  lcash only [le,h a i σ]


theorem neg (h : Cubic w X) : Cubic w (-X) := by
  intro a i σ
  simpa using h a i σ

theorem add {Y : α → N → 𝓞 K} (x : Cubic u X) (y : Cubic v Y)
    (h : exp u + exp v ≤ exp w) : Cubic w (X + Y) := by
  intro a i σ
  rw [Pi.add_apply,Pi.add_apply,map_add]
  cash only [x a i σ,y a i σ,h]

theorem joined (x : Cubic u X) (y : Cubic v Y)
    (h : exp u + exp v ≤ exp w) : Cubic w (join X Y) :=
  (x.comp Prod.fst).add (y.comp Prod.snd) h

end

theorem cap [Fintype N] [Laws P] (x : Cubic w X) (d : Desk P α)
    (h : 4 * HR.rad K ≤ exp w) :
    d.H X ≤ lanes N * (dimℚ K * (w - rdLog K / 2 + 4 * HR.rad K / exp w)) := by
  refine (H_support d X (chest K w) (fun a i => mem_chest.mpr (x a i))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  cash only [(chest_exp h).2]

end Cubic


variable (P) (N) [Fintype N] [Laws P]

omit [NumberField K] in
theorem full (s : Finset (𝓞 K)) (ne : s.Nonempty) :
    ∃ x : Batch.On P K N, (∀ a i, x.signal a i ∈ s) ∧
      x.desk.e = lanes N * log s.card ∧ x.desk.ht = 0 := by
  classical
  have : Nonempty ↥s := ne.to_subtype
  obtain ⟨x,e,h⟩ := Grading.fresh (P := P) (N → ↥s)
  refine ⟨⟨_,x,fun f i => (f i).val,
    fun _ _ eq => funext (fun i => Subtype.ext (congrFun eq i))⟩,fun f i => (f i).property,?_,h⟩
  change x.e = _
  simp [e,Nat.card_eq_fintype_card,log_pow]

theorem full_cube (h : 4 * HR.rad K ≤ exp w) :
    ∃ x : Batch.On P K N, Cubic w x.signal ∧
      x.desk.e = lanes N * log (chest K w).card ∧ x.desk.ht = 0 := by
  obtain ⟨x,c,e⟩ := full P N _ (chest_exp h).1
  exact ⟨x,fun a i => mem_chest.mp (c a i),e⟩

end Sharp.Protocols
end OAI.NumberTheory.RankCircuits
