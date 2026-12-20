module
public import OAI.NumberTheory.RankCircuits.Flags.Tariff
public import OAI.NumberTheory.RankCircuits.Tally.NSA
public import OAI.NumberTheory.RankCircuits.XTrop.Tactic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Dynamo
set_option synthInstance.maxSize 4096

namespace Weights

variable {g : Scale} (w : Weights)

theorem attains (f : Pin → g.R) : ∃ i, w.E f ≤ f i := by
  by_contra! h
  have : w.E f < w.E (fun _ => w.E f) := by focus_sum; exact h
  simp [E_const] at this

instance : Display (w.E (g:=g)) 1 := ⟨rfl⟩

instance : Attains (w.E (g:=g)) false (fun p => ∀ i, p i) where
  sure h := h
  bound {p f} h _ := by
    obtain ⟨i,e⟩ := w.attains f
    right
    exact ⟨zero_lt_one,i,h i,e.trans (one_mul _).ge⟩

end Weights

variable {g : Scale} {A : Arena g} {V : A.Obj}

/-- Positive means violating the prox gap inequality:
with inputs X, output Y at cost a; testing Z at cost b. -/
def deficit (w : Weights) (X : Pin → V.Pt) (Y Z : V.Pt) (a b : g.R) :=
  a + fid w X Y + Y.d Z ^ 2 / 2 - (b + fid w X Z)

@[legal] theorem legal_deficit : Legal (@deficit g A) := by unfold deficit; legal


theorem deficit_step (w : Weights) (X X' : Pin → V.Pt) (Y Z : V.Pt) (a b : g.R) :
    Y.d Z ^ 2 ≤ w.E (fun i => (X i).d (X' i) ^ 2) +
      2 * (deficit w X Y Z a b + deficit w X' Z Y b a) := by
  unfold deficit fid
  rw [Z.d_comm Y]
  focus_sum; intro i
  cash [Y.d_quad Z (X i) (X' i), sq_nonneg (Y.d Z - (X i).d (X' i))]

/-- Changing evaluation by a tiny distance. -/
theorem fid_close {Y Z : V.Pt} (w : Weights) (X : Pin → V.Pt) {s}
    (e : Y.d Z ≺ₐ[s] 1) (b : ∀ i, Y.d (X i) ≼ₐ[s] 1) :
    fid w X Y =ₐ[s] fid w X Z := by
  unfold fid
  focus_sum; intro i
  xtrop [b i, Y.d_triangle Z (X i), Z.d_triangle Y (X i), Y.d_comm Z]

theorem deficit_close {Y Z : V.Pt} (w : Weights) (X : Pin → V.Pt) {s}
    (e : Y.d Z ≺ₐ[s] 1) (b : ∀ i, Y.d (X i) ≼ₐ[s] 1) (c d) :
    deficit w X Y Z c d =ₐ[s] c - d := by
  unfold deficit; trop [fid_close w X e b]

end OAI.NumberTheory.RankCircuits.Dynamo
