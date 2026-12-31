module

public import OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

/-!
# Vanishing along the horizontal directions

Purely algebraic rule for extracting a trace from the epicenter mass.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StencilForm

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
  (F : StencilForm n (V × ℝ))

/-- Inputs are panel widths and a scalar fee. R is the lost mass, i.e. `vol`. -/
def R (x : V) (y : ℝ) := F.vol (x,y)

/-- `m` ordinary insertions already leave a pure power of the fee variable. -/
def Tips (m : ℕ) : Prop :=
  ∀ (ls : List V), m < ls.length → ∀ ks,
    F.table (ls.map (fun x => (x,0)) ++ ks) = 0

variable (m : ℕ) (ls : List V)

/-- `m` horizontal entries and `m` fee-axis entries. -/
def lead := F.table (ls.map (fun x => (x,0)) ++ List.replicate m (0,1))

lemma table_tangential (h : F.Tips m) (hl : ls.length = m) (x : V) (y : ℝ) :
    F.table (ls.map (fun x => (x,0)) ++ List.replicate m (x,y)) = y ^ m * F.lead m ls := by
  unfold lead
  rw [F.perm List.perm_append_comm,F.perm (ls' := List.replicate m (0,1) ++ _)
      List.perm_append_comm, ← F.replicate_smul]
  have he : (y • ((0,1) : V × ℝ)) = (0,y) := by ext <;> simp
  rw [he]
  cases m with
  | zero => rfl
  | succ m =>
    rw [← sub_eq_zero,F.replicate_sub]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (x,y)-(0,y) = (x,0) by simp]
    rw [F.perm (List.Perm.cons _ List.perm_append_comm)]
    exact h (x::ls) (by simp [hl]) _


lemma R_vanish (h : F.Tips m) (hm : m < n) (x : V) :
    F.R x 0 = 0 := by
  unfold R vol
  have : F.table (List.replicate n (x,0)) = 0 := by
    simpa using h (List.replicate n x) (by rw [List.length_replicate]; omega) []
  rw [this,zero_div]

variable {m : ℕ} (G : StencilForm (2*m) (V × ℝ))

abbrev Tangential := G.Tips m

lemma R_zero (h : G.Tangential) (hm : 0 < m) (x : V) :
    G.R x 0 = 0 := G.R_vanish m h (by omega) x

end OAI.NumberTheory.Langlands.LatticeModifications.StencilForm
