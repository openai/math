module

public import OAI.NumberTheory.Langlands.Param.TimeBlockDefs
public import OAI.NumberTheory.Langlands.Param.TimeUnitary
public import OAI.NumberTheory.Langlands.Param.Labelling.Decode
import OAI.NumberTheory.Langlands.Param.FactorTwist

/-!
# Time block decomposition
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

variable {G : Type*} [Group G] [TopologicalSpace G] [HasTime G]
  (P Q : Param G)
  (σ : UDual G) (x : ℝ)

@[simp] theorem simple_timeBlock : (timeBlock σ x).Simple := by
  simp [timeBlock]

@[simp] theorem unitary_timeBlock : (timeBlock σ x).Unitary ↔ x = 0 := by
  rw [timeBlock, σ.unitary_toParam.twist_iff σ.simple_toParam.ne_zero, Complex.ofReal_re]

theorem timeLabelling :
    Labelling (fun b : UDual G × ℝ => timeBlock b.1 b.2) (fun _ => True) where
  simple := fun _ => simple_timeBlock ..
  inj := by
    rintro ⟨σ, x⟩ ⟨τ, y⟩ _ _ (e : σ.toParam.twist x = τ.toParam.twist y)
    have : x = y := σ.unitary_toParam.twist_re_inj σ.simple_toParam.ne_zero τ.unitary_toParam e
    subst y
    rw [twist_inj, UDual.toParam_inj] at e
    rw [e]
  surj := by
    intro A ha
    obtain ⟨B, y, hb, hu, rfl⟩ := ha.exists_unitary
    exact ⟨⟨B.irrep hu hb, y⟩, trivial, by simp [timeBlock]⟩

@[simp] theorem timeBlock_inj {σ τ : UDual G} {x y : ℝ} :
    timeBlock σ x = timeBlock τ y ↔ σ = τ ∧ x = y := by
  constructor
  · intro e
    exact Prod.mk.inj (timeLabelling.inj (i := (σ, x)) (j := (τ, y)) trivial trivial e)
  · rintro ⟨rfl, rfl⟩; rfl

@[simp] theorem timeBlocks_zero : (0 : Param G).timeBlocks = 0 := timeLabelling.decode_zero

@[simp] theorem timeBlocks_add : (P + Q).timeBlocks = P.timeBlocks + Q.timeBlocks :=
  timeLabelling.decode_add P Q

/-- The additive map for `timeBlocks`. -/
def timeBlocksHom : Param G →+ Multiset (UDual G × ℝ) where
  toFun x := x.timeBlocks
  map_zero' := timeBlocks_zero ..
  map_add' _ _ := timeBlocks_add ..

@[simp] theorem timeBlocksHom_apply (x : Param G) : timeBlocksHom x = x.timeBlocks := rfl

@[simp] theorem timeBlocks_sum {ι : Type*} (s : Finset ι) (p : ι → Param G) :
    (∑ i ∈ s, p i).timeBlocks = ∑ i ∈ s, (p i).timeBlocks :=
  map_sum timeBlocksHom p s

@[simp] theorem timeBlocks_multiset_sum (s : Multiset (Param G)) :
    s.sum.timeBlocks = (s.map (·.timeBlocks)).sum :=
  map_multiset_sum timeBlocksHom s

@[simp] theorem timeBlocks_nsmul (n : ℕ) (x : Param G) :
    (n • x).timeBlocks = n • x.timeBlocks :=
  map_nsmul timeBlocksHom n x

theorem timeBlocks_le_iff : P.timeBlocks ≤ Q.timeBlocks ↔ P ≤ Q :=
  timeLabelling.decode_le_iff P Q

theorem timeBlocks_injective : Function.Injective (fun P : Param G => P.timeBlocks) :=
  timeLabelling.decode_injective

theorem map_timeBlocks :
    P.timeBlocks.map (fun b => timeBlock b.1 b.2) = P.factors :=
  timeLabelling.map_decode P

@[simp] theorem sum_timeBlocks :
    (P.timeBlocks.map (fun b => timeBlock b.1 b.2)).sum = P :=
  timeLabelling.sum_decode P

theorem timeBlocks_eq {m : Multiset (UDual G × ℝ)}
    (h : (m.map (fun b => timeBlock b.1 b.2)).sum = P) : P.timeBlocks = m :=
  timeLabelling.decode_eq P (fun _ _ => trivial) h

theorem mem_timeBlocks {b : (UDual G × ℝ)} :
    b ∈ P.timeBlocks ↔ timeBlock b.1 b.2 ≤ P :=
  (timeLabelling.mem_decode P).trans (and_iff_right trivial)

theorem count_timeBlocks [DecidableEq (UDual G × ℝ)] (b : (UDual G × ℝ)) :
    P.timeBlocks.count b = (timeBlock b.1 b.2).mult P :=
  timeLabelling.count_decode P trivial

@[simp] theorem timeBlocks_timeBlock :
    (timeBlock σ x).timeBlocks = {(σ, x)} :=
  timeLabelling.decode_block (i := (σ, x)) trivial

@[simp] theorem timeBlocks_toParam : σ.toParam.timeBlocks = {(σ, 0)} := by
  simpa using timeBlocks_timeBlock σ 0

@[elab_as_elim]
theorem time_induction {motive : Param G → Prop} (P : Param G)
    (zero : motive 0) (block : ∀ σ x, motive (timeBlock σ x))
    (add : ∀ A B : Param G, motive A → motive B → motive (A + B)) : motive P :=
  timeLabelling.induction P zero (fun _ _ => block _ _) add

theorem unitary_iff_timeBlocks :
    P.Unitary ↔ ∀ b ∈ P.timeBlocks, b.2 = 0 := by
  rw [unitary_iff_factors, ← map_timeBlocks]
  simp only [Multiset.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    unitary_timeBlock]

theorem twist_timeBlock (y : ℝ) :
    (timeBlock σ x).twist y = timeBlock σ (x + y) := by
  simp [timeBlock]

theorem timeBlocks_twist (y : ℝ) :
    (P.twist y).timeBlocks = P.timeBlocks.map (fun b => (b.1, b.2 + y)) := by
  induction P using time_induction with
  | zero => simp
  | block σ x => simp [twist_timeBlock]
  | add _ _ h₁ h₂ => simp [h₁, h₂]

end OAI.NumberTheory.Langlands.Param
