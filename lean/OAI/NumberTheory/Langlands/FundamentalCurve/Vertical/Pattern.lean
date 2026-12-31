module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelLevel
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Vertical profiles
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open Analysis.Langlands

open ArithmeticIntersections Tower TimeGroup _root_.MeasureTheory


variable {B : Base} {J : Type}

/-- Signed diagonal profiles (on the diagonals i≠y). -/
structure Pattern (T : Tower B) (y : J) where
  val : {i // i ≠ y} → T.Z → ℝ
  good (i) : IsSignal (val i)

variable {T : Tower B} {y : J}

namespace Pattern

instance : Zero (Pattern T y) := ⟨⟨0, fun _ => .zero⟩⟩
instance : Add (Pattern T y) := ⟨fun p q => ⟨p.val + q.val, fun i => (p.good i).add (q.good i)⟩⟩
instance : Neg (Pattern T y) := ⟨fun p => ⟨-p.val, fun i => (p.good i).neg⟩⟩
instance : SMul ℝ (Pattern T y) := ⟨fun r p => ⟨r • p.val, fun i => (p.good i).const_smul r⟩⟩
instance : Max (Pattern T y) := ⟨fun p q => ⟨p.val ⊔ q.val, fun i => (p.good i).sup (q.good i)⟩⟩
instance : Min (Pattern T y) := ⟨fun p q => ⟨p.val ⊓ q.val, fun i => (p.good i).inf (q.good i)⟩⟩
instance : LE (Pattern T y) := ⟨fun p q => p.val ≤ q.val⟩
instance : LT (Pattern T y) := ⟨fun p q => p.val < q.val⟩

theorem inj : Function.Injective (fun p : Pattern T y => p.val) := by
  rintro ⟨_,_⟩ ⟨_,_⟩ rfl
  rfl

@[ext] theorem ext {p q : Pattern T y} (h : ∀ i z, p.val i z = q.val i z) : p = q :=
  inj <| funext fun _ => funext <| h _

variable (p q : Pattern T y) (i : {i // i ≠ y}) (z : T.Z)

@[simp] theorem zero_val : (0 : Pattern T y).val i z = 0 := rfl
@[simp] theorem add_val : (p+q).val i z = p.val i z + q.val i z := rfl
@[simp] theorem neg_val : (-p).val i z = -p.val i z := rfl
@[simp] theorem smul_val (r : ℝ) : (r • p).val i z = r * p.val i z := rfl
@[simp] theorem sup_val : (p ⊔ q).val i z = p.val i z ⊔ q.val i z := rfl
@[simp] theorem inf_val : (p ⊓ q).val i z = p.val i z ⊓ q.val i z := rfl

instance : AddCommGroup (Pattern T y) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc _ _ _ := inj (add_assoc ..)
  zero_add _ := inj (zero_add _)
  add_zero _ := inj (add_zero _)
  neg_add_cancel _ := inj (neg_add_cancel _)
  add_comm _ _ := inj (add_comm ..)

instance : Lattice (Pattern T y) :=
  fast_instance% Function.Injective.lattice _ inj .rfl .rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsOrderedAddMonoid (Pattern T y) where
  add_le_add_left := fun _ _ h _ => add_le_add_left (α := _ → _ → ℝ) h _

theorem le_def : p ≤ q ↔ ∀ i z, p.val i z ≤ q.val i z := Iff.rfl


/-- Factoring through the quotient motions of level L (actual functions). -/
def At (L : T.Level) : Prop :=
  ∀ j a b, TimeGroup.map L.proj a = TimeGroup.map L.proj b → p.val j a = p.val j b

/-- Pointwise almost-everywhere ordering. -/
def AELe : Prop := ∀ j, p.val j ≤ᵐ[kappa T.K] q.val j

def weight : ℝ := ∑ᶠ j, ∫ a, p.val j a ∂kappa T.K

/-- Positive part on a diagonal. -/
def gain : Profile T.K := ⟨(p ⊔ 0).val i, (p ⊔ 0).good i, fun _ => le_sup_right⟩

/-- Negative part on a diagonal. -/
def loss : Profile T.K := (-p).gain i

@[simp] theorem gain_apply : p.gain i z = p.val i z ⊔ 0 := rfl

@[simp] theorem loss_apply : p.loss i z = (-p.val i z) ⊔ 0 := rfl

end Pattern

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
