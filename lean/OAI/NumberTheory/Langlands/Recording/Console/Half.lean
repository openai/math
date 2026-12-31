module

public import OAI.NumberTheory.Langlands.Recording.Console.Strip

/-! Two by two product constructions. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

private def duo {C : Ac.{0}} (X : C) : BiproData (fun _ : Bool => X) where
  obj := bip X X
  incl := fun | false => bip.inl | true => bip.inr
  proj := fun | false => bip.fst | true => bip.snd
  diag i := by cases i <;> simp
  off {i j} := by cases i <;> cases j <;> simp
  ext_out h := bip.ext_out (h false) (h true)

variable {I : Type} {C : Ac.{0}} [Tensor C]
    {A : Room I C}

private def two (A : Room I C) : Strip A Bool := ⟨fun _ => duo _⟩

private theorem two_diag (f : A.End) : (two A).repeatOn f = diag f f := by
  apply (two A).rows
  intro k
  rw [Strip.inc_repeat]
  cases k
  · exact (hi_diag f f).symm
  · exact (lo_diag f f).symm

theorem rotational {f : A.End} (h : f ≫ₛ f = A.id) :
    let u := rot A ≫ₛ A.shear f
    u ≫ₛ u ≫ₛ u = diag f f := by
  dsimp only
  have k {B} (g : A.Arr B) : f ≫ₛ f ≫ₛ g = g := by rw [← assoc,h,id_chain]
  apply rows <;> simp [chain_add,k]

/-- Keep high half. -/
def half (f : A.End) : A.twice.End := diag f 0

def jump (f : A.End) : A.twice.End := outL A ≫ₛ f ≫ₛ hi A

@[simp] theorem hi_jump (f : A.End) : hi A ≫ₛ jump f = 0 := by simp [jump, ← assoc]
@[simp] theorem lo_jump (f : A.End) : lo A ≫ₛ jump f = f ≫ₛ hi A := by simp [jump, ← assoc]

theorem product_jump (f g : A.End) :
    (A.shear f ≫ₛ half g ≫ₛ A.shear (-f)) - half g = jump (f ≫ₛ g) := by
  apply rows <;> simp [chain_sub,half]

theorem jump_repeat (f : A.End) :
    diag f f = (-rot A) ≫ₛ jump f + jump f ≫ₛ (-rot A) := by
  have h : hi A ≫ₛ jump f ≫ₛ rot A = 0 := by simp [← assoc]
  have k : lo A ≫ₛ jump f ≫ₛ rot A = -(f ≫ₛ lo A) := by
    rw [← assoc,lo_jump,assoc,hi_rot,chain_neg]
  apply rows <;> simp [chain_add,h,k]

namespace Play

variable [Abel C] [Measured C] [TensorMeasured C]
    {m : Motion I C} {L δ : ℝ}
    (z : Play m L δ A)
include z

theorem diag_cost {f : A.End} (hf : A.Auto f) : m.cost _ (diag f f) = m.cost _ f := by
  rw [← two_diag]
  exact z.repeat_cost (two A) hf

theorem diag_shear (f : A.End) : m.shear _ (diag f f) = m.shear _ f := by
  rw [← two_diag]
  exact z.repeat_shear (two A) f

theorem involution {f : A.End} (h : f ≫ₛ f = A.id) : m.cost _ f ≤ 3 * m.shear _ f := by
  let u := rot A ≫ₛ A.shear f
  have a := auto_shear f
  have b := (back_rot (A := A)).auto
  have v := auto_chain b a
  have k : m.cost _ u ≤ m.shear _ f := by
    exact (z.twice.triangle b a).trans_eq (by rw [z.twice.quiet b local_rot,zero_add]; rfl)
  rw [← z.diag_cost (Back.auto ⟨h,h⟩), ← rotational h]
  refine (z.twice.triangle v (auto_chain v v)).trans ?_
  linarith only [k,z.twice.triangle v v]

variable [QLinear C]

theorem half_bound (f : A.End) : m.shear _ (half f) ≤ 2 * m.shear _ f := by
  let d := diag ((2:ℚ) • A.id) A.id
  have e : d ≫ₛ diag f f - diag f f = half f := by
    apply rows <;> simp [chain_sub,d,half]
    rw [two_smul,add_sub_cancel_right]
  rw [← e, two_mul, ← z.diag_shear f]
  refine (z.twice.sub ..).trans (add_le_add_left ?_ _)
  exact z.twice.pre ((scroll A (q := 2) (by norm_num)).diag (Back.id A))
    (((Local.id A).smul _).diag (Local.id A)) (((Local.id A).smul _).diag (Local.id A)) _

theorem jump_bound (f g : A.End) :
    m.shear _ (jump (f ≫ₛ g)) ≤ 2 * m.shear _ f + 4 * m.shear _ g := by
  rw [← product_jump]
  refine (z.twice.sub ..).trans ?_
  have b : Back (A.shear f) (A.shear (-f)) := ⟨by simp [shear_chain],by simp [shear_chain]⟩
  have k := z.twice.change b b (half g)
  rw [z.twice.diag_cost b.auto,z.twice.diag_cost b.symm.auto] at k
  have v : m.cost _ (A.shear (-f)) = m.shear _ f := z.neg _
  rw [v] at k
  have v' : m.cost _ (A.shear f) = m.shear _ f := rfl
  linarith only [k,v',z.half_bound g]

theorem mul (f g : A.End) : m.shear _ (f ≫ₛ g) ≤ 16 * (m.shear _ f + m.shear _ g) := by
  rw [← z.diag_shear, jump_repeat]
  refine (z.twice.add ..).trans ?_
  let u := jump (f ≫ₛ g)
  linarith only [z.twice.pre back_rot.symm local_rot.neg local_rot u,
    z.twice.post back_rot.symm local_rot.neg local_rot u,z.jump_bound f g,z.nonneg f,z.nonneg g]

end Play

end OAI.NumberTheory.Langlands.Recording.Console
