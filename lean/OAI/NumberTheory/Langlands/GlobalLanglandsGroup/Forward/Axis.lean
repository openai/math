module

public import OAI.NumberTheory.Langlands.FRep.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-! Packet representation: compact action times time shifts. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

abbrev Times (n : ℕ) := Fin n → Multiplicative ℝ
abbrev Axis (G : Type*) (n : ℕ) := Fin n → Multiplicative ℝ × G

variable {G : Type*} [Group G] {n : ℕ}

def tPart : Axis G n →* Times n where
  toFun z i := (z i).1
  map_one' := rfl
  map_mul' _ _ := rfl

def kPart : Axis G n →* (Fin n → G) where
  toFun z i := (z i).2
  map_one' := rfl
  map_mul' _ _ := rfl

def tIncl : Times n →* Axis G n where
  toFun t i := (t i, 1)
  map_one' := rfl
  map_mul' _ _ := funext fun _ ↦ Prod.ext rfl (one_mul _).symm

def kIncl : (Fin n → G) →* Axis G n where
  toFun k i := (1, k i)
  map_one' := rfl
  map_mul' _ _ := funext fun _ ↦ Prod.ext (one_mul _).symm rfl

@[simp] theorem tPart_tIncl (G : Type*) [Group G] (t : Times n) :
    tPart (tIncl (G := G) t) = t := rfl
@[simp] theorem kPart_kIncl (k : Fin n → G) : kPart (kIncl k) = k := rfl
@[simp] theorem tPart_kIncl (k : Fin n → G) : tPart (kIncl k) = 1 := rfl
@[simp] theorem kPart_tIncl (t : Times n) : kPart (tIncl (G := G) t) = 1 := rfl

theorem axis_ext {z z' : Axis G n} (h : tPart z = tPart z') (h' : kPart z = kPart z') :
    z = z' := funext fun i ↦ Prod.ext (congr_fun h i) (congr_fun h' i)

theorem kPart_mul_tPart (z : Axis G n) : kIncl (kPart z) * tIncl (tPart z) = z :=
  axis_ext (by simp) (by simp)

theorem tIncl_commute (t : Times n) (z : Axis G n) : Commute (tIncl t) z :=
  axis_ext (by simp [mul_comm]) (by simp)

@[simp]
theorem tPart_mulSingle (i : Fin n) (z : Multiplicative ℝ × G) :
    tPart (Pi.mulSingle i z) = Pi.mulSingle i z.1 := by
  funext j
  change ((Pi.mulSingle i z : Axis G n) j).1 = _
  by_cases h : j = i <;> simp [h]

@[simp]
theorem kPart_mulSingle (i : Fin n) (z : Multiplicative ℝ × G) :
    kPart (Pi.mulSingle i z) = Pi.mulSingle i z.2 := by
  ext j
  change ((Pi.mulSingle i z : Axis G n) j).2 = _
  by_cases h : j = i <;> simp [h]

section

variable [TopologicalSpace G]

theorem continuous_tPart : Continuous (tPart (G := G) (n := n)) :=
  continuous_pi fun i ↦ (continuous_apply i).fst

theorem continuous_kPart : Continuous (kPart (G := G) (n := n)) :=
  continuous_pi fun i ↦ (continuous_apply i).snd

theorem continuous_tIncl : Continuous (tIncl (G := G) (n := n)) :=
  continuous_pi fun i ↦ (continuous_apply i).prodMk continuous_const

theorem continuous_kIncl : Continuous (kIncl (G := G) (n := n)) :=
  continuous_pi fun i ↦ continuous_const.prodMk (continuous_apply i)

end

variable (R : FRep ℂ (Fin n → G))

private def op (z : Axis G n) : Module.End ℂ (Times n → R) where
  toFun h t := R.ρ (kPart z) (h (t * tPart z))
  map_add' _ _ := funext fun _ ↦ map_add _ _ _
  map_smul' _ _ := funext fun _ ↦ map_smul _ _ _

/-- Axis group action on packets. -/
@[no_expose] def act : Representation ℂ (Axis G n) (Times n → R) where
  toFun := op R
  map_one' := by
    ext h t
    change R.ρ (kPart 1) (h (t * tPart (1 : Axis G n))) = h t
    simp
  map_mul' z z' := by
    ext h t
    change R.ρ (kPart (z*z')) (h (t * tPart (z*z'))) =
      R.ρ (kPart z) (R.ρ (kPart z') (h (t * tPart z * tPart z')))
    simp [mul_assoc]

theorem act_apply (z) (h) (t) :
    act R z h t = R.ρ (kPart z) (h (t * tPart z)) := by rfl

theorem act_time (s) (h) (t) : act R (tIncl s) h t = h (t * s) := by
  simp [act_apply]

theorem act_compact (k) (h) (t) : act R (kIncl k) h t = R.ρ k (h t) := by
  simp [act_apply]

/-- Weak continuity of a packet (equivalently, continuity for the
unique Hausdorff vector topology). -/
def Regular (h : Times n → R) : Prop := ∀ ℓ : Module.Dual ℂ R, Continuous (ℓ ∘ h)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
