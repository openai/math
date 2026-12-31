module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Latch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Price
public import OAI.NumberTheory.Langlands.AG.WeakCone

/-!
# Funded range of a coupon

`L` of a stamp is in the *ideal* direction, so is priced **positively**.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG

variable {R : Roster} {S : Shape R}

namespace Center.Latch

variable {c : S.Center} {T : Trait S} {n : ℕ+} (L : c.Latch T n)

lemma high : 1 ≤ (L.level : ℕ∞) := by exact_mod_cast L.pos

def thread : (S.Panel → ℝ) →ₗ[ℝ] EPicR L.M.special.gd :=
  (EPicR.pull L.M.special.baseMap).comp
    ((EPicR.pull (S.forgetMap L.high)).comp S.widthPrice)

def tip : EPicR L.M.special.gd := EPicR.cls (L.cloak.e.L.pull L.M.gdSp)

def Bank (κ : ℝ) : Prop :=
  (∀ w, S.ValidWidth w → L.thread w ∈ L.M.special.gd.weak) ∧
  L.thread S.principal + κ • L.tip ∈ L.M.special.gd.weak


lemma Bank.fund {L : c.Latch T n} {κ y : ℝ} {w}
    (h : L.Bank κ) (hk : 0 < κ) (hy : 0 ≤ y)
    (hw : S.ValidWidth (w - (y/κ) • S.principal)) :
    L.thread w + y • L.tip ∈ L.M.special.gd.weak := by
  have e :
      L.thread (w-(y/κ) • S.principal) + (y/κ) • (L.thread S.principal + κ • L.tip) =
      L.thread w + y • L.tip := by
    rw [smul_add,smul_smul,div_mul_cancel₀ y hk.ne', ← map_smul,
      ← add_assoc, ← map_add,sub_add_cancel]
  rw [← e]
  apply add_mem (h.1 _ hw)
  intro b
  rw [map_smul]
  exact mul_nonneg (div_nonneg hy hk.le) (h.2 b)

end Center.Latch
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
