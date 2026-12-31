module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Voucher
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchBase

/-! # Auxiliary: classes invisible to matching -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
open AG Space

variable {k : Type} [Field k] {X Y : Node k}

def Dull (j : ℕ) (x : X.K) : Prop :=
  ∀ ⦃Z : Node k⦄ (u : Z.Map X) {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR Z.gd} {A},
    Z.Match H j (u.kPull x) A → Z.Match H j 0 A

lemma Dull.pull {j} {x : X.K} (h : X.Dull j x) (v : Y.Map X) : Y.Dull j (v.kPull x) := by
  intro Z u _ _ _ _
  rw [← Map.kPull_trans]
  exact h _

lemma Dull.cut {j} {x : X.K} {ι : Type} [Finite ι] {H : (ι → ℝ) →ₗ[ℝ] EPicR X.gd} {A}
    (h : X.Dull j x) (m : X.Match H j x A) : X.Match H j 0 A :=
  h (.refl X) (by rwa [Map.kPull_refl])

variable (k) [ChowBM k] [Biv (Space k)] [ChowCharge k]

class Dulling : Prop where
  dull {j : ℕ} {X Y Z : Node k} {u : Y.Map X} {v : Z.Map Y} {x : X.K}
    {h : u.Strict} {g : v.Strict} (a : EO.Calibrates u.map h) (b : EO.Calibrates v.map g)
    (e : EO.part j (EO.charge x) = 0) :
    Z.Dull j (v.kPull (u.kPull x))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node
