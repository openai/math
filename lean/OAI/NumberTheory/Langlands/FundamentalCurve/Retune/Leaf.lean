module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Down
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.Rotate
public import OAI.NumberTheory.Langlands.FundamentalCurve.Retune.DDown
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag.Orders

/-! Leaf transport. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Retune

open Analysis.Langlands
open CategoryTheory Sites Forms

variable {k l : Type} [Field k] [Field l]

open HeckeLFunctions Lift
attribute [local instance low] InnerProductSpace.complexToReal

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P : Type} [AddCommGroup P] [Module ℝ P]

section
variable (neg : Bool) (Q : QuatStr V)

abbrev swing := (rotate neg Q).toLinearIsometry.toContinuousLinearMap
abbrev tick := PSquare.map (swing neg Q)
abbrev slot : PSquare ℝ V × P →ₗ[ℝ] PSquare ℝ V × P :=
  (tick neg Q).toLinearMap.prodMap .id

lemma tick_commute (g : V →L[ℝ] V) (hg : ∀ x, g (rotate neg Q x) = rotate neg Q (g x)) (y) :
    tick neg Q (PSquare.map g y) = PSquare.map g (tick neg Q y) := by
  have : g.comp (swing neg Q) = (swing neg Q).comp g := ContinuousLinearMap.ext hg
  apply DFunLike.congr_fun (f := (tick neg Q).comp (PSquare.map g))
    (g := (PSquare.map g).comp (tick neg Q))
  unfold tick
  rw [← PSquare.map_comp, ← PSquare.map_comp, this]
end

namespace Voice
variable [Points k] [Points l] {e : Retag k l} {neg : Bool} (v : Voice e neg)
  {D : Display l} [IsSite D] {U : Setup D P}
  (Q : QuatStr V) (b : U.Leaf V)

def readForms : V →ₗ[ℂ] Γₘ (e.family U.family).O where
  toFun x := v.down _ (b.forms (rotate neg Q x))
  map_add' _ _ := by rw [map_add,map_add,map_add]
  map_smul' z x := by
    rw [rotate_smul, map_smul, v.down_smul, twist_twice]
    rfl

def read : (e.setup U).Leaf V where
  forms := v.readForms Q b
  domain := b.domain.comap (slot neg Q)
  emit := (dDown e U.family).toLinearMap.comp (b.emit.comp (slot neg Q))

lemma unary (h : b.Unary) : (v.read Q b).Unary where
  bijective := (v.down _).bijective.comp (h.bijective.comp (rotate neg Q).bijective)
  small x := (v.down_small ..).trans ((h.small (fun i => rotate neg Q (x i))).trans (by
    simpa using! ((rotate neg Q).isometry.isEmbedding.tendsto_nhds_iff
      (f := x) (l := Filter.atTop) (y := 0)).symm))

private lemma read_mem (a) :
    a ∈ (v.read Q b).domain ↔ slot neg Q a ∈ b.domain := Iff.rfl

variable [Lattice P]

lemma moves {F φ} {c : U.Compare U F φ}
    (g : V →L[ℝ] V) (hg : ∀ x, g (rotate neg Q x) = rotate neg Q (g x))
    (h : b.Transports b c g) :
    (v.read Q b).Transports (v.read Q b) (e.setup_compare c) g := by
  constructor
  · intro x
    refine (v.down_pull U.family c.mapping (b.forms (rotate neg Q x))).symm.trans ?_
    rw [h.forms,hg]
    rfl
  · intro a ha
    rw [read_mem] at ha ⊢
    change (tick neg Q (PSquare.map g a.1), φ a.2) ∈ b.domain
    rw [tick_commute _ _ g hg]
    exact h.domain (a := slot neg Q a) ha
  · intro a ha
    change _ = dDown e _ (b.emit (tick neg Q (PSquare.map g a.1), φ a.2))
    rw [tick_commute _ _ g hg]
    exact (dDown_pull e U.family c.mapping _).symm.trans (congrArg _ (h.emit (a := slot neg Q a) ha))

end Voice

end OAI.NumberTheory.Langlands.FundamentalCurve.Retune
