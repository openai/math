module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Bend
public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagActual
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalDisp
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook.CrookChamber
import OAI.NumberTheory.Langlands.RankPP.Transport

/-!
# Diagonal chambers give the crook law

Final transfer as in `ReplicaProof`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}

open Arith

private theorem in_chamber [RankQuotients.{0}] [EvalSimplex]
    {R : Arith} {v : R.Place} (e : v.Eval) (s : Specialization v) {F : TFun C R.B}
    (f : S.Emb (R.wireOver F)) (d : ℝ) {X Y}
    (x : (WinRead.chamber e s f d).pred X) (y : (WinRead.chamber e s f d).pred Y) :
    Crook.Two (WinRead.chamber e s f d) d x y := by
  intro a b p hp hx hy t ht
  let W := e.chamber (-d) 0
  let V := e.chamberTensor (-d) 0
  let w := WinRead.chamber e s f d
  have h : rk (w.ten.cyl Y x ⊔ w.ten.lcyl X y) =
      rk (V.cyl (F Y) x ⊔ V.lcyl (F X) y) := by
    rw [← W.rk_map_hom (F.mul X Y),W.map_sup]
    exact congrArg rk (congrArg₂ (· ⊔ ·) (V.pull_cyl F Y x) (V.pull_lcyl F X y))
  rw [h]
  exact Crook.chamber e (R.asBundle (F X)) (R.asBundle (F Y)) hp
    ((WinRead.rank_map_wire f X).trans a) ((WinRead.rank_map_wire f Y).trans b)
    x y hx hy ht

theorem fillBend [EvalSimplex] [HaveDiagActual] : Bend where
  law {B} _ _ {T} _ _ _ r _ _ z d := by
    obtain ⟨U,hz,ho,-,hu⟩ := Profile.Cell.exists_mem (z := z) Filter.univ_mem
    obtain ⟨ζ,rfl⟩ := (r.L.address U hu).exists_eq
      (show z ∈ interior (U : Set T.Z) by rwa [ho.interior_eq])
    have h := r.d.evalLaws ζ
    apply Crook.transport (WinRead.Same.symm (h.same d)) (r.good ..) (h.tangent.good d)
    intro _ _ _ _
    exact in_chamber _ _ _ _ _ _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
