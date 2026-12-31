module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Rows
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Spool.Toll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Graph
import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Rig.Dress

/-!
# Reading wire gates
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Context
open scoped Ac

namespace Wires.Denoms.Rig

variable {G : Ground} {A : Arena G}
variable {k : Type} [Field k] {W : Wires A k} {D : W.Denoms} {X : W.C}
variable (r : D.Rig) [W.Laws] [D.Laws] [G.LambdaRules] [A.Top]

public lemma see_all {c : Context G.Z} {ι : Type} (u : RayGrid G c ι)
    {f : W.End X →ₐ[k] r.m.R} (hf : r.F.Lands f)
    {a : c.Pose → Mor X X} (h : D.Background c a)
    {x : r.g.Chart c} (he : ∀ i, r.g.read (u.pose i) x = f (a (u.pose i))) :
    ∀ p, r.g.read p x = f (a p) := by
  obtain ⟨_,hx⟩ := x.property
  obtain ⟨_,ha⟩ := r.lands_bg (ray_pos u) hf (a := a) h
  have e := r.screens_bg (ray_pos u) (screens_ray u) hx.bg ha he
  exact congrFun e

open Tower.Level

lemma reads_gate {f : W.End X →ₐ[k] r.m.R} (hf : r.F.Lands f)
    [W.AmpPack]
    {g : G.Z → Mor X X} {a b : Pattern G.Z}
    (t : D.Rings a g) (h : D.Blade b g) (ca : a.IsCutoff) (e : a.Envelope b)
    {x : r.g.Chart (two _ ⊥)} (he : ∀ z, r.g.read ![z,1] x = f (g z)) :
    r.g.Gate a b x := by
  have hx (z w) : r.g.op₂ x z w = f (extPose g z w) := by
    refine r.see_all (yGrid _) hf t.sends.admits (x := x) ?_ ![z,w]
    intro i
    exact (he _).trans (congrArg _ (t.sends.ext_one i).symm)
  refine ⟨ca,e,?_,?_⟩
  · intro z w
    rw [hx]
    constructor
    · intro h
      rw [(t.tests z w).zero h]
      exact map_zero f
    · intro χ
      exact (t.tests z w).depth χ |>.trans
        ((hf.pres r.good).depth _ (t.sends.admits.strict z w).rat).ge
  · obtain ⟨_,_,i,hy,c,l⟩ := hf
    exact Or.inr ⟨_,le_rfl,_,_,D.iso (D.amp h.has _ hy) i.symm i
      (W.clear_inv c) c,fun z w => (l _).symm.trans (hx z w).symm⟩

end Wires.Denoms.Rig

namespace Tower.Level

open ArithmeticIntersections Arith HeckeLFunctions Align


variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable [L.BenchKit] [L.Running]
open scoped BenchKit
variable {H : Harmonic L.ground.K} {S : Set L.Z}
variable {X : L.Spool}

public lemma Spool.Loop.gate {a b : Disc S} {d} (g : X.Loop a b d)
    (hr : (yRack (L := L) H S).Seeded)
    {f} (hf : X.Placed f) {x}
    (e : (yRack (L := L) H S).pricing x = onOp f (X.tap Subtype.val d)) :
    L.game.Gate a.face b.face (p := ⊥) x := by
  let op := X.tap id d
  have c : op ∈ L.yBack.alg X := g.tests.crafted.back
  have h := hr.separated c hf e
  obtain ⟨_,hf,rfl⟩ := hf
  refine L.rigGame.reads_gate hf g.tests g.cuts a.prof.cutoff g.gap (fun z => ?_)
  exact (h z).trans (congrArg _ (KEnd.ext (X.hom_sendEnd (op z))))

end Tower.Level

end OAI.NumberTheory.Langlands.FundamentalCurve
