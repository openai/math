module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.KRoof
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Window.Square
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.MatchOn.ZDesc
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform

/-! # Carrying matches -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint

open AG Space _root_.CategoryTheory Counter

lemma hom_exp {P Q : Desk} (f : P.Hom Q) (j z) :
    f.poly (expPart j z) = expPart j (f.route.vec z) := by
  rw [expPart, map_rat_smul, map_pow, ← Desk.deriv, f.poly_deriv]; rfl

namespace Window

variable {G : Ground}
  {IS : Type} [Fintype IS] [DecidableEq IS] {S : Shape (.mk G IS)}
  {IT : Type} [Fintype IT] [DecidableEq IT] {T : Shape (.mk G IT)}
variable {σ τ : Type} {P : Counter S σ}
    {X Y : Node G.k} {w : Window X P}

section
variable {Q : Counter S σ} {v : Window Y Q}
    {u : Y.Map X} {f : P.Refine Q}

def Along.link (e : w.Along v u f) : v.view.Map w.view where
  f := _
  map := f.map
  sub := by
    intro x h
    change ptMap w.f (ptMap _ _) ∈ X.cap at h
    rw [← ptMap_comp, ← Set.mem_preimage,e.some.preimage X.stable,Set.mem_preimage,ptMap_comp] at h
    exact u.sub h

lemma Along.agrees (e : w.Along v u f) :
    (e.link.trans w.gaze).Agrees (v.gaze.trans u) := e

lemma Along.kPull_eq (e : w.Along v u f) (x) :
    e.link.kPull (w.gaze.kPull x) = v.gaze.kPull (u.kPull x) := by
  rw [← Node.Map.kPull_trans,e.agrees.kPull_eq,Node.Map.kPull_trans]


lemma Matches.along [Finite σ] {s j x} (h : w.Matches s j x) (e : w.Along v u f)
    (n : f.Nice) (g : f.toMap.Good) (q : Q.Healthy) :
    v.Matches ((g.deskHom q).script s) j (u.kPull x) := by
  intro _ _ m
  obtain ⟨d,A,hA,rfl,rfl⟩ := Desk.Hom.mem_script _ |>.mp m
  rw [← e.kPull_eq]
  change v.view.MatchOn _ _ (Q.M.supp (Q.costs.eCost (g.depth q d))) _ _
  rw [g.eCost_depth]
  change v.view.MatchOn _ _ (Q.M.supp (f.fee _)) _ _
  rw [n.supp (P.costs.eff d)]
  refine ((h hA).pull e.link).remap f.toMap.vec _ (fun z => ?_) (hom_exp (g.deskHom q) j)
  change Q.H _ = EPicR.pull f.map (P.H _)
  rw [f.toMap.H_vec q,Refine.wd,n.hor,H_apply,map_sub,← n.cl]
  rfl

end


variable [Finite σ] [Finite τ] [WK.StackAPI G.k]
  {Q : Counter T τ} {v : Window Y Q}
  {c : Y.Roof X} {f : P.Map Q}

lemma Matches.carry {s j x} (h : w.Matches s j x) (e : w.Square v c f)
    (g : f.Good) (q : Q.Healthy) :
    v.Matches ((g.deskHom q).script s) j (c.kPull x) := by
  obtain ⟨r,t,p,m,⟨l⟩,⟨n⟩⟩ := e
  let a : (v.view.restrict r.src).Map c.domain :=
    ⟨p,m,fun y hy => by
      change ptMap c.forget.f (ptMap p y) ∈ Y.cap at hy
      rw [← ptMap_comp, ← Set.mem_preimage,l.preimage Y.stable,Set.mem_preimage,ptMap_comp] at hy
      exact hy⟩
  let b : (v.view.restrict r.src).Map w.view :=
    ⟨_,r.map,fun y hy => by
      change ptMap w.f (ptMap _ y) ∈ X.cap at hy
      rw [← ptMap_comp, ← Set.mem_preimage,← n.preimage X.stable] at hy
      exact (a.trans c.leg).sub hy⟩
  have o : c.Over ((v.view.fromRestrict r.src).trans v.gaze) (b.trans w.gaze) :=
    ⟨a,⟨l⟩,⟨n⟩⟩

  intro _ _ i
  obtain ⟨d,A,hA,rfl,rfl⟩ := Desk.Hom.mem_script _ |>.mp i
  change v.view.MatchOn _ _ (Q.M.supp (Q.costs.eCost (g.depth q d))) _ _
  rw [g.eCost_depth]
  apply Node.MatchOn.of_restrict t.zar
  rw [t.supp (P.costs.eff d), ← Node.Map.kPull_trans,o.kPull,Node.Map.kPull_trans]
  refine ((h hA).pull b).remap f.vec _ (fun z => ?_) (hom_exp (g.deskHom q) j)
  change EPicR.pull r.forget (Q.H _) = EPicR.pull r.map (P.H _)
  rw [f.H_vec q,H_apply,map_sub,map_sub,t.hor,t.cl]

end Window
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
