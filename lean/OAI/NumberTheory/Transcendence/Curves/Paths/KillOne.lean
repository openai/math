module

public import OAI.NumberTheory.Transcendence.Curves.Paths.BarKill
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
import OAI.NumberTheory.Transcendence.Curves.Paths.Riemann

/-!
# Killing first cohomology by finite covers

On a smooth affine curve, using the finite path action associated to
a family of singular cocycles.
-/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Curves
open Cell Betti

variable {X : Type} [TopologicalSpace X] {R : Type} [AddCommGroup R]

lemma exists_path_action {I : Type} (u : I → cohom R X 1) :
    ∃ T : PathAction (fun _ : X => I → R),
      ∀ {x : X} (p : Path x x) v i, T.act (.mk p) v i = v i + loopValue p (u i) := by
  choose c hc he using fun i => Cx.cl_surj (u i)
  let w {x y : X} : πpath x y → I → R := Quotient.lift
    (fun p i => pathEval p (c i)) (fun _ _ h => funext fun i => pathEval_homotopic (hc i) h)
  have t {x y z : X} (p : πpath x y) (q : πpath y z) v :
      v + w (p.trans q) = v + w p + w q := by
    induction p using Path.Homotopic.Quotient.ind with | mk p =>
    induction q using Path.Homotopic.Quotient.ind with | mk q =>
    rw [add_assoc]
    exact congrArg _ (funext fun i => pathEval_trans (hc i) p q)
  refine ⟨⟨fun p => Equiv.addRight (w p), t⟩, ?_⟩
  intro x p v i
  rw [← he i, loopValue_cl p (hc i)]
  rfl

theorem CurveKillOne.assemblyStep [Cover.RET] [CurveTopo] [HBFinite] : CurveKillOne where
  kill := by
    intro k _ _ s A _ _ _ p _
    let S := (single (SFT.aff k A)).HB (Sp.pt s) (ZMod p) 1
    have : Finite S := Module.finite_of_finite (R := ZMod p)
    let f : C(Sol s A, (SFT.aff k A).pt (Sp.pt s)) := ⟨Sol.affPt, Sol.continuous_affPt⟩
    obtain ⟨T, hT⟩ := exists_path_action (fun i : S => singleB _ _ _ _ i)
    obtain ⟨B, ⟨e⟩⟩ := FinEt.realize_action (T.pull f)
    let j := (B.fiberIso s).trans e.symm
    refine ⟨B, ?_, fun i => (singleB _ _ _ _).injective ?_⟩
    · intro x
      let v := (j.e x).symm (fun _ => 0)
      exact ⟨v.val, v.property⟩
    rw [map_zero, singleB_pullB]
    apply loopValue_ext
    intro y a
    rw [map_zero, pullH_apply, loopValue_pull]
    let b := a.map (Sol.affPtHomeo s B).symm.continuous
    let c := b.map (B.proj s).continuous
    rw [loopValue_congr (q := c.map f.continuous)]
    · let v : Pfiber (B.proj s) (B.proj s ((Sol.affPtHomeo s B).symm y)) := ⟨_, rfl⟩
      have fix := j.commutes (.mk c) v
      have lift := (Covering.monodromy_eq_iff (B.proj_finCovering s).covering
        (.mk c) v v).mpr ⟨.mk b, rfl⟩
      rw [Covering.act, lift] at fix
      have ht := hT (c.map f.continuous) (j.e _ v) i
      exact add_eq_left.mp (ht.symm.trans (congrFun fix i))
    · intro t
      change B.affProj.pt (a t) = (B.proj s ((Sol.affPtHomeo s B).symm (a t))).affPt
      rw [← B.affProj_affPt]
      exact congrArg _ ((Sol.affPtHomeo s B).apply_symm_apply _).symm

end OAI.NumberTheory.Transcendence.Curves
