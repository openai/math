module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.XLine
public import OAI.NumberTheory.Transcendence.MixedTate.AV.XRelative
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration

/-!
# Absolute and relative periods via real lines
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

open Analytic Form Betti Module

variable {k : Type} [Field k] {G : AGp (Sp k)} {s : (Sp k).pt ℂ}
variable {α : Form (G.pt s)} {L : Dual ℂ (G.Lie s)}

lemma LineEval.interval (h : LineEval α L) (b : G.pt s) (v : G.Lie s) :
    (∫ t : ℝ in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ))
      (α.eval (realLine b v) t)) = L v := by
  have he : (fun t => Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval (realLine b v) t)) =
      fun _ => L v := funext (h b v)
  rw [he]
  simp

variable [ExpTheory] [PreconnectedSpace (G.pt s)]

lemma LineEval.hBetti_eq (h : LineEval α L)
    (closed : d α = 0) {c : cohom ℂ (G.pt s) 1}
    (e : (restrictSmooth ℂ (G.pt s)).H 1 c = integralClass 1 α)
    (v : G.lattice s) :
    G.hBetti s c v = L v := by
  rw [hBetti_apply]
  refine (loopValue_of_integral closed e (expLoop v) (F := realLine 0 v)
    (fun _ _ => smooth_realLine ..) (fun _ => rfl)).trans ?_
  exact h.interval 0 v

variable {ι : Type} [DecidableEq ι] [Finite ι]

lemma LineEval.hRel_eq (h : LineEval α L) (closed : d α = 0)
    (d : Labels ι) (j : (ι → ℤ) →+ G.ratPt)
    {smooth : ∀ x, SmoothAt (d.an j s) x}
    (rel : pullGlobal (d.an j s) smooth α = 0)
    {c : relCohom ℂ (d.an j s) 1}
    (e : (relRestrictSmooth ℂ (d.an j s) smooth).H 1 c =
      relIntegralClass (d.an j s) smooth 1 α 0)
    (x : G.Lambda j s) :
    d.hRel j s c x = L x.log := by
  induction x using d.induction with
  | add x y hx hy => simp [hx, hy]
  | @path a b p =>
    rw [Labels.hRel_lam, relValue_homotopic _ (homotopic_straight p),
      relValue_of_integral closed (by rw [map_zero,rel]) e _
        (F := realLine _ (pathLog p)) (fun _ _ => smooth_realLine ..) (fun _ => rfl),
      h.interval]
    simp

end OAI.NumberTheory.Transcendence.AGp
