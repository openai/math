module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chart
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Petals
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure

/-!
# Exposing the imprint

Proof-only access to the already-landed chamber proof to expose its
stronger conclusion conveniently without modifying it or duplicating
its arguments. In particular we know the chamber bend has a particular
form via the imprint, giving access to all the generators at slope cuts.

The imprint's `rect` reduces to the chart strip, with `skin.cap` the scalar
through zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split

open Packet Chamber Thick Fold

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {L : Panel.Law Ω}

def imprint (C : Chart A) (ν : Digits) (v : FinPlace P) :
    Imprint K.G (Sb (A.ar.gen (C.row ν))) (0 : A.rooms v (C.row ν)) :=
  ⟨C.prism ν v, C.mark ν⟩

theorem imprint_good {C : Chart A} {ν : Digits} {v : FinPlace P} {B : ℝ}
    (hg : A.Good L) (hc : C.Law) (hn : FitsCut D ν)
    (hD : B * logPrime r.anchor ≤ D)
    (hw : B * ((r.phase v).L / (r.phase v).e) ≤ rest D ν) :
    (imprint C ν v).Good (r.phase v) B ∧ (imprint C ν v).skin.Good (r.phase v) B := by
  have g := good hg.law hc hn hD hw
  refine ⟨g, g.skin_good ?_⟩
  intro l j b c x y hk hb he hx hy
  refine wide hg.law hc hn ?_ (hg.tower.flat 0) ?_ hk he hx hy
  · exact (mul_le_mul_of_nonneg_right hb (cost_anchor _)).trans hD
  · have hL := (r.label_valid v).L_pos
    exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans hw

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Split
