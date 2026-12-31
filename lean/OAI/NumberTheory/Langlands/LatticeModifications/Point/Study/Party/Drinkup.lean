module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party.Feast
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Buffet.Gravy
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Provender
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Pantry.Dessert
import Mathlib.Tactic.Linarith

/-! Collecting. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party

open Wall _root_.Filter _root_.Topology

variable {I F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Beacon B I} {l : S.Scope o.p} {s : Study l I} {D : Dress}
  (P : s.Party o D)
  (b : Buffet)
  (snow : ℝ → Set (s.dome D))
  {rr : Roster} {sh : Shape rr} {A : Ordnance sh}

variable {b snow}

public lemma feast {G R t ε η}
    {p : Pantry A} {oven : Oven p.I} {m : p.V → ℝ} {U : p.r.Labels}
    (g : p.Good) (load : p.Loaded oven) (run : p.Range oven b)
    (fund : b.Funds G R t ε)
    (small : 6*ε ≤ η)
    (close : p.Close m b.δ)
    (wells : p.Wells U b.τ ε)
    (volume : s.t.sched.harvest D.hull ∈ Set.Icc 0 (b.B^b.n * G))
    (hot : P.Heat b snow p oven.tension m U)
    (low : P.Cool b snow R ε) :
    P.Revenue η := by
  intro _ w hw q hq
  have bound : ∀ᶠ ρ in 𝓝[>] 0, b.ceiling ρ < w :=
    ((continuousAt_id.mul_const b.B).mul_const b.cap).continuousWithinAt.eventually
      (gt_mem_nhds (by simpa using hw))
  obtain ⟨ρ,⟨r,sub,⟨n,h,stake⟩,price⟩,pos,high,v,hv,coup⟩ :=
    ((run.hungry g load close wells hot).and_eventually
      (eventually_mem_nhdsWithin.and (bound.and low))).exists
  change 0 < ρ at pos
  have soft := h.good.soft.restrict (h.good.open' none) (r.attends none)
  have ref := coup _ price.cold ((r.attends none).trans (r.halls.trans sub)) _ soft
    (fun x hx => (h.good.bounds x (r.attends none hx)).trans (fund.roomy pos))
  refine P.lunch_of_served h P.rich_abroad sub ?_ ref
    fund.δ.le (fund.fee pos) (fund.floor pos).le (fund.fee_le pos)
    (fund.pay pos hv) ⟨fund.ceiling pos,high⟩ ?_
  · rintro (_|j) ne
    · exact (ne rfl).elim
    · exact price.pays j
  linarith only [(fund.fate volume.1 volume.2).trans stake,hq,small]

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Study.Party
