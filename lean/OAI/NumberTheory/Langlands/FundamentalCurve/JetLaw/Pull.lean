module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetFullAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Extension
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Ascent
import OAI.NumberTheory.Langlands.Profile.CylApprox

/-!
# Transporting tests of the jet law
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections Jet Filter TimeGroup _root_.MeasureTheory

variable {R : Arith} {A : R.Bundle} {P : PrimePlaces R} {r : ℝ} {t : Tape P r}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {m : Sample P G} {γ : ReturnGerm P}
variable {port : Port r} {w : ℝ} {f g : Profile G}

section pull

variable {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
  [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H]
variable {l' : t.Label H} {m' : Sample P H} {q : H →ₜ* G}

def Input.pull (q : H →ₜ* G) : Input A G → Input A H
  | .fixed X => .fixed X
  | .jet X => .jet X
  | .step a => .step (a.pull q)

variable (h : JetMap q l m l' m') {x : Input A G}
include h

theorem Input.OK.pull (hx : x.OK m) : (x.pull q).OK m' := by
  cases x with
  | jet _ => exact h.core hx
  | _ => trivial

theorem Input.OK.probe_pull (hx : x.OK m) (z : TimeGroup H) :
    (x.pull q).localProbe m' γ z = x.localProbe m γ (TimeGroup.map q z) := by
  cases x with
  | jet _ =>
    apply congrArg Probe.cut
    funext n
    rw [h.act _ hx, map_mul, map_mul, map_inv, h.theta]
    have e : TimeGroup.map q (tauBack n) = tauBack n := Prod.ext rfl (map_one q)
    rw [e]
  | _ => rfl

theorem Input.OK.global_pull (hx : x.OK m) (hf : port.Fits w f) :
    (x.pull q).globalJetCut l' m' port w (f.pull q) = x.globalJetCut l m port w f := by
  cases x with
  | fixed _ => simp only [globalJetCut, Input.pull, globalCut, h.packet]
  | jet _ => exact h.jet_eq hf hx
  | step a => exact congrArg (tLeft A.gen).sub (h.packet port w (f ⊓ a))

theorem formula_pull (ha : m.Action) (hc : Control γ A) (hf : port.Fits w f)
    {ι : Type} {X : ι → Input A G} {e : LatExpr ι} (ok : ∀ i, (X i).OK m) :
    Formula l' m' γ port w (f.pull q) e (fun i => (X i).pull q) ↔
      Formula l m γ port w f e X := by
  have mble := hc.measurable_density f e (fun i => (ok i).regular ha γ)
  have p := kappa_preserving q h.surjective
  unfold Formula total
  simp_rw [fun i => (ok i).global_pull h hf]
  rw [← p.map_eq, integral_map p.measurable.aemeasurable mble.aestronglyMeasurable]
  simp_rw [density, fun i => (ok i).probe_pull (γ := γ) h]
  rfl

theorem Law.descend (ha : m.Action) (hc : Control γ A) (hf : port.Fits w f)
    (L : Law m' γ t.mult (port.F l' w) (f.pull q) (jet l' m' port w (f.pull q) A)) :
    Law m γ t.mult (port.F l w) f (jet l m port w f A) := by
  intro ι e X ok
  exact (formula_pull h ha hc hf ok).mp (L _ _ (fun i => (ok i).pull h))

end pull

variable [T2Space G] [SecondCountableTopology G]

theorem law_of_lie (ha : m.Action) (hc : Control γ A) (ht : 0 ≤ t.mult)
    (hl : GenericLaws l m) (hf : port.Fits w f)
    (s : (q : LieQuotient G) → Sample P q.G)
    (map : ∀ q : LieQuotient G, JetMap q.proj (l.post q.proj) (s q) l m)
    (dense : ∀ X, m.Core A X → ∀ ε, 0 < ε →
      ∀ᶠ q in atTop, ∃ Y, (s q).Core A Y ∧ dist X Y ≤ ε)
    (act : ∀ q, (s q).Action)
    (law : ∀ q g, port.Fits w g →
      Law (s q) γ t.mult (port.F (l.post q.proj) w) g (jet (l.post q.proj) (s q) port w g A)) :
    Law m γ t.mult (port.F l w) f (jet l m port w f A) := by
  intro _ e₀ X₀ ok₀
  refine law_aux (fun {ι} _ e X ok => ?_) e₀ X₀ ok₀
  refine Formula.of_approx ha hc ht hl hf ok fun ε hε => ?_
  have approx (x : Input A G) (hx : x.OK m) :
      ∀ᶠ q : LieQuotient G in atTop, ∃ y : Input A q.G, y.OK (s q) ∧ Input.Nearby ε x (y.pull q.proj) := by
    cases x with
    | fixed a => exact Eventually.of_forall fun _ => ⟨.fixed a, trivial, .fixed a⟩
    | jet b =>
      filter_upwards [dense b hx ε hε]
      rintro q ⟨c, hc, h⟩
      exact ⟨.jet c, hc, .jet h⟩
    | step a =>
      filter_upwards [a.eventually_approx hε]
      rintro q ⟨b, -, -, -, h⟩
      exact ⟨.step b, trivial, .step h.le⟩
  obtain ⟨q, ⟨g, hg, -, h⟩, k⟩ :=
    ((hf.approx hε).and (eventually_all.mpr fun i => approx _ (ok i))).exists
  choose Y hy hn using k
  exact ⟨_, _, hg.pull q.proj_surjective, fun i => (hy i).pull (map q), h.le, hn,
    (formula_pull (map q) (act q) hc hg hy).mpr (law q g hg e Y hy)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
