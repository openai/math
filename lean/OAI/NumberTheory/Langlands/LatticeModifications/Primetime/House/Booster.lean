module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Splitting
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Choreo.Encore

/-!
# Booster

Prepare a serial in stationary conditions for a paid pair Zoom and a
Choreo booking. Need actual activation premise: at each played Ground spot,
a Preview over `omega`.

Key quantifier interface. Return a serial with fixed frames, **before**
assuming a successful Choreo deployment with those frames and any
corresponding Era appointment. When Era is deployed, fix the rerun
screenplay (from Choreo Reunion), **before** assuming an Era appointment.
Evidence: preview and Era splits/same-bare-budgets for every Era appointment.

This file: arbitrary hut.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open ArithmeticShtukas Choreo Rush Lander Supply Emission Anchor Cuisine
open Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {B : Backdrop} {S : FieldSetup F}
  {G : Foundry B S} {s : G.Shop} [GenericKit.{0}]
  {I : Type} {V : UFrame I} {o : Outpost B} {a : S.QuakeShape}
  [Serre.Available.{0}] [VelocityKit.{0}]
variable {L : LabelKit} {R : RateAtlas L} {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C] {v : Vox R o.p C} {H : Fleet R o.p}

/-- Stationary episode ingredients. Only the temperature varies. -/
structure House {p : Nat.Primes} (l : S.Scope p) (a : S.QuakeShape) {I : Type} (V : UFrame I) where
  f : Face
  T : Terrain l (fun _ => a)
  w : I → ℝ

namespace House

section
variable {p : Nat.Primes} {l : S.Scope p} (A : House l a V)

abbrev ep (J : I → UFrame ℕ) : Episode l a (V.bind J) :=
  ⟨⊤, A.f, fun _ => A.T, A.T, A.w ∘ Sigma.fst⟩

end

variable {l : S.Scope o.p} (A : House l a V) (u : Hut s o l)
abbrev showtime (J : I → UFrame ℕ) : Serial u.rush (fun _ => a) :=
  ⟨I,V,fun _ => A.T,A.w,A.f,J⟩

variable {u} {x : Lander.Tape u.plate v} (sx : x.Slot H)
variable (D : Daylight S) (g : Tune l a) (j : ℚ) (J : I → UFrame ℕ)

/-- The Ground book for every setting and rerun. Does not vary over reruns (at least whenever there is Ground clearance). -/
def chapters : Reruns (A.showtime u J).calendar (Plaque S) :=
  fun i n => (A.ep J).book D sx g j ⟨i,n⟩

variable {A D g j J}

/-- Bare server at canonical Year release of a Choreo appointment.
Both root and Ground serve the same bare budget at high across this repertoire. -/
theorem server (pos : 0 < j) {z : Zoom g.pair (Plaque S)} (high : z.σ = g.high j)
    (air : (A.ep J).OnAir D g)
    (p : (A.ep J).Reunion D sx g j)
    {r} (h : (A.ep J).High u g j ((A.ep J).headliner u) r) :
    (A.showtime u J).Server g.pair.face z.σ.Wide r (A.chapters sx D g j J)
      (fun q => Almanac.budget ((g.dial j).price A.T q)) := by
  rw [high]
  refine ⟨h.good, ?_, _, ?_, p.singsHigh h⟩
  · have cov := air.sky.covers pos
    apply (p.royalty air).mono
    intro i ok
    exact ⟨fun wide => ok.good.earns (cov _ wide),
      fun wide hs wide' => ok.good.sends (cov _ wide) hs (cov _ wide')⟩
  · exact fun q wide => ⟨wide, .of_forall fun _ => wide⟩

variable (A D g j)
variable (z : Zoom g.pair (Plaque S)) (k : Spotlight u.rush)

def Looks (J : I → UFrame ℕ) :=
  ∀ᶠ i in V.f, Sleeve.Preview
    ((A.showtime u J).previewPlan z k i (A.chapters sx D g j J i)) (J i)

/-- Activation premise: preview at every played Ground over the rerun frame
`omega`. -/
def Audience :=
  ∀ (J) (i : I) (n) (b : (A.ep J).Ground D g ⟨i,n⟩), b.Paid sx j →
    Sleeve.Preview ((A.showtime u J).previewPlan z k i (fun _ => b.sheet sx j)) .omega

variable {A sx D g j z k}

omit [VelocityKit] in
theorem chapter_eq {i n} (b : (A.ep J).Ground D g ⟨i,n⟩) :
    A.chapters sx D g j J i = fun _ => b.sheet sx j := by
  funext n'
  have hb : (A.ep J).Ground D g ⟨i,n'⟩ :=
    ⟨b.wide,b.valid,b.fit,b.sub,b.pair,b.outlook⟩
  exact hb.book sx j

/-- Run the Ground preview over the common rerun frame at almost
every setting. -/
theorem booster (h : A.Audience sx D g j z k)
    (air : (A.ep (fun _ => .omega)).OnAir D g)
    (p : (A.ep (fun _ => .omega)).Reunion D sx g j) :
    A.Looks sx D g j z k (fun _ => .omega) := by
  apply ((UFrame.eventually_bind ..).mp air.ground).mono
  intro i ev
  obtain ⟨n,b⟩ := ev.exists
  rw [chapter_eq b]
  exact h _ i n b (p.paid _ b)

end House

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
