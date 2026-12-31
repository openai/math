module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesStudio
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Art
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.MatchAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Slope.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.TrajLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Tour
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Truth
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Climate
import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Driver.Facet
import OAI.NumberTheory.Langlands.LatticeModifications.ExchangeStation

/-!
# Single-slot chisel theorem
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel

open CategoryTheory.Langlands
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

variable {k : ℕ} {X : Plinth r.v k} {β : I → ℝ}

private lemma drive (hx : X.Good U (r.v0.tariff k)) (hb : ∀ᶠ i in U.f, 0 < β i)
    (hq : ∀ᶠ i in U.f, Sound ((r.v i).quake k) (r.v0.quake k).toll) :
    Driver U X β (r.v0.quake k).toll := by
  obtain ⟨n,hn⟩ := hx.root
  filter_upwards [hn,hb,hq] with i hi hb hq
  obtain ⟨x,hx',_⟩ := hi
  exact ⟨x, ⟨hq, fun hz => hx.setBack.clear
    (fun ho => ((r.v0.quake k).tariff_of_ordinary ho).le) hz⟩, hb, hx'⟩

private lemma facets (kit : Slope.Kit) (hx : X.Good U (r.v0.tariff k))
    (hb : ∀ᶠ i in U.f, 0 < β i)
    (T : r.Assays)
    (ht : ∀ D, T k X D → U.CI ∧ Driver U X β (r.v0.quake k).toll ∧
      Advised U X β (r.v0.quake k).toll D) :
    r.Facets U T k X β := by
  by_cases h : ∃ D, T k X D
  · obtain ⟨D,hD⟩ := h
    obtain ⟨_,hd,_⟩ := ht D hD
    have f := hd.facetable kit
    refine ⟨fun E h => f.gate (ht E h).2.2, fun E h => f.holes (ht E h).2.2, ?_⟩
    intro z η hz
    obtain ⟨G,hg,he⟩ := f.turn hz
    exact ⟨G,hg,fun E h => he E (ht E h).2.2⟩
  push Not at h
  refine ⟨fun E he => (h E he).elim, fun E he => (h E he).elim, ?_⟩
  intro z η hz
  refine ⟨⟨fun i => β i • z, fun i _ => X.root i⟩, ?_,fun E he => (h E he).elim⟩
  obtain ⟨n,hn⟩ := hx.root
  filter_upwards [hn,hb] with i hi hb
  obtain ⟨x,hx',_⟩ := hi
  exact ⟨X.goodCone.smul_mem hb hz.center,fun _ => ⟨x,hx',fun _ hy => ⟨x,hx',hy⟩⟩⟩

private lemma sound_slot (axis : AxisAPI) (hr : r.Valid U A) (hs : A.slots = {k}) :
    U.CI ∧ (∀ᶠ i in U.f, Sound ((r.v i).quake k) (r.v0.quake k).toll) ∧
    (∀ s, Neutral l.perm ((y k).profile s).word) := by
  have hk : k ∈ A.slots := by rw [hs]; simp
  obtain ⟨b,hb,_⟩ := Finset.mem_image.mp hk
  exact ⟨(hr.flight.big b hb).ci,
    (hr.toll hk).mono (fun i hi => ⟨axis _,hi⟩), (hr.legal k hk).neutral⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    [HaveTrajectory] [Wall.MatchAPI] [Gale.TourAPI]
    (axis : AxisAPI) (lift : Slope.LiftLaw) (kit : Slope.Kit)
    {f : Fleet R p} (hs : f.SweepLaw.{u})
include axis lift hs

private lemma seam (hx : X.Good U (r.v0.tariff k))
    (hb : ∀ᶠ i in U.f, 0 < β i)
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    {D : ∀ i, Vox R p (C i)} (hD : ∀ i, f.has (D i))
    {E} (he : r.TapeTests U D k X E) :
    U.CI ∧ Driver U X β (r.v0.quake k).toll ∧ Advised U X β (r.v0.quake k).toll E := by
  obtain ⟨x,lens,s,s0,he⟩ := he
  let r' := {r with x,lens,s,s0}
  obtain ⟨d,q,P,A,t,hr,hd,ht⟩ := he
  obtain ⟨ci,hq,hn⟩ := sound_slot axis hr ht.1
  obtain ⟨_,hc⟩ := climate hs hD hr q P t hd
  exact ⟨ci,drive hx hb hq,
    advised (r:=r') lift hc hn hq (X:=X) hx hb ht⟩

include kit

theorem chisels (l : S.Scope p) : f.Chisels.{u} l := by
  intro I U C _ _ _ _ _ _ _ D hD y r k X hx β hb
  exact facets kit hx hb _ fun _ he => seam axis lift hs hx hb hD he

theorem studio (l : S.Scope p) : f.Studio.{u} l := by
  intro I U _ y r k X hx β hb
  refine facets kit hx hb _ ?_
  intro E he
  cases he with
  | tape hD ht => exact seam axis lift hs hx hb hD ht

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
