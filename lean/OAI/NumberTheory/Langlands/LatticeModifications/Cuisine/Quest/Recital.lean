module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Caption
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Card
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Digest

/-!
# Sampling bare mintage.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Sleeve Supply Tide Filter Emission

open Primetime
open scoped Topology Ac

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I} {U : UFrame I}
    {x : Years K S} {m : S.Records} {F G : Face}

lemma Past.dock (h : Past U x m F) : Bare.Dock (m.station U F) (x.lamp m) := by
  obtain ⟨_,_,_,h⟩ := h
  exact ⟨h.aboard, fun i => (h.lamp i).dark, fun i => (h.lamp i).factor⟩

variable {J : Type} {W : UFrame J} {N : J → Type} {V : ∀ j, UFrame (N j)}
    [Serre.Available.{0}] {Z : Type} [GeneralizedBooleanAlgebra Z]
    {π : (W.bind V).Reindex U}
    {r : Recipe U (x.lamp m) Z} {r' : ∀ j, Recipe (V j) (rowLamp π x m j) Z}
    {wide : Qty → Prop} {wide' : J → Qty → Prop}
    {fee : Qty → Z → ℝ} {fee' : J → Qty → Z → ℝ}

omit [Serre.Available] in
lemma sampleHolds : (sample π).Holds U :=
  ⟨π.eventually_iff.symm.trans (Woof.sigma_holds V).iff⟩

lemma Story.caption [Bare.Hand] (s : Story π x m F r r' wide wide' fee fee')
    (age : Past U x m F)
    {A : I → Tokens} {mark : I → Marker} {E : Battery (x.machine m)} {q : Qty} {c : ℝ}
    (slot : Slot (m.station U F) A mark q E c)
    (w : wide q) :
    Caption π r r' q (.word A E) := by
  have flat := swell_slot slot
  refine ⟨?_, s.cross ⟨w,rfl⟩ flat (.of_forall fun _ => .const flat.white.supports), ?_⟩
  · exact Bare.Hand.bounded age.dock (flat.swarm le_rfl)
  · obtain ⟨d,t,g⟩ := slot_rows slot (sampleHolds (π := π)) le_rfl
    refine ⟨_, fun j z => d j * fee' j q z, s.flat.earns w flat, ?_, fun z => t.mul (s.price q w z)⟩
    filter_upwards [s.rows, g, s.steady q w] with j good place live
    exact ⟨good.1, good.2.earns live (swell_slot place)⟩

/-- Row mask compatibility for tape edges between slots. -/
lemma Story.edges (s : Story π x m F r r' wide wide' fee fee')
    {A A' : I → Tokens} {mark mark' : I → Marker} {E E' : Battery (x.machine m)}
    {q q' : Qty} {c c' : ℝ}
    (slot : Slot (m.station U F) A mark q E c)
    (slot' : Slot (m.station U F) A' mark' q' E' c')
    (w : wide q) (w' : wide q') (le : q ≤ q') :
    ∀ᶠ j in W.f, ∀ (f : Tape _ (snippet (M := x.machine m) π (.word A E) j)
      (snippet π (.word A' E') j)) z,
      (mealMap (V j) _ f).push ((r' j).k q _ z) ≤ (r' j).k q' _ z := by
  obtain ⟨_,_,a⟩ := slot_rows slot (sampleHolds (π := π)) le_rfl
  obtain ⟨_,_,b⟩ := slot_rows slot' (sampleHolds (π := π)) le_rfl
  filter_upwards [s.rows,a,b,s.steady _ w,s.steady _ w'] with j good aj bj u v
  exact good.2.sends u (swell_slot aj) v (swell_slot bj) le (.of_forall fun _ => le)

omit [Serre.Available] in
private lemma sampleBare (π : (W.bind V).Reindex U) (x : Years K S) (m : S.Records)
    (G : Face) (j) :
    Mintage.office (sample π) (bareOffice G (x.viewer m)) j =
      bareOffice G ((rowYears π x j).viewer (rowRecords π m j)) := by
  unfold Mintage.office bareOffice Woof.duplex
  congr 2
  funext _ c
  cases c <;> rfl

variable [CaptionAPI]

theorem Story.sample [U.CI] [Bare.Hand] [OpenWater]
    {n : ℕ} (s : Story π x m F r r' wide wide' fee fee')
    (bij : Function.Bijective π)
    (flat : Past U x m F) (axis : Past U x m G)
    (row : ∀ᶠ j in W.f, BareMint (rowStation π F m j) (rowStation π G m j)
      ((rowYears π x j).viewer (rowRecords π m j)) (r' j) (wide' j) n) :
    BareMint (m.station U F) (m.station U G) (x.viewer m) r wide n := by
  intro y hy
  have g := (Bare.Hand.ready (v := x.viewer m) axis.dock).fluent
  refine Mintage.relay (sampleHolds (π := π)) bij g.aboard.toAdjusted g.regular.toRates
    (g.aboard.sail.peer _ _ rfl g.heading g.regular.toRates
      (fun x a h => (g.regular.stretch x a h x h le_rfl).2))
    (fun j => (r' j).wage (wide' j)) ?_ ?_
  · filter_upwards [row] with j h
    rw [sampleBare]
    exact h y hy
  · intro Y P f redeem q b pos A mark E c cp pack
    apply Primetime.honors π _ r' _ _ _ (wides := wide')
    · intro v
      exact s.caption flat (pack.slot v) (pos v).1
    obtain ⟨d,t,p⟩ := packed_rows pack (sampleHolds (π := π)) le_rfl
    have w := eventually_all.mpr (fun v => s.steady _ (pos v).1)
    filter_upwards [redeem,p,w,t.eventually (eventually_gt_nhds cp)] with j red pj wj dj
    exact red _ _ (fun v => ⟨wj v, (pos v).2⟩) dj pj

omit [Serre.Available] in
lemma storyKit_of [Bare.Hand] [OpenWater] : StoryKit where
  sample s bij _ci := s.sample bij

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
