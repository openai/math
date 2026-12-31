module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Canal
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Tide
import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Displace
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# Price along canals, annual version

Separate the physical chord property of a fleet from its price
consequences. For pair-sites we conclude cone convexity,
nestedness, and displacement.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bay

open Filter Worth Supply Custodian PIT

variable {F : Type} [Field F] [NumberField F] [GenericKit.{0}] [VelocityKit.{0}]
  {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {S : FieldSetup F} {l : S.Scope p} {H : Fleet R p}
variable [Serre.Available.{0}]

/-- Physical chord property as a rule for site posters. -/
structure Bends (H : Fleet R p) (l : S.Scope p) : Prop where
  bend {d : Bus H l} {A : Badges} {s : Spire l} {air : Airspace s}
      {X : Type} {site : ∀ i, d.r.poses A i → X} {z : A.slots}
      {sat held base active j T fee} (v : d.box.valid A) (sub : A ⊆ d.mask)
      (h : air.Valid) (canal : Canal s sat held base active j T fee)
      (onSlot : ∀ i, OnSlot s sat held (site i) z) :
    Bend (d.box.surface A v) (d.r.Home d.U A) (fun t => d.headline site (fee t)) T

variable {y : ℕ → S.QuakeShape} {t : Terrain l y}
  {I : Type} {U : UFrame I} {M : Machine I} {q : Lamps M} {h : Holders q}
  {b : Books h.gears} {P : Parade H t b}
variable {s : Spire l}

/-- Every annual ride takes the sticker path through a moon
(so we can apply all of the billing lemmas to it). -/
lemma moon (bas : Bases H l) (bends : Bends H l)
    {X : Type} {D : Deck U} {Z : Finset ℕ} {f : Face}
    {site : {A : Finset ℕ} → A = Z → t.venue.Pose A → X} {z : Booklet h b X}
    (pr : P.Prints f Z site z) (ready : P.Ready D)
    {air : Airspace s} {sat held base active j T fee} (ha : air.Valid)
    (hcanal : Canal s sat held base active j T fee) (hT : 0 ≤ T)
    (slot : ∀ {A} (e : A = Z), ∃ i, OnSlot s sat held (site e) i) :
    ∀ᶠ i in U.f, ∀ A, payOK f (D.tray i) A →
      ∃ (o : P.Day D i) (e : A.slots = Z) (c : ℝ)
        (w : Tide (A := A) (fun _ => site e) o.train c),
        w.Moon T fee := by
  obtain ⟨c,hc,cheap⟩ := hcanal.bounded
  filter_upwards [tide bas pr ready hc] with i hi A hA
  obtain ⟨o,e,w⟩ := hi A hA
  obtain ⟨_,slot⟩ := slot e
  exact ⟨o,e,c,w,hT,cheap,bends.bend w.valid w.sub ha hcanal (fun _ => slot)⟩

variable {Ω : Worth.Mask S} {e : Eagle s Ω} {r : PIT.Station I}
  {D : Deck r.U} {z : Booklet h b s.Pair}

theorem cone (bas : Bases H l) (bends : Bends H l)
    (g : P.Display r D z) (he : e.Valid) : Cone r D e z := by
  have m := fun side f hf a j T hj hT =>
    moon bas bends g.prints g.ready he.air (canal_endpt he side (f := f) hf a (j := j) hj T) hT
      fun hz => ⟨_,onSlot_both g.stays hz he.air.sane.diff side⟩
  constructor
  · intro side f hf a j t T hj ht hle L
    filter_upwards [m side f hf a j T hj (ht.trans hle)] with i h A hA
    obtain ⟨o,_,_,_,h⟩ := h A hA
    rw [g.prints.reg_day o hA]
    exact h.nest_full ht hle
  · intro side f hf a j t d hj ht hd L
    filter_upwards [m side f hf a j (t+d+d) hj (by positivity)] with i h A hA
    obtain ⟨o,_,_,_,h⟩ := h A hA
    rw [g.prints.reg_day o hA]
    exact h.cuts ht hd le_rfl
  · intro side f hf w j hj
    filter_upwards [displacement_tick he side hf w hj] with nj h a T L c
    obtain ⟨hk,tick⟩ := h a
    filter_upwards [m side f hf a _ T hk.le (he.air.depth_pos _).le] with i h A hA
    obtain ⟨o,_,_,_,h⟩ := h A hA
    rw [g.prints.reg_day o hA]
    exact h.tick_full tick

end OAI.NumberTheory.Langlands.LatticeModifications.Bay
