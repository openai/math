module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reload
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.OneMark
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.Neutral
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkMore
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth

/-!
# Path from an anchor at the same pin using the pinned Tow lemma.

We use its single snip-level guarantee in the sample-high argument.
Steps are Glides, so accessible to base and rows separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open scoped Topology

variable [Serre.Available.{0}]
variable {K : Ac.{0}} [Tensor K]
variable {I : Type}
variable {q : Qty} {y z : I → Qty} {d : I → Marker} {c : ℝ}

section
variable {x : Lot K I} {a : Batch x.M.N}

omit [Serre.Available] in
private theorem moment (pad : x.hedge.st.pad = 0)
    (h : Ship x q a y d c) (e : y =ᶠ[x.U.f] z) :
    Moment x.hedge.st a q z d c := by
  have n : Near x.hedge.st y q := .from_approach h.marked.approaches pad.ge
  refine ⟨n.congr_width e, ?_, h.marked.allowed, h.marked.regular.spare, h.mass⟩
  filter_upwards [h.marked.term,h.marked.badge,e] with i t g same
  exact ⟨fun j => ⟨(t j).1,g.1 j,(t j).2.trans same⟩,g.2.1.1,g.2.2⟩

omit [Serre.Available] in
private theorem moment_ship {b : Batch x.M.N} (pad : x.hedge.st.pad = 0)
    (h : Ship x q a y d c)
    (k : Moment x.hedge.st b q z d c) (wake : Tow.ClearWake x.hedge.st b) :
    Ship x q b z d c := by
  refine ⟨⟨⟨k.near.to_approach pad,k.allowed,?_⟩,⟨k.spare,wake⟩,?_,?_⟩,h.white,k.mass⟩
  · exact k.deck.mono fun _ t j => ⟨(t.1 j).1,(t.1 j).2.2⟩
  · filter_upwards [h.marked.badge,k.deck] with _ g t
    exact ⟨fun j => (t.1 j).2.1,g.2⟩
  · exact ⟨c+1,k.mass.eventually (ge_mem_nhds (lt_add_one c))⟩

end

def Jetty (x : Lot K I) (q : Qty) (y : I → Qty) (d : I → Marker) (c : ℝ)
    (l : I → Lane) (v : I → ℝ)
    (a : Batch x.M.N) (w : I → Qty) :=
  Ship x q a w d c ∧ (w = y ∨ w = snip l y) ∧ weight x.M a =ᶠ[x.U.f] v

variable {S : Theme I} {x : Years K S}
variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {F : Face} {m : S.Records}
local notation "X" => x.harbor U F m


variable {a b : Batch (x.machine m).N}
variable (hp : Primed U p s F m)
include hp

/-- We start the track at the given ship, so all intermediate weights are
eventually the given ones. -/
theorem quay (h : Ship X q a y d c) (pc : 0 < c) :
    ∃ (t : Buoy I K), t.fare = q ∧ t.mark = d ∧ t.Valid X ∧
      ((fun i => (t.bag i).width) =ᶠ[U.f] y) ∧
      ∃ l, Opening U m.kit F l ∧
        Tow.Track U (fun _ => ⊤) (Jetty X q y d c l (weight (X).M a))
          a y (t.batch X) y := by
  obtain ⟨l,o⟩ := hp.aboard.stock.has_opening
  obtain ⟨t,rfl,rfl,valid,b,e⟩ := hp.anchor hp.retune h pc
  have eq : (fun i => (t.bag i).width) =ᶠ[U.f] y := e.mono fun _ => And.left
  refine ⟨t,rfl,rfl,valid,eq,l,o,?_⟩
  have pad := hp.geo.cal.pad
  refine (Tow.pinned o (.of_forall hp.aboard.toFoundation.wealth)
    (.of_forall fun i => Store.bank_top _)
    (moment pad h (EventuallyEq.refl ..)) (moment pad b eq)
    (e.mono fun _ k => k.2.symm)).mono ?_
  rintro _ _ ⟨m,_,w,v,wake⟩
  exact ⟨moment_ship pad h m
    (wake h.marked.regular.regular b.marked.regular.regular),w,v⟩

variable [TowKit]

theorem skiff_glide
    (ha : Ship X q a y d c) (hb : Ship X q b z d c)
    (le : ∀ᶠ i in U.f, y i ≤ z i)
    (f : Tape (x.machine m) a b) (gl : f.Glides U) :
    ∃ i, Skiff X q c a b i ∧ mealMap U (x.lamp m) f = i.hom := by
  have ab : Abuts U y z := by
    have h := hb.marked.approaches.tendsto.sub ha.marked.approaches.tendsto
    rwa [sub_self] at h
  have pad := hp.geo.cal.pad
  have n := (TowKit.glide _ _ hp.aboard (moment pad ha (.refl ..))
    (moment pad hb (.refl ..)) ha.white ab le gl).1
  have iso := (Tape.neutral_iff_meal (p := x.lamp m) hp.balance
    (hp.geo.holds ha) (hp.geo.holds hb) f).mp n
  exact ⟨iso.iso,.edge ⟨_,_,ha⟩ ⟨_,_,hb⟩ ⟨⟨_,_,_,_,ha,hb,le⟩,f,rfl⟩,rfl⟩

private theorem skiff_track {l v} {w : I → Qty}
    (tr : Tow.Track U (fun _ => ⊤) (Jetty X q y d c l v) a w b z) :
    ∃ i, Skiff X q c a b i := by
  induction tr with
  | step f ha hb le _ gl =>
    obtain ⟨_,sk,_⟩ := skiff_glide hp ha.1 hb.1 le f gl
    exact ⟨_,sk⟩
  | symm _ ih =>
    obtain ⟨_,sk⟩ := ih
    exact ⟨_,sk.symm⟩
  | trans _ _ i j =>
    obtain ⟨_,r⟩ := i
    obtain ⟨_,s⟩ := j
    exact ⟨_,r.trans s⟩

theorem moored : Moored X := by
  intro _ _ _ _ _ h pc
  obtain ⟨t,f,_,v,_,_,_,tr⟩ := quay hp h pc
  obtain ⟨_,s⟩ := skiff_track hp tr
  exact ⟨t,v,f,_,s.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
