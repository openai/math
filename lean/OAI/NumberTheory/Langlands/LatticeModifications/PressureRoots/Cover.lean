module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Domain
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid
import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Snap
import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Fit

/-!
# Tiers reframed onto finitely many strict anchors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots

open Topology.Langlands

open FieldSetup Plaque MGL Filter Set
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type}

attribute [local instance] actionReanchor

open _root_.MeasureTheory

private lemma edgeJordan {H : Type} [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure H} (s : Jordan μ) : IsJordan μ (closure (s : Set H)) :=
  ⟨⟨isClosed_closure.measurableSet,
    measure_mono_null frontier_closure_subset s.property.null⟩,
    by rw [closure_closure]; exact s.property.compact⟩

private lemma cards (x : Album l) :
    ∃ t : Finset l.geometry.Foot,
      (∀ f ∈ t, IsClosed (f.mask : Set (Offset S.n F))) ∧
      (∀ f ∈ t, ∃ K, IsCO K ∧ f.Reads K) ∧
      x.pictures ⊆ ⋃ f ∈ t, f.trace := by
  classical
  let widen (f : l.geometry.Foot) : l.geometry.Foot := ⟨f.base, ⟨_,edgeJordan f.mask⟩⟩
  refine ⟨x.cards.image widen, ?_, ?_, iUnion₂_subset ?_⟩
  · intro f hf
    obtain ⟨g,-,rfl⟩ := Finset.mem_image.mp hf
    exact isClosed_closure
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    refine ⟨_,x.level,?_⟩
    change InjOn _ (closure (closure _) ×ˢ _)
    rw [closure_closure]
    exact x.reads g hg
  · exact fun f hf => subset_iUnion₂ (s := fun g _ => g.trace) _ (Finset.mem_image_of_mem widen hf)

open Tags.String

private lemma centers (q : l.Quake) (m : ℕ) (d : ℝ) (u : Set Bool) :
    ∃ t : Finset q.Pair, ∀ x : q.Pair, (∀ s : u, (x.string s).Anchored d m) →
      ∃ y ∈ t, ∀ s : u, Synch d (y.string s) (x.string s) := by
  choose f _ hf using fun s : u => anchor_net (fun x : q.Pair => x.string s) d m
  let R (i : ∀ s : u, f s) (x : q.Pair) :=
    ∀ s : u, Synch d (x.string s) ((i s).val.string s)
  let B := {i // ∃ x, R i x}
  choose g hg using fun i : B => i.property
  refine ⟨(finite_range g).toFinset, fun x hx => ?_⟩
  choose b hb hb' using fun s => hf s x (hx s)
  let i : B := ⟨fun s => ⟨b s, hb s⟩, x, hb'⟩
  exact ⟨g i, (finite_range g).mem_toFinset.mpr ⟨_,rfl⟩, fun s => (hg i s).trans (hb' s).symm⟩

private lemma pictured
    (b : Bank) (r : Station I l y) (A : Badges) (m : ℕ) (x : Album l) :
    ∃ t : Finset (MSAnchor b r.v0 A), (∀ a ∈ t, a.Tight) ∧
      ∀ u ∈ b.tier r A m, (∀ z, (u.2.pair z).label ∈ x.pictures) →
        ∀ v : r.v0.Pose A.slots,
          (∀ z s, Synch ((m:ℝ)+1)⁻¹ ((v.pair z).string s) ((u.2.pair z).string s)) →
          u ∈ regions r t := by
  let d := ((m:ℝ)+1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  choose C hC using fun (z : A.slots) side => centers (r.v0.quake z) m d side
  obtain ⟨t,closed,reads,h⟩ := cards x
  let M := ∀ z : A.slots, (Σ side : {s // b.Uses z s}, ↥(C z side.1)) × ↥t
  let a (w : M) : MSAnchor b r.v0 A :=
    { side z := (w z).1.1.1
      uses z := (w z).1.1.2
      foot z := (w z).2
      closed z := closed _ (w z).2.2
      chart z := reads _ (w z).2.2
      center z s := (w z).1.2.val.string s
      depth _ _ _ := d
      native _ _ := Profile.Native.const (by exact_mod_cast p.2.one_lt.le) hd }
  have ha := finite_range a
  refine ⟨ha.toFinset, ?_, ?_⟩
  · intro a' ha'
    obtain ⟨w,rfl⟩ := ha.mem_toFinset.mp ha'
    exact ⟨⟨_,hd,fun _ _ _ => rfl⟩, fun z => ⟨_,fun _ => rfl⟩⟩
  · intro u hu hp v hv
    choose f hf hf' using fun z => mem_iUnion₂.mp (h (hp z))
    choose side uses hh using fun z => (b.sideCount_iff_uses _ _).mp (hu.2 z)
    choose g hg hg' using fun z => hC z (side z) (v.pair z)
      (fun s => (hv z s).anchor_iff.mpr (hh z s))
    let w : M := fun z => ⟨⟨⟨_,uses z⟩, _,hg z⟩, _,hf z⟩
    exact mem_iUnion₂.mpr ⟨a w, ha.mem_toFinset.mpr ⟨_,rfl⟩, hu.1.inside, hf',
      fun z s => (hg' z s).trans (hv z s)⟩

theorem reanchors (ok : l.geometry.OK) (post : Postcards l)
    (b : Bank) (r : Station I l y) (A : Badges) (q : Filter I)
    (lim : ∀ U : UFrame I, U.f ≤ q → Venue.Limit U A.slots r.v r.v0)
    (leg : ∀ z ∈ A.slots, (r.v0.quake z).Legal) :
    Reanchors b r A q := by
  refine ⟨fits_regions ok r, fun n => ?_⟩
  obtain ⟨x,m,-,hx⟩ := post n
  obtain ⟨t,ht,ht'⟩ := pictured b r A m x
  refine ⟨t, ht, mem_iff_ultrafilter.mpr fun U le => ?_⟩
  refine (Campaign.image_limit (lim ⟨U⟩ le) leg ((m:ℝ)+1)⁻¹).mono ?_
  intro i hi v hv
  obtain ⟨u,frame,hp,hu⟩ := hx b r A i v hv
  obtain ⟨_,hg⟩ := hi u
  exact ⟨u, frame, ht' ⟨i,u⟩ hu hp _ hg⟩

theorem reanchors_valid (ok : l.geometry.OK) (post : Postcards l)
    (b : Bank) {r : Station I l y} {A : Badges} {U : UFrame I} (v : r.Valid U A) :
    Reanchors b r A U.f :=
  reanchors ok post _ _ _ _ (fun _ le z hz i d => le (v.v z hz i d)) v.legal

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
