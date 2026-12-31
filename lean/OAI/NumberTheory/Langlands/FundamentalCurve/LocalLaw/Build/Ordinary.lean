module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.BrokerLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Family.GluePlateau

/-!
# Ordinary laws
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

variable {F : Family D} {E : Edges D I} {z : Vec I}

private theorem glue_long (m : Market F z E) {i : I} {S T : Set I} (d : S ∩ T ⊆ {i})
    {J K : Type} [Fintype J] [Fintype K]
    (p : J → Probe D z) (q : K → Probe D z)
    (hp : ∀ j, (p j).On S) (hq : ∀ k, (q k).On T) (a) :
    let s := fun x => ∑ j, E.read (p j) x
    let t := fun x => ∑ k, E.read (q k) x
    E.mean.expect (fun x => put a (s x-t x)) =
      E.mean.expect (fun x => E.mean.expect (fun y => put a (s x-t y))) := by
  intro s t
  obtain ⟨W,-,w,l⟩ := stretch z i
  have l' : Long (Vec.ultra I) W z i := ⟨fun _ => (l.fringe _).comp wide⟩
  obtain ⟨C,r⟩ := m.displays (F.listing W z _ (w.comp wide))
  have pass {J : Type} [Fintype J] {S} (p : J → Probe D z) (h : ∀ j, (p j).On S) :
      ∃ b cuts, Family.On cuts S ∧ ∀ a, b ≤ a →
        Family.OpenWord C a cuts (fun x => ∑ j, E.read (p j) x) := by
    let l := Finset.univ.toList.map (tag ∘ p)
    have read := Reads.law r l (by
      intro _ k; obtain ⟨j,-,rfl⟩ := List.mem_map.mp k; exact fit_tag (p j))
    have e : (l.map (value z E)).sum = fun x => ∑ j, E.read (p j) x := by
      ext; simp [l,Function.comp_def,read_tag]
    rw [e] at read
    obtain ⟨b,hb⟩ := (isCompact_range read.continuous).bddAbove
    refine ⟨b,l,?_, fun _ k => ⟨read,fun x => (hb (mem_range_self x)).trans k⟩⟩
    intro _ k; obtain ⟨j,-,rfl⟩ := List.mem_map.mp k
    exact ⟨(h j).1,(h j).2,(p j).distinct⟩
  obtain ⟨b,_,k,h⟩ := pass p hp
  obtain ⟨c,_,e,g⟩ := pass q hq
  obtain ⟨u,v⟩ := max_le_iff.mp (le_max_right (0:ℝ) (max b c))
  exact Family.word_glue (h _ u) (g _ v) (le_max_left ..) l' d k e a

theorem Market.glue (m : Market F z E) : E.Glue z := by
  intro S T d J K _ _ p q hp hq a
  cases isEmpty_or_nonempty I with
  | inl h =>
    have : IsEmpty J := ⟨fun j => isEmptyElim (p j).i⟩
    have : IsEmpty K := ⟨fun j => isEmptyElim (q j).i⟩
    simp
  | inr h =>
    obtain ⟨i,k⟩ : ∃ i, S ∩ T ⊆ {i} := by
      rcases (S ∩ T).eq_empty_or_nonempty with e | ⟨i,k⟩
      · exact ⟨h.some, by simp [e]⟩
      exact ⟨i,fun _ g => d g k⟩
    exact glue_long m k p q hp hq a

theorem Broker.ordinary_full {B : Experiments D} (h : Broker F B) :
    B.Ordinary := h.ordinary (fun z => (h z).glue)

/-- The ordinary and contact part of the canonical-law construction. -/
theorem Family.ordinary (F : Family D) :
    ∃ B : Experiments D,
      (∀ {I : Type} [Fintype I] (z : Vec I), Canonical F z (B.atPrice z)) ∧
      B.Ordinary ∧ B.Contact := by
  obtain ⟨_,h⟩ := F.broker
  exact ⟨_,fun z => (h z).canonical,h.ordinary_full,h.contact⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
