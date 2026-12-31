module

public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Show.Welcome
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet
import OAI.NumberTheory.Langlands.LatticeModifications.Theme.Raise
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Equivalence on a face

Age version of P5 `face:entry`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Emission.Years

open _root_.CategoryTheory DG Supply Lab

variable [Serre.Available.{0}]
variable {I ν : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
variable {U : UFrame I} (x : Years K T)

structure EquivalenceOnFace (F G : Face) (m : T.Records)
    (f : (G → ℝ) →ₗ[ℝ] (ν → ℝ)) : Prop where
  admission : (x.stage U).Admission .direct F m G m 1
  gen : Nonempty (((x.scene U F m).gen .direct).post (x.next U .direct F m G m).h ≅
    ((x.scene U G m).gen .direct).pre (admission.includes.seeds F.plainHead.eff))
  iso : IsIso (x.next U .direct F m G m)
  shows ⦃z w⦄ : z ∈ F.cone.tube → w ∈ G.cone.tube →
    f (re (F.route G z)) = f (re w) → f (im (F.route G z)) = f (im w) →
    (x.next U .direct F m G m).Shows
      ((x.venue U .direct F m).P.price z)
      ((x.venue U .direct G m).P.price w) 1

variable {x} {p : x.Buttons} {s : ℕ → ℕ} {d : Deck U}
  {F G : Face} {m : T.Records}

theorem entry_equivalence [DayLaw] [DayPlusLaw] [BookLaw] [SealLaw]
    (a : x.Age U p s d F m) (b : x.Age U p s d G m)
    (sub : F ⊆ G) (slots : F.slots = G.slots)
    {f : (G → ℝ) →ₗ[ℝ] (ν → ℝ)}
    (factors : (x.venue U .direct G m).P.Nominal f)
    (inside : ∃ y v, G.cone.Pos v ∧ f ((F.route G).vec y) = f v) :
    x.EquivalenceOnFace (U := U) F G m f := by
  obtain ⟨_,_,pos,e⟩ := inside
  have t := a.sale .direct b (.self m sub slots)
  have ha := t.source.staffed.bench
  have hb := t.target.staffed.bench
  have h : (x.stage U).Admission .direct F m G m 1 :=
    ⟨t,factors.admits hb (F.safe_route G) pos e⟩
  refine ⟨h,h.gen,a.enter_iso b sub slots h.admits,?_⟩
  intro z w hz hw r i
  apply h.points.toPassport.shows ha hb hz
  refine Chart.Quiet.redeems ?_ hb ((F.safe_route G).maps_closed
    (F.cone.tube_subset_ctube hz)) hw
  rw [← rc_add_ic (w - _)]
  exact Chart.Quiet.add (factors (by simp [r]))
    (Chart.Quiet.ic_of_silent (factors (by simp [i])))

end Emission.Years

end OAI.NumberTheory.Langlands.LatticeModifications
