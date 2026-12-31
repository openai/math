module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.PoolLeg.LiftRows
import OAI.NumberTheory.Langlands.LatticeModifications.Part
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay

/-! # Lift an entire functor by lifting its rows on dense generators -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense

open _root_.CategoryTheory DG Lab _root_.Filter Venue
open Catalog (family)

variable {ι κ I : Type} {L : Lab ι} {M : Lab κ} {U : UFrame I}
    {A : Scene M} {m : Seal.Mode} {G : Graph} {k : G.Map A.seed}
    {V W : I → Venue L} {g : ∀ i, (V i).C ⟶ (W i).C}
    {H : I → Graph} {s : ∀ i, G.Dap (H i)}
    {f : (A.sec m).C ⟶ (mix U W).C} {y : ∀ i, (H i).Rep (V i).C.Obj}

private theorem section_exists {w : (ι → ℂ) → (κ → ℂ)}
    (onto : ∀ ⦃z⦄, z ∈ M.tube → ∃ x ∈ L.tube, w x = z) :
    ∃ t : (κ → ℂ) → (ι → ℂ), ∀ z, z ∈ M.tube → t z ∈ L.tube ∧ w (t z) = z := by
  choose! t ht using onto
  exact ⟨t,ht⟩

variable [BookLaw] [Price.InitialAPI] [SealLaw]

/-- Lift a map on sections issued from row samples. -/
theorem lift_samples
    (d : A.Dense m k) (a : A.Ready) (h : Graph.Dap.Total U.f s)
    (p : PoolLeg U V W (.id ι) g 1)
    (b : (family U W).Samples s ((A.gen m).pre k) (fun i => (y i).post (g i).h) f)
    {w : (ι → ℂ) → (κ → ℂ)}
    (onto : ∀ ⦃z⦄, z ∈ M.tube → ∃ x ∈ L.tube, w x = z)
    {r : ℝ} (u : ∀ ⦃x⦄, x ∈ L.tube →
      f.Shows ((A.sec m).P.price (w x)) ((mix U W).P.price x) r) :
    ∃ q, (family U V).Samples s ((A.gen m).pre k) y q ∧ q ≫ mixMap U V W g = f ∧
      ∀ ⦃x⦄, x ∈ L.tube → q.Shows ((A.sec m).P.price (w x)) ((mix U V).P.price x) r := by
  obtain ⟨c,b',i⟩ := p.lift_issues (b.issues.change
    (Catalog.lenient p.target.stock.inPrint.valid) (h.fill_post y _).symm)
  obtain ⟨t,o⟩ := section_exists onto
  have z := p.leg.shows p.source.mix p.target.mix
  obtain ⟨e,v⟩ := d.lift a (g := c) (r := r)
    (fun _ hx => m.complete (p.source.stock.inPrint.complete (o _ hx).1))
    (fun _ hx => m.complete (p.target.stock.inPrint.complete (o _ hx).1))
    (fun _ hx => z (o _ hx).1)
    ⟨fun y hy => by simpa only [mul_one,(o y hy).2] using u (o y hy).1, i⟩
  refine ⟨_, b'.iso (fun _ => ⟨.refl _⟩) ⟨e.2.some.symm⟩,v, fun x hx => ?_⟩
  apply DMap.shows_of_trans (z hx)
  rw [v,mul_one]
  exact u hx

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Dense
