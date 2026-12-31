module

public import OAI.NumberTheory.Langlands.BenchFare
public import OAI.NumberTheory.Langlands.Euler.Determining
public import OAI.NumberTheory.Langlands.IsCharge
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Euler calculus on a benchmark
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open CategoryTheory
open _root_.Filter Topology Euler


variable {ι κ : Type}

/-- Pull a polynomial in labels back along a route (which maps positions,
so conjugate the route by negation). -/
def Route.pull [Finite ι] (p : Route ι κ) :
    MvPolynomial κ ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  Euler.pull (-(p 0)) p.lin

theorem Route.eval_pull [Finite ι] (p : Route ι κ) (z) (q) :
    MvPolynomial.eval (-z) (p.pull q) = MvPolynomial.eval (-(p z)) q := by
  rw [Route.pull, Euler.eval_pull, map_neg, ← neg_add, ← p.formula]

theorem Route.degree_pull [Finite ι] (p : Route ι κ) (q) :
    (p.pull q).totalDegree ≤ q.totalDegree :=
  totalDegree_pull_le ..

variable (L : Lab ι)

theorem determining_tube : Determining L.tube :=
  determining_nhds (L.open_tube.mem_nhds L.base_mem)

theorem determining_neg_tube : Determining {x | -x ∈ L.tube} :=
  determining_nhds ((L.open_tube.preimage continuous_neg).mem_nhds
    (show - -L.base ∈ L.tube by rw [neg_neg]; exact L.base_mem))

theorem ext_on_tube {p q} (e : ∀ z ∈ L.tube, MvPolynomial.eval (-z) p = MvPolynomial.eval (-z) q) :
    p = q :=
  L.determining_neg_tube.ext fun x hx => by simpa using e (-x) hx

theorem determining_qpos :
    Determining {x | ∃ q, L.Pos (qr q) ∧ x = rc (qr q)} := by
  obtain ⟨q,hq⟩ := L.exists_qpos
  refine (determining_image_nhds
    (Complex.ofReal_injective.comp (Rat.cast_injective (α := ℝ)))
    ((L.isOpen.preimage continuous_qr).mem_nhds (x := q) hq)).mono ?_
  rintro _ ⟨x,hx,rfl⟩; exact ⟨x,hx,rfl⟩

namespace Chart.Bench

variable {L} {M : Lab κ} {C D : TriCat} {P : L.Chart C} {Q : M.Chart D} {d e : ℕ}

theorem add (b : P.Bench d) : IsCharge P.χ := by
  intro _ _ _ t
  apply L.ext_on_tube; intro z hz
  rw [map_add, ← b.charge hz, ← b.charge hz, ← b.charge hz]
  exact (P.price z).add t

theorem χ_iso (b : P.Bench d) {X Y} (i : X ≅ Y) : P.χ X = P.χ Y := by
  apply L.ext_on_tube; intro z hz
  rw [← b.fare_Z (L.tube_subset_ctube hz), ← b.fare_Z (L.tube_subset_ctube hz), P.fare_iso z i]

theorem pull_χ [Finite ι] (b : P.Bench d) (c : Q.Bench e)
    {F : C → D} {p : Route ι κ} (hp : p.Safe L M) {r : ℝ}
    (f : ∀ z ∈ L.tube, P.Quotes Q F z (p z) r) (X) :
    p.pull (Q.χ (F X)) = (r:ℂ) • P.χ X := by
  apply L.ext_on_tube; intro z hz
  rw [eval_smul, p.eval_pull, ← b.fare_Z (L.tube_subset_ctube hz),
    ← c.fare_Z (hp.maps_closed (L.tube_subset_ctube hz)), (f z hz).fare, Fare.smul_Z]
  rfl

end Chart.Bench
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
