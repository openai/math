module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Licensed
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Funds
public import OAI.NumberTheory.Langlands.Price.InitialAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.BenchFare

/-!
# Widening a bound
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

variable {ι κ : Type} {L : Lab ι} {M : Lab κ} {V : Venue M}
    {q : V.C.Obj → ℂ} {k : ℝ} {d : ℕ}
    {z w : κ → ℂ}

theorem Funds.mono (h : V.Funds z k q) (v : V.P.Bench d) (hz : z ∈ M.ctube)
    {t} (ht : k ≤ t) : V.Funds z t q :=
  fun X => (h X).trans (mul_le_mul_of_nonneg_right ht (v.fare_basic hz X).nonneg)

variable [Price.InitialAPI]

theorem Funds.cost (h : V.Funds w k q) (v : V.P.Bench d)
    (hz : z ∈ M.ctube) (hw : w ∈ M.ctube)
    {s : ℝ} (hs : 0 ≤ s) (b : M.FitsC (w-z) (s • im z)) (hk : 0 ≤ k) :
    V.Funds z (k * Real.exp (6*d*(1+s))) q := by
  intro X
  rw [mul_assoc]
  exact (h X).trans (mul_le_mul_of_nonneg_left (v.fare_cost hz hw hs b X) hk)

theorem Through.widen (h : V.Through w q) (v : V.P.Bench d)
    (hz : z ∈ M.ctube) (hw : w ∈ M.ctube)
    {s : ℝ} (hs : 0 ≤ s) (b : M.FitsC (w-z) (s • im z)) :
    V.Through z q := by
  obtain ⟨k,g⟩ := h.bound
  exact ⟨h.isCharge, _, (g.mono v hw (le_max_left k 0)).cost v hz hw hs b (le_max_right _ _)⟩

variable {p : Route ι κ} {x y : ι → ℂ}

theorem Through.inland (h : V.Through (p x) q) (v : V.License L p)
    (hx : x ∈ L.ctube) (hy : y ∈ L.tube) :
    V.Through (p y) q := by
  obtain ⟨s,hs,b⟩ := (mem_tube.mp hy).exists_fitsC (x-y)
  apply h.widen v.bench (v.safe.maps_closed (L.tube_subset_ctube hy))
    (v.safe.maps_closed hx) hs.le
  rw [← p.lin_sub]
  exact v.safe.fitsC_im b hs.le

theorem Through.at_base (h : V.Through (p x) q) (v : V.License L p)
    (hx : x ∈ L.ctube) : V.Through (p L.base) q :=
  h.inland v hx L.base_mem

end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
