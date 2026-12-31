module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Quotes
public import OAI.NumberTheory.Langlands.Euler.Core
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute

/-!
# Entry through faces: admissibility by lifting fares (API)

Paper 5 `entry`. `P.Admits p` means a position in the tube,
hitting possibly a face of `P`'s lab, can be lifted inside the tube
with equal fares. `P.Nominal f` means evaluation kills the kernel
of a linear polarization map. Geometric inputs to entry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab


variable {ι κ ν : Type} {L : Lab ι} {M : Lab κ} {C D : TriCat}

namespace Chart

/-- Quiet direction (`χ` does not vary along it). -/
def Quiet [Finite ι] (P : L.Chart C) (v : ι → ℂ) : Prop :=
  ∀ X, Euler.diff (Euler.dir v) (P.χ X) = 0

abbrev Silent [Finite ι] (P : L.Chart C) (v : ι → ℝ) := P.Quiet (rc v)

/-- Factors through polarization. -/
def Nominal [Finite ι] (P : L.Chart C) (f : (ι → ℝ) →ₗ[ℝ] (ν → ℝ)) : Prop :=
  ∀ ⦃v⦄, f v = 0 → P.Silent v

/-- Position in the open tube realizing the same fare (for all objects). -/
structure Redeems (Q : M.Chart D) (y w : κ → ℂ) : Prop where
  mem : w ∈ M.tube
  fare : Q.fare y = Q.fare w

def redeem (Q : M.Chart D) (y : κ → ℂ) : κ → ℂ :=
  open Classical in
  if h : ∃ w, Q.Redeems y w then h.choose else M.base

/-- At every point on the route (possibly only in closed tube),
admit the fare by redemption at an open price. -/
structure Admits (Q : M.Chart D) (L : Lab ι) (p : Route ι κ) : Prop where
  safe : p.Safe L M
  exists_redeems {z} : z ∈ L.tube → ∃ w, Q.Redeems (p z) w

variable {P : L.Chart C} {Q : M.Chart D} {p : Route ι κ} {z : ι → ℂ} {y w : κ → ℂ}
   {r : ℝ} {F : C → D}

theorem Redeems.self (hw : w ∈ M.tube) : Q.Redeems w w := ⟨hw,rfl⟩

theorem Redeems.quotes (h : Q.Redeems y w) :
    P.Quotes Q F z y r ↔ P.Quotes Q F z w r :=
  ⟨fun a => ⟨a.pos, h.fare ▸ a.fare⟩,
    fun a => ⟨a.pos, h.fare.symm ▸ a.fare⟩⟩

theorem Redeems.of_quotes {z' : ι → ℂ} (h : Q.Redeems y w)
    (hz : P.Quotes Q F z y r) (hz' : P.Quotes Q F z' w r)
    (hm : z' ∈ L.tube) : P.Redeems z z' := by
  refine ⟨hm, funext fun X => ?_⟩
  rw [← inv_smul_smul₀ hz.pos.ne' (P.fare z X), ← hz.fare, h.fare,
    hz'.fare, inv_smul_smul₀ hz.pos.ne']

theorem Admits.spec (h : Q.Admits L p) (hz : z ∈ L.tube) :
    Q.Redeems (p z) (Q.redeem (p z)) := by
  rw [redeem, dite_eq_left (h.exists_redeems hz)]
  exact (h.exists_redeems hz).choose_spec

theorem redeem_mem (Q : M.Chart D) (w) : Q.redeem w ∈ M.tube := by
  unfold redeem; split
  · rename_i h; exact h.choose_spec.mem
  · exact M.base_mem

theorem admits (Q : M.Chart D) (h : p.Enters L M) : Q.Admits L p :=
  ⟨h.toSafe, fun hz => ⟨_, .self (h.maps hz)⟩⟩

theorem Admits.pre {s : Route ν ι} {N : Lab ν} (h : Q.Admits L p)
    (e : s.Enters N L) : Q.Admits N (p.comp s) :=
  ⟨h.safe.comp e.toSafe, fun hz => h.exists_redeems (e.maps hz)⟩

theorem Admits.pull {E : TriCat} {R : M.Chart E} {G : E → D}
    (h : Q.Admits L p) (g : ∀ w ∈ M.ctube, R.Quotes Q G w w r) :
    R.Admits L p where
  safe := h.safe
  exists_redeems hz := by
    obtain ⟨w,hf⟩ := h.exists_redeems hz
    exact ⟨w, hf.of_quotes (g _ (h.safe.maps_closed (L.tube_subset_ctube hz)))
      (g _ (M.tube_subset_ctube hf.mem)) hf.mem⟩

end Chart
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
