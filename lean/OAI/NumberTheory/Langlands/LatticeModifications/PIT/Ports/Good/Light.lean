module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Equal effective price criterion for a light square
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports.Good

open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} {p : I → Film} {U : UFrame I} {a b : Ports p}

theorem epi_of_match (x : Good U a) (y : Good U b) (f : ∀ i, Mor (a i).X (b i).X)
    (h : ((haze U p).fuse.map f).push (a.hi U) ≤ b.hi U)
    (l : ((haze U p).fuse.map f).push (a.lo U) ≤ b.lo U)
    (m : a.hi U ⊓ ((haze U p).fuse.map f).pull (b.lo U) ≤ a.lo U)
    (e : (haze U p).ν ((a.hi U).defect (a.lo U)) = (haze U p).ν ((b.hi U).defect (b.lo U))) :
    b.hi U ≤ ((haze U p).fuse.map f).push (a.hi U) ⊔ b.lo U := by
  rw [← x.len_pixel, ← y.len_pixel, ENNReal.ofReal_eq_ofReal_iff ((len _).nonneg _)
    ((len _).nonneg _)] at e
  have s := x.square y f h l
  have g : (flash U a b f).Monic := by
    apply (light_sat U p).faithful.of_map_monic
    rw [s.monic_iff, x.sq_hi, x.sq_lo, y.sq_lo, inf_comm]
    exact le_antisymm m (le_inf x.incl (Mor.push_le_iff.mp l))
  apply le_of_eq
  rw [← x.sq_hi, ← y.sq_hi, ← y.sq_lo]
  symm
  apply s.epic_iff.mp
  exact (light_sat U p).exact.map_epic
    ((len_faithful _).epic_of_rk (((len _).rk_monic g).trans e))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports.Good
