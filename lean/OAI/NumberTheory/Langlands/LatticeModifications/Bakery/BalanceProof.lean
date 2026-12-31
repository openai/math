module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bakery.Balance
public import OAI.NumberTheory.Langlands.Serre.AbelDefs
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Ports.Good.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Equal prices in rescaled fog
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bakery

open PIT Pillar Supply Filter
open scoped Topology ENNReal

section
variable {I : Type} {M : Machine I} (s : Station I) (p : Lamps M) (m : I → Marker)

private abbrev dim (i : I) : Film :=
  { (p i).film with
    factor := (p i).factor / s.unit m i
    pos := div_pos (p i).pos ((s.s i).unit_pos _) }

private lemma rescale (i : I) (X : (p i).C) :
    (dim s p m i).ν X = (p i).ν X / s.unit m i :=
  div_mul_eq_mul_div _ _ _

private abbrev mist := haze s.U (dim s p m)

variable [Serre.Available.{0}]

private lemma ble {X : ∀ i, (p i).C} {R S : ∀ i, Sb (X i)} :
    Ble s p m R S ↔ (mist s p m).fuse.cut R ≤ (mist s p m).fuse.cut S := by
  rw [haze.cut_le, Ble, PIT.Small]
  simp only [rescale]

variable {p} (A : I → Tokens)

private abbrev reader (U V : Plate p) : Ports (dim s p m) :=
  fun i => ⟨_, U.cut i (A i), V.cut i (A i)⟩

private lemma qualify (U V : Plate p) (r : ℝ)
    (i : Annual.Goesν s A m V U) (k : Annual.Goesν s A m (U.push p.τ) V)
    (t : Tendsto (plateQuote s U V A m) s.U.f (𝓝 r)) :
    let a := reader s m A U V
    Ports.Good s.U a ∧
      (mist s p m).ν ((a.hi s.U).defect (a.lo s.U)) = ENNReal.ofReal r := by
  intro a
  have e : (mist s p m).ν ((a.hi s.U).defect (a.lo s.U)) = ENNReal.ofReal r := by
    rw [← a.ν_gapObj]
    symm
    apply Fog.ofReal_eq_ν
    rw [haze.cost_eq]
    simp only [rescale]
    exact t
  refine ⟨⟨(ble ..).mp i, ?_, ne_top_of_le_ne_top ENNReal.ofReal_ne_top e.le⟩, e⟩
  rw [Fog.depth_obj, ← Fuse.cut_push]
  exact (ble ..).mp k

private lemma beam (v : Viewer M) : BeamFog s v where
  epi B n U V X Y c r i j k l t u h g h₀ := by
    obtain ⟨a,e⟩ := qualify s n B U V r i k t
    obtain ⟨b,d⟩ := qualify s n B X Y r j l u
    have R := a.epi_of_match b (fun j => c.acts v j _) (by
        rw [← Fuse.cut_push]; exact (ble ..).mp h)
      (by rw [← Fuse.cut_push]; exact (ble ..).mp g)
      (by rw [← Fuse.cut_pull, ← Fuse.cut_inf]; exact (ble ..).mp h₀)
      (e.trans d.symm)
    rw [← Fuse.cut_push, ← Fuse.cut_sup] at R
    exact (ble ..).mpr R

end

public theorem balance [Serre.Available.{0}] : Balance where
  trans a b := (ble ..).mpr (le_trans ((ble ..).mp a) ((ble ..).mp b))
  fog := beam _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Bakery
