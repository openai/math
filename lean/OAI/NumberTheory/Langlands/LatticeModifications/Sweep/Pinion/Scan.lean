module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pull
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.Mass

/-!
# Scan-to-cover implication
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

namespace Pinion

variable {X Y : Dial} {P : Pinion X Y}
    {T U : X.C.Obj ⥤ X.C.Obj} {β : T ⟶ U} {r : ℝ}

/-- Scanning by post-factorization after a scaling display into Y.
Post-factorization here means the pinion ray is formed by ending
with β. -/
lemma scans_of_factor {f : X.C ⟶ Y.C} (h : X.Shows Y f r)
    (fac : ∀ v, ∃ (i : P.tgt v ≅ f.obj (U.obj v))
      (g : P.src.obj v ⟶ f.obj (T.obj v)),
      P.ray v ≫ i.hom = g ≫ f.h.map (β.app v)) :
    P.Scans β r := by
  intro z p v
  obtain ⟨i,g,e⟩ := fac v
  have fac' : P.ray v = (g ≫ f.h.map (β.app v)) ≫ i.inv := by rw [← e]; simp
  rw [← miss_shows (h z), miss, miss, (Y.price z).r_iso p i]
  apply sub_le_sub le_rfl
  rw [fac']
  exact ((Y.price z).rk_comp_le_left ..).trans ((Y.price z).rk_comp_le_right ..)


lemma Scans.covers [PricingAPI] [Price.Brody] [VerticalAPI]
    {d : ℕ} (z : ℍ) (t : ℝ)
    {s : Sonar d Y} {m a b}
    (scan : P.Scans β r) (h : s.TruePrice) (ok : P.Valid m a b) :
    (P.gate z).Covers β t r (mast d z t) := by
  intro w ht hw v p
  refine (scan w p v).trans (le_trans ?_ (h.mast_bound z ht hw (P.cone.obj v)))
  obtain ⟨_,tri⟩ := ok.triangle v
  rw [miss, ← (Y.price w).rk_add p tri, add_sub_cancel_left]
  exact ((Y.price w).rk_le_target ..).trans ((Y.price w).r_le_mass ..)

end Pinion

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
