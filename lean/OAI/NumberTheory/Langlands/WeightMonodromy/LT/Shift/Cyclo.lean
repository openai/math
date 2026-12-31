module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Second
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.DegreeOne

/-!
# Cyclotomic frame and staff
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open ArithmeticGeometry.Langlands

open _root_.NumberField _root_.Filter
variable {p : ℕ} [Fact p.Prime]
  {f : AbsGal ℚ → QpBar p} {ι : AlgClosure ℚ →+* QpBar p} {E : LField}

theorem second (d : Desk f ι E) : Nonempty (Second d) := by
  let a := algebraMap ℚ_[p] (QpBar p)
  let χ := cycloQ ℚ p
  have ac : Continuous a := continuous_algebraMap _ _
  have mem (z : ℤ_[p]) : a z ∈ Set.range d.j := by
    have c : Continuous (fun z : ℤ_[p] => (z : ℚ_[p])) := continuous_subtype_val
    refine PadicInt.denseRange_natCast.induction_on z
      (d.iso.isClosedEmbedding.isClosed_range.preimage (ac.comp c)) ?_
    exact fun n => ⟨n, by simp⟩
  choose u eq using fun g => (show a (χ g) ∈ Set.range d.j from mem _)
  have ne : ∀ᶠ q : FinPlace ℚ in cofinite, (resChar q.Comp).val ≠ p := by
    filter_upwards [FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop p)]
      with q hq
    rw [q.resChar_comp, ← q.q_rat]
    exact hq.ne'
  have frob (q : FinPlace ℚ) (h : (resChar q.Comp).val ≠ p) :
      cycloQ ℚ p q.aFrob = q.q := by
    rw [FinPlace.aFrob, cycloQ_galMap, cycloQ_aFrob h, FinPlace.resCard_comp q]
  refine ⟨{
    u := ⟨⟨u, d.j.injective (by simp [eq])⟩,
      fun g h => d.j.injective (by simp [eq])⟩
    norm := ?_
    eq := ?_
    continuous := ?_
    quiet := ?_
    frob := ne.mono fun q h => d.j.injective (by change d.j (u _) = _; rw [eq, frob _ h]; simp)
    sep := ?_
  }⟩
  · intro g
    change ‖u g‖ = 1
    rw [← d.iso.norm_map_of_map_zero (map_zero _), eq, norm_algebraMap']
    exact PadicInt.isUnit_iff.mp (cyclo ℚ p g).isUnit
  · intro g j
    change d.j (u g ^ j) = _
    rw [map_pow, eq, cycloPowOver_apply', zpow_natCast]
  · refine d.iso.isEmbedding.continuous_iff.mpr ?_
    change Continuous (d.j ∘ u)
    rw [show d.j ∘ u = a ∘ χ from funext eq]
    exact ac.comp χ.continuous
  · exact ne.mono fun q h i hi => d.j.injective (by
      change d.j (u _) = _
      rw [eq, cycloQ_galMap, cycloQ_inertia h hi, map_one, map_one])
  · obtain ⟨q, h⟩ := ne.exists
    have hq : 1 < q.q := q.q_rat ▸ q.p.property.one_lt
    refine ⟨q.aFrob, fun i j e => (pow_right_strictMono₀ hq).injective ?_⟩
    simp only [cycloPowOver_apply', frob q h, map_natCast, zpow_natCast] at e
    exact_mod_cast e

public theorem staffing (rd : CP.LinearRD) : Staffing := by
  intro _ _ _ _ _ d y hf hc data
  exact (second d).elim fun s => s.staff rd hf hc y data

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
