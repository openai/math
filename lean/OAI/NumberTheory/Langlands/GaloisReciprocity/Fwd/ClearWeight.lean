module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple

/-! Weight interface and Tate invariance. -/

public noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open Filter FRep WeightMonodromy

variable {ℓ : ℕ} [Fact ℓ.Prime]
  {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)}

lemma pitchWeight_tate (a t : ℤ) (v) :
    pitchWeight (a + 2 * t) v * (v.q : ℂ) ^ t = pitchWeight a v := by
  have le : (2 * (t : ℝ)) / 2 = t := by ring
  have ne : (v.q : ℂ) ^ t ≠ 0 := zpow_ne_zero _ (by exact_mod_cast v.q_pos.ne')
  have eq : pitchWeight (2 * t) v = ((v.q : ℂ) ^ t)⁻¹ := by
    simp [pitchWeight, timbre, le]
  rw [pitchWeight_add, eq, mul_assoc, inv_mul_cancel₀ ne, mul_one]

lemma note_tate (t : ℤ) (v : FinPlace ℚ) (hv : v.p.val ≠ ℓ) (j : ℤ) :
    note ι (a + 2 * t) (X.tate t) v j = note ι a X v j := by
  rw [note, note, ← pitchWeight_tate a t]
  simp [tate, char_twist, cycloPow, v.cycloPowOver_aFrob hv, mul_zpow, mul_assoc]

variable [PeriodRings] [GoodPrimeTheorem]

lemma Clear.arithWeight_eq (h : Clear ι a X) (hs : X.Simple) :
    X.arithWeight = a := by
  obtain ⟨v, h₁, h₂⟩ := ((hasWeight_iff_arithmetic.mp h.weight).and
    (GoodPrimeTheorem.simple h.geo hs).weight).exists
  obtain ⟨x, hx⟩ : ∃ x, x ∈ X.aFrobRoots v := by
    rw [← Multiset.card_pos_iff_exists_mem]
    simpa [aFrobRoots] using hs.dim_pos
  have eq := ((h₂ x hx).map ι).norm
  rw [h₁ x hx] at eq
  have hv : 1 < (v.q : ℝ) := by exact_mod_cast v.one_lt_q
  have t := (Real.strictMono_rpow_of_base_gt_one hv).injective eq
  push_cast at t
  have : (X.arithWeight : ℝ) = a := by linarith
  exact_mod_cast this

lemma Clear.of_simple (hg : X.Geometric) (hs : X.Simple) (hw : X.arithWeight = a) :
    Clear ι a X := by
  refine ⟨hg, hs.semisimple, hasWeight_iff_arithmetic.mpr ?_⟩
  filter_upwards [(GoodPrimeTheorem.simple hg hs).weight] with v hv x hx
  simpa [hw] using ((hv x hx).map ι).norm

lemma Clear.for_simple (hg : X.Geometric) (hs : X.Simple) : ∃ a, Clear ι a X := by
  obtain ⟨a, r⟩ := (GoodPrimeTheorem.simple hg hs).weight_int
  exact ⟨a, of_simple hg hs r⟩

lemma Clear.tate [GeoAPI] (h : Clear ι a X) (hs : X.Simple) (t : ℤ) :
    Clear ι (a + 2 * t) (X.tate t) :=
  .of_simple (h.geo.tate t) (hs.twist _)
    (by simp [h.geo.arithWeight_tate hs.dim_pos.ne', h.arithWeight_eq hs])

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
