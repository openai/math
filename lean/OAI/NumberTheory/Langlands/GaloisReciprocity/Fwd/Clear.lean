module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.Weights
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.PNT.Ideals
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.Chevalley
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-!
# Pure semisimple

Shared in the construction and the character argument.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open FRep Filter
open scoped Topology ComplexConjugate

def timbre (a : ℤ) (v : FinPlace ℚ) : ℝ :=
  (v.q : ℝ) ^ ((a : ℝ) / 2)

lemma timbre_exp (a v) : timbre a v = Real.exp (((a : ℝ) / 2) * Real.log v.q) := by
  rw [timbre, Real.rpow_def_of_pos (by exact_mod_cast v.q_pos), mul_comm]

lemma timbre_pos (a v) : 0 < timbre a v := by rw [timbre_exp]; exact Real.exp_pos _

/-- Arithmetic normalization factor. -/
def pitchWeight (a : ℤ) (v : FinPlace ℚ) : ℂ := (timbre a v : ℂ)⁻¹

lemma pitchWeight_ne (a v) : pitchWeight a v ≠ 0 := inv_ne_zero (by exact_mod_cast (timbre_pos a v).ne')

lemma pitchWeight_add (a b v) : pitchWeight (a + b) v = pitchWeight a v * pitchWeight b v := by
  simp [pitchWeight, timbre_exp, add_div, add_mul, Complex.exp_add, mul_comm]

lemma pitchWeight_neg (a v) : pitchWeight (-a) v = (pitchWeight a v)⁻¹ := by
  simp [pitchWeight, timbre_exp, neg_div, Complex.exp_neg]

@[simp] lemma pitchWeight_zero (v) : pitchWeight 0 v = 1 := by simp [pitchWeight, timbre]

variable {ℓ : ℕ} [Fact ℓ.Prime] {a b : ℤ}
  {ι : QpBar ℓ ≃+* ℂ} {X Y : FRep (QpBar ℓ) (AbsGal ℚ)}

/-- Trace at the indicated arithmetic Frobenius power and weight, normalized for
weight only. We generally use this at good places. -/
def note (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (X : FRep (QpBar ℓ) (AbsGal ℚ)) (v : FinPlace ℚ)
    (j : ℤ) := pitchWeight a v ^ j * ι (X.char (v.aFrob ^ j))

/-- Weight-normalized multiset. -/
def tones (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (X : FRep (QpBar ℓ) (AbsGal ℚ)) (v : FinPlace ℚ) :=
  (X.aFrobRoots v).map fun z ↦ pitchWeight a v * ι z

lemma note_tones (v j) :
    note ι a X v j = ((tones ι a X v).map (· ^ j)).sum := by
  rw [note, ← sum_roots, roots_zpow, map_multiset_sum]
  simp [tones, aFrobRoots, Multiset.map_map, mul_zpow,
    Multiset.sum_map_mul_left]

lemma note_prod (v j) : note ι a (X.prod Y) v j = note ι a X v j + note ι a Y v j := by
  simp [note, mul_add]

lemma note_tensor (v j) :
    note ι (a + b) (X.tensor Y) v j = note ι a X v j * note ι b Y v j := by
  simp [note, pitchWeight_add, mul_zpow]; ring

lemma weight_iff : X.HasWeight ι (-a) ↔ ∀ᶠ v in cofinite, ∀ z ∈ tones ι a X v, ‖z‖ = 1 := by
  rw [hasWeight_iff_arithmetic]
  apply eventually_congr
  refine .of_forall fun v ↦ ?_
  have e (z : ℂ) : ‖pitchWeight a v‖ * ‖z‖ = 1 ↔ ‖z‖ = timbre a v := by
    rw [pitchWeight, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (timbre_pos a v), inv_mul_eq_one₀ (timbre_pos a v).ne']
    exact eq_comm
  simp [tones, e, timbre]

variable [PeriodRings]

/-- Pure semisimple, indexed by arithmetic weight. -/
structure Clear (ι : QpBar ℓ ≃+* ℂ) (a : ℤ) (X : FRep (QpBar ℓ) (AbsGal ℚ)) : Prop where
  geo : X.Geometric
  ss : X.Semisimple
  weight : X.HasWeight ι (-a)

/-- PNT with classical error, natural-number main term. In weight zero we also specify
it: the invariant dimension. -/
class ClearPNT : Prop where
  law {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {a : ℤ} {X : FRep (QpBar ℓ) (AbsGal ℚ)} :
    Clear ι a X → ∃ d : ℕ, (a = 0 → d = homDim 1 X) ∧
      PNT.HasPNT (PNT.ideals ℚ) (note ι a X · 1) (d : ℂ)

namespace Clear

variable (h : Clear ι a X)

include h in
theorem unit : ∀ᶠ v in cofinite, ∀ z ∈ tones ι a X v, ‖z‖ = 1 :=
  weight_iff.mp h.weight

include h in
theorem conjugate :
    ∀ᶠ v in cofinite, note ι (-a) X.dual v 1 = conj (note ι a X v 1) := by
  filter_upwards [h.unit] with v hv
  have e : tones ι (-a) X.dual v = (tones ι a X v).map (·⁻¹) := by
    simp [tones, aFrobRoots, pitchWeight_neg, roots_dual, Multiset.map_map, mul_comm]
  rw [note_tones, note_tones, e, map_multiset_sum]
  simp only [Multiset.map_map]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  change z⁻¹ ^ (1 : ℤ) = conj (z ^ (1 : ℤ))
  rw [zpow_one, zpow_one, Complex.inv_def, Complex.normSq_eq_norm_sq, hv z hz]
  simp

include h in
theorem pnt [ClearPNT] (ha : a = 0) :
    PNT.HasPNT (PNT.ideals ℚ) (note ι a X · 1) (homDim 1 X : ℂ) := by
  obtain ⟨d, eq, P⟩ := ClearPNT.law h
  rwa [← eq ha]

variable [GeoAPI]

theorem one : Clear ι 0 1 :=
  ⟨geometric_one, semisimple_one, hasWeight_one⟩

include h

theorem iso (e : X.Iso Y) : Clear ι a Y :=
  ⟨e.geometric_iff.mp h.geo, e.semisimple.mp h.ss, e.hasWeight_iff.mp h.weight⟩

theorem dual : Clear ι (-a) X.dual :=
  ⟨h.geo.dual, h.ss.dual, by simpa using h.weight.dual⟩

theorem tensor (hy : Clear ι b Y) : Clear ι (a + b) (X.tensor Y) :=
  ⟨h.geo.tensor hy.geo, h.ss.tensor hy.ss, by simpa [add_comm] using h.weight.tensor hy.weight⟩

omit h in
theorem of_prod (h : Clear ι a (X.prod Y)) : Clear ι a X ∧ Clear ι a Y := by
  have g := geometric_prod_iff.mp h.geo
  have s := semisimple_prod.mp h.ss
  have w := hasWeight_prod.mp h.weight
  exact ⟨⟨g.1, s.1, w.1⟩, ⟨g.2, s.2, w.2⟩⟩

theorem induction {P : FRep (QpBar ℓ) (AbsGal ℚ) → Prop}
    (iso : ∀ X Y, X.Iso Y → P X → P Y)
    (zero : P 0)
    (prod : ∀ X Y, Clear ι a X → Clear ι a Y → P X → P Y → P (X.prod Y))
    (simple : ∀ X, Clear ι a X → X.Simple → P X) :
    P X := by
  refine Semisimple.induction (P := fun X ↦ Clear ι a X → P X) h.ss ?_ (fun _ ↦ zero) ?_ h
  · intro X Y e p hy
    exact iso X Y e (p (hy.iso e.symm))
  intro X Y hs _ p hc
  obtain ⟨hx, hy⟩ := hc.of_prod
  exact prod X Y hx hy (simple X hx hs) (p hy)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Clear
