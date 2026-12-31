module

public import OAI.NumberTheory.Langlands.RowsNormalize
public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.FRep.Test
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.FRep.PiCopies
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-!
# Realization for a semisimple character

Place a continuous semisimple representation in normalized rows over left
translations. Laws include kernel and spectral implications. For virtual
characters the `Rows.For` API gives weighted ranks.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open Polynomial Filter

namespace FRep

variable {K : Type} [Field K] {G : Type} [Group G] {ι : Type} [Fintype ι]

theorem testRank_X_sub_one_eq_zero (V : FRep K G) (g) :
    V.testRank g (X - 1) = 0 ↔ V.ρ g = 1 := by
  rw [testRank_eq_zero, map_sub, aeval_X, map_one, sub_eq_zero]

theorem isRoot_of_testRank_eq_zero {V : FRep K G} {g x} (hx : x ∈ V.roots g)
    {p} (hp : V.testRank g p = 0) : p.IsRoot x := by
  have hm : (minpoly K (V.ρ g)).IsRoot x := by
    rw [← Module.End.hasEigenvalue_iff_isRoot, Module.End.hasEigenvalue_iff_isRoot_charpoly]
    exact Polynomial.isRoot_of_mem_roots hx
  obtain ⟨q, rfl⟩ := minpoly.dvd K _ ((testRank_eq_zero ..).mp hp)
  rw [IsRoot, eval_mul, hm, zero_mul]

theorem testRank_copies_sum_zero {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (V : ι → FRep K G) (g p) :
    ∑ i, d i * (V i).testRank g p = 0 ↔ ∀ i, (V i).testRank g p = 0 := by
  simp [(hd _).ne']

end FRep

namespace WeightMonodromy.Rows

open ArithmeticGeometry.Langlands

variable {I : Type} [Fintype I]

section

variable {G : Type} [Group G] [TopologicalSpace G]
  {K k : Type} [NormedField K] [Field k] {R : Rows G K} {c : Chorus k G I}
  {j : K →+* k} {γ : k}

theorem For.testRank (h : R.For c j γ) (g : G) (p) :
    R.rep.testRank g p = ∑ i, (c.V i).dim * (c.V i).testRank g (p.map j) := by
  rw [← FRep.testRank_map _ _ _ j, h.iso.testRank, Chorus.translations,
    FRep.testRank_pi]
  simp_rw [FRep.testRank_copies]

theorem For.testRank_eq_zero (h : R.For c j γ) (hc : c.Full) (g : G) (p) :
    R.rep.testRank g p = 0 ↔ ∀ i, (c.V i).testRank g (p.map j) = 0 := by
  rw [h.testRank, FRep.testRank_copies_sum_zero hc.dim_pos]

theorem For.act_eq_one (h : R.For c j γ) (hc : c.Full) (g : G) :
    R.rep.ρ g = 1 ↔ ∀ i, (c.V i).ρ g = 1 := by
  rw [← FRep.testRank_X_sub_one_eq_zero, h.testRank_eq_zero hc]
  simp [FRep.testRank_X_sub_one_eq_zero]

end

variable {F : Type} [Field F] [NumberField F]

theorem For.unramifiedAt {K k : Type} [NormedField K] [Field k]
    {R : Rows (AbsGal F) K} {c : Chorus k (AbsGal F) I}
    {j : K →+* k} {γ : k}
    (h : R.For c j γ) (hc : c.Full) (v : FinPlace F) :
    R.rep.UnramifiedAt v ↔ ∀ i, (c.V i).UnramifiedAt v :=
  ⟨fun hv i g hg => (h.act_eq_one hc (v.loc.galMap g)).mp (hv g hg) i,
    fun hv g hg => (h.act_eq_one hc _).mpr (fun i => hv i g hg)⟩

variable {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E] {v : FinPlace E}

/-- Realization data to pass from powered rows back to the input representation. -/
structure Realizes (R : Rows (AbsGal F) v.Comp) (V : FRep (QpBar p) (AbsGal F))
    (τ : PEmbedding p v.Comp) (γ : E) : Prop where
  nonzero : γ ≠ 0
  away : IntegralAway {v} γ
  coeff (g) : τ.val (R.coeff g) = pEmbeddingRes ⟨v, τ⟩ γ * V.char g
  test (g a) : R.rep.testRank g a = 0 ↔ V.testRank g (a.map τ.val) = 0

variable {R : Rows (AbsGal F) v.Comp} {V : FRep (QpBar p) (AbsGal F)}
  {τ : PEmbedding p v.Comp} {γ : E}

namespace Realizes

variable (h : R.Realizes V τ γ)
include h

omit [NumberField F] in
theorem act_eq_one (g) : R.rep.ρ g = 1 ↔ V.ρ g = 1 := by
  rw [← FRep.testRank_X_sub_one_eq_zero, h.test]
  simp [FRep.testRank_X_sub_one_eq_zero]

theorem unramified {u} (hu : V.UnramifiedAt u) : R.rep.UnramifiedAt u :=
  fun g hg => (h.act_eq_one _).mpr (hu g hg)

theorem finitelyRamified (hf : V.FinitelyRamified) : R.rep.FinitelyRamified :=
  hf.mono (fun _ => h.unramified)

omit [NumberField F]
theorem root {g x} (hx : x ∈ V.roots g) :
    ((minpoly v.Comp (R.act g)).map τ.val).IsRoot x := by
  apply FRep.isRoot_of_testRank_eq_zero hx
  rw [← h.test, FRep.testRank_eq_zero]
  exact minpoly.aeval _ _

theorem map_eq {g} {t : E} (ht : V.char g = pEmbeddingRes ⟨v, τ⟩ t) :
    algebraMap E v.Comp (γ * t) = R.coeff g := by
  apply τ.val.injective
  rw [h.coeff, ht, ← map_mul]
  rfl

theorem integral {g} {t : E} (ht : V.char g = pEmbeddingRes ⟨v, τ⟩ t)
    {m : ℕ} (hm : IsIntegral ℤ (m * t)) : IsIntegral ℤ (m * (γ * t)) := by
  rw [mul_left_comm]
  apply h.away.mul_integral hm
  rintro _ rfl
  rw [mul_left_comm, ← Place.norm_algebraMap, map_mul, map_natCast, h.map_eq ht, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_natCast_le_one _ _)).trans (R.norm_coeff_le _)

end Realizes

theorem eventually_realizes (hs : V.Semisimple) (hc : V.IsContinuous)
    (hp : 0 < V.dim) (σ : AlgClosure ℚ →+* QpBar p) :
    ∀ᶠ E : LField in atTop, ∀ (v : FinPlace E) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp E.emb →
      ∃ (R : Rows (AbsGal F) v.Comp) (γ : E), R.Realizes V τ γ := by
  obtain ⟨ι, hι, U, m, hu, hd, hm, he⟩ := hs.exists_iso_pi_copies
  have : Nonempty ι := by
    by_contra! hn
    simp [he.dim] at hp
  let c : Chorus (QpBar p) (AbsGal F) ι := ⟨U, fun i => m i⟩
  have hfull : c.Full := Chorus.full_of_simple hu hd
    (fun i => Nat.cast_ne_zero.mpr (hm i).ne')
  have hchar : V.char = c.char := by
    ext g
    simp [he.char, Chorus.char, c, Finset.sum_apply]
  have hc' (i) : (c.V i).IsContinuous :=
    hc.of_embeds (FRep.embeds_of_pi_copies hm he i)
  filter_upwards [hfull.normalize hc' σ] with E h v τ hτ
  obtain ⟨γ, R, ha, hr⟩ := h v τ hτ
  refine ⟨R, γ, hr.nonzero, ha, fun g => by rw [hchar, hr.coeff], fun g a => ?_⟩
  rw [hr.testRank_eq_zero hfull, he.testRank, FRep.testRank_pi]
  simp_rw [FRep.testRank_copies]
  exact (FRep.testRank_copies_sum_zero hm U _ _).symm

end WeightMonodromy.Rows
end OAI.NumberTheory.Langlands
