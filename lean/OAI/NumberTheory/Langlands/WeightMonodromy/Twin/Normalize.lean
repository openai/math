module

public import OAI.NumberTheory.Langlands.PNT.PNTDensity
public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Side
public import OAI.NumberTheory.Langlands.WeightMonodromy.CompareAPI
import OAI.NumberTheory.Langlands.PNT.HasPrimeLaw.Windows
import OAI.NumberTheory.Langlands.TraceSample
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.FRep.Continuous
import OAI.NumberTheory.Langlands.SeparateNorm
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.Trace
import OAI.NumberTheory.Langlands.FRep.FRepDensity

/-!
Reduce the rank/Gram comparisons to their local-model
versions by enlarging the coefficient field and choosing common
normalization. We can force the two places distinct, while keeping the finitely
many specified values. Empty chorus cases use Frobenius density.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands
open Polynomial _root_.Filter _root_.NumberField Model

variable {F : Type} [Field F] [NumberField F]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]

variable {I I' : Type} [Fintype I] [Fintype I']
variable {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
variable {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}

lemma lift_poly (f : Polynomial (AlgClosure ℚ)) :
    ∀ᶠ E : LField in atTop, ∃ h : Polynomial E, h.map E.emb = f := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    filter_upwards [hf, hg] with E ⟨u, hu⟩ ⟨v, hv⟩
    exact ⟨u+v, by rw [Polynomial.map_add, hu, hv]⟩
  | monomial n a =>
    filter_upwards [LField.eventually_mem_subfield a] with E h
    obtain ⟨x, hx⟩ := LField.mem_subfield.mp h
    exact ⟨monomial n x, by rw [map_monomial, hx]⟩

/-- May assume embeddings distinct in norm. -/
lemma separate {l} (h : c.PolyMatches ι c' ι' l) (f g : Polynomial (AlgClosure ℚ)) :
    ∃ j, c.PolyMatches ι c' j l ∧ f.map j = f.map ι' ∧ g.map j = g.map ι' ∧
      ∃ x, ‖ι x‖ ≠ ‖j x‖ := by
  obtain ⟨K, hK, β, C, hβ, hC, h⟩ := h
  obtain ⟨E, ⟨u, rfl⟩, ⟨v, rfl⟩, he⟩ := ((lift_poly f).and ((lift_poly g).and
    (eventually_ge_atTop (⟨K, hK⟩ : LField)))).exists
  obtain ⟨j, hj, hj'⟩ := exists_change_norm_ne ι ι' E
  have hjE : j.comp E.emb = ι'.comp E.emb :=
    RingHom.ext fun x => hj _ (E.emb_mem_subfield x)
  refine ⟨j, ⟨K, hK, β, C, hβ, hC, ?_⟩, by simp only [Polynomial.map_map, hjE],
    by simp only [Polynomial.map_map, hjE], hj'⟩
  filter_upwards [h] with x ⟨t, ht, h₁, h₂, h₃⟩
  exact ⟨t, ht, h₁, h₂.trans (hj t (he ht)).symm, h₃⟩

structure Local (c : Chorus (QpBar p) (AbsGal F) I) (ι : AlgClosure ℚ →+* QpBar p)
    {E : LField} (s : Side F E) (γ : E) (τ : PEmbedding p s.K) : Prop where
  ok : c.OK
  res : pEmbeddingRes ⟨s.v, τ⟩ = ι.comp E.emb
  model : s.R.Normalized c τ γ

variable {E : LField} {s : Side F E} {γ : E} {τ : PEmbedding p s.K}

lemma Local.fit (h : Local c ι s γ τ) {T : Set (FinPlace F)}
    (hf : T.Finite) (hn : T.Nonempty) (hv : ∀ v ∈ T, c.Good v) :
    Vertical.Fit s.R T := by
  have eu := Rows.For.unramifiedAt h.model h.ok.full
  refine ⟨hf, hn, ?_, fun v hvt w hw ↦
    (hv v hvt w hw).imp_right (eu w).mpr⟩
  exact (eventually_all.mpr h.ok.ram).mono fun v => (eu v).mpr

lemma bound (x : F) : ∃ B, 0 ≤ B ∧ AllNormLe x B := by
  simp only [allNormLe_iff]
  obtain ⟨B, hB⟩ := (Set.finite_range fun σ : F →+* ℂ => ‖σ x‖).bddAbove
  exact ⟨max B 0, le_max_right .., fun σ ↦ (hB ⟨σ, rfl⟩).trans (le_max_left ..)⟩

lemma models [Nonempty I] [Nonempty I']
    (hc : c.OK) (hc' : c'.OK) {T : Set (FinPlace F)}
    (hf : T.Finite) (hn : T.Nonempty)
    (hv : ∀ v ∈ T, c.Good v) (hv' : ∀ v ∈ T, c'.Good v)
    {l} (h : c.PolyMatches ι c' ι' l) (hl : l ≤ cofinite)
    (hne : ∃ x, ‖ι x‖ ≠ ‖ι' x‖) :
    ∀ᶠ E : LField in atTop, ∃ (s t : Side F E) (γ : E) (τ : PEmbedding p s.K)
        (τ' : PEmbedding p' t.K),
      Local c ι s γ τ ∧ Local c' ι' t γ τ' ∧ Challenge s t T l := by
  obtain ⟨K, hK, β, C, hβ, hC, h⟩ := h
  filter_upwards [hc.full.normalize_pair hc'.full hc.cont hc'.cont ι ι',
    eventually_place_ne_of_norm_ne hne,
    eventually_ge_atTop (⟨K, hK⟩ : LField)] with E hm hd he
  obtain ⟨⟨v, τ⟩, hτ⟩ := pEmbeddingRes_surjective (ι.comp E.emb)
  obtain ⟨⟨v', τ'⟩, hτ'⟩ := pEmbeddingRes_surjective (ι'.comp E.emb)
  have hd := hd v v' τ τ' hτ hτ'
  obtain ⟨γ, R, R', hγ, hr, hr'⟩ := hm v v' τ τ' hd hτ hτ'
  let s : Side F E := ⟨v, R⟩
  let t : Side F E := ⟨v', R'⟩
  have hs : Local c ι s γ τ := ⟨hc, hτ, hr⟩
  have ht : Local c' ι' t γ τ' := ⟨hc', hτ', hr'⟩
  have hs' := hs.fit hf hn hv
  have ht' := ht.fit hf hn hv'
  obtain ⟨B, hB, hγB⟩ := bound γ
  refine ⟨s, t, γ, τ, τ', hs, ht, hd, hs', ht', (B+1)*C+1, β, by positivity, hβ, ?_⟩
  filter_upwards [h, Filter.Eventually.filter_mono hl hs'.ram, Filter.Eventually.filter_mono hl ht'.ram]
    with w ⟨z, hz, h₁, h₂, m, hm, hb, h₃, h₄⟩ hws hwt
  obtain ⟨y, rfl⟩ := LField.mem_subfield.mp (he hz)
  change c.char _ = ι.comp E.emb y at h₁
  change c'.char _ = ι'.comp E.emb y at h₂
  rw [← hτ] at h₁
  rw [← hτ'] at h₂
  rw [← map_natCast E.emb m, ← map_mul E.emb] at h₃ h₄
  have hy : IsIntegral ℤ (m*y) :=
    (isIntegral_algHom_iff E.emb.toIntAlgHom E.emb.injective).mp h₃
  refine ⟨hws, hwt, γ*y, hr.map_eq h₁, hr'.map_eq h₂, m, hm, hb.trans ?_, ?_⟩
  · gcongr
    nlinarith
  rw [mul_left_comm]
  constructor
  · apply hγ.mul_integral hy
    intro u hu
    rw [mul_left_comm, map_mul]
    apply (mul_le_of_le_one_left (u.toPlace.abv.nonneg _) (u.abv_int_le_one ⟨_, isIntegral_natCast m⟩)).trans
    rcases hu with rfl|hu
    · exact hr.abv_le h₁
    · rw [Set.mem_singleton_iff.mp hu]
      exact hr'.abv_le h₂
  have he' := hγB.mul ((allNormLe_map_iff E.emb).mp h₄)
  rw [← mul_assoc B] at he'
  refine he'.mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  linarith


def stamp (f : Polynomial E) : Polynomial (𝓞 E) :=
  IsLocalization.integerNormalization (nonZeroDivisors (𝓞 E)) f

lemma Local.test (h : Local c ι s γ τ)
    (f : Polynomial E) (a i) :
    (c.V i).testRank a ((s.play (stamp f)).map τ.val) =
      (c.V i).testRank a ((f.map E.emb).map ι) := by
  have e : (τ.val.comp (algebraMap (integers s.K) s.K)).comp s.put =
      (ι.comp E.emb).comp (algebraMap (𝓞 E) E) := by
    rw [← h.res]
    exact RingHom.ext fun _ ↦ rfl
  obtain ⟨b, hb, he⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (𝓞 E)) f
  have hb' : algebraMap (𝓞 E) E b ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective (𝓞 E) E) hb
  rw [← algebraMap_smul E b f] at he
  rw [Side.play, Polynomial.map_map, Polynomial.map_map, e, ← Polynomial.map_map,
    stamp, he, Polynomial.map_smul, FRep.testRank_smul, Polynomial.map_map]
  exact (_root_.map_ne_zero _).mpr hb'

lemma Local.rank (h : Local c ι s γ τ) (f : Polynomial E) (v : FinPlace F) :
    s.rank v (stamp f) = c.rank ι v (f.map E.emb) := by
  rw [Side.rank, Rows.For.testRank h.model, Chorus.rank]
  simp only [h.test]

omit [NumberField F] [Fintype I] in
lemma simple_realized {K : Type} [NormedField K] {R : Rows (AbsGal F) K}
    {Y : I → FRep K (AbsGal F)} (r : R.Realization Y)
    (i : I) (hd : 0 < (Y i).dim) : (Y i).Simple := by
  classical
  apply FRep.simple_of_span_range hd
  let T := (LinearMap.proj i).comp r.equiv.toLinearMap
  have ht (g) : T (R.row g) = (Y i).ρ g := r.equiv_row _ _
  apply top_unique
  intro x _
  obtain ⟨y, hy⟩ := r.equiv.surjective (Pi.single i x)
  have hx : T y = x := by
    change r.equiv y i = x
    rw [hy, Pi.single_eq_same]
  rw [← hx, ← sum_basisFun y, map_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  rw [map_smul, ← R.row_frame, ht]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _))

def delta (c : Chorus (QpBar p) (AbsGal F) I) (ι : AlgClosure ℚ →+* QpBar p)
    (v w : FinPlace F) (f g : Polynomial (AlgClosure ℚ)) : ℝ :=
  ∑ i, (((c.V i).testRank v.aFrob (f.map ι) : ℝ) -
    (c.V i).testRank w.aFrob (g.map ι))^2 / 2

lemma Local.dist (h : Local c ι s γ τ) (f g : Polynomial E) (v w : FinPlace F) :
    dist (s.center v (stamp f)) (s.center w (stamp g)) ^ 2 =
      delta c ι v w (f.map E.emb) (g.map E.emb) := by
  obtain ⟨Y, hy, ⟨r⟩⟩ := h.model.model
  have e (a k i) : (Y i).testRank a k = (c.V i).testRank a (k.map τ.val) :=
    Eq.trans (FRep.testRank_map ..).symm ((hy i).testRank ..)
  have hs (i) : (Y i).Simple := by
    apply simple_realized r i
    have ei := e 1 1 i
    rw [Polynomial.map_one, FRep.testRank_one, FRep.testRank_one] at ei
    exact ei.symm ▸ h.ok.full.dim_pos i
  rw [Side.center, Side.center, dist_center _ _ r.iso_rep hs, delta]
  simp only [e, h.test]

variable [Nonempty I] [Nonempty I']

theorem Goal.rank_nonempty (g : Goal)
    (hc : c.OK) (hc' : c'.OK) (hs : c.PolySample ι c' ι')
    {v} (hv : c.Good v) (hv' : c'.Good v) (f) :
    c.rank ι v f = c'.rank ι' v f := by
  obtain ⟨S, u, hs, hm⟩ := hs
  obtain ⟨j, hj, hj', _, hne⟩ := separate hm f f
  have m := models hc hc' (Set.finite_singleton v) (Set.singleton_nonempty _)
    (by simpa using hv) (by simpa using hv') hj inf_le_left hne
  obtain ⟨E, ⟨s, t, γ, τ, τ', h₁, h₂, hc⟩, k, rfl⟩ := (m.and (lift_poly f)).exists
  rw [← h₁.rank, g.single hc hs, h₂.rank]
  rw [Chorus.rank, Chorus.rank, hj']

omit [Nonempty I] in
lemma gram_eq (v w : FinPlace F) (f g) :
    (c.gram ι v w f g : ℝ) =
      delta c ι v w f 0 + delta c ι v w 0 g - delta c ι v w f g := by
  simp only [Chorus.gram, delta, Nat.cast_sum, Nat.cast_mul, Polynomial.map_zero,
    FRep.testRank_zero, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Nat.cast_zero]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

theorem Goal.gram_nonempty (go : Goal)
    (hc : c.OK) (hc' : c'.OK) (hs : c.PolyMatches ι c' ι' (degreeOne F))
    {v w} (hv : c.Good v) (hv' : c'.Good v) (hw : c.Good w) (hw' : c'.Good w) (f g) :
    c.gram ι v w f g = c'.gram ι' v w f g := by
  have e (f g) : delta c ι v w f g = delta c' ι' v w f g := by
    obtain ⟨j, hj, hjf, hjg, hne⟩ := separate hs f g
    have m := models hc hc' (Set.toFinite {v, w}) (by simp)
      (by simp [hv, hw]) (by simp [hv', hw']) hj degreeOne_le_cofinite hne
    obtain ⟨E, ⟨s, t, γ, τ, τ', h₁, h₂, hc⟩, ⟨k, rfl⟩, r, rfl⟩ :=
      (m.and ((lift_poly f).and (lift_poly g))).exists
    rw [← h₁.dist, go.multi hc, h₂.dist, delta, delta, hjf, hjg]
  apply (Nat.cast_injective (R:=ℝ))
  rw [gram_eq, gram_eq, e, e, e]

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
open _root_.Filter PNT

variable [FrobeniusDensity]
variable {F : Type} [Field F] [NumberField F]

lemma sample_hits {S : Set (FinPlace F)} {u} (hs : SampleSet S u)
    {U : Set (AbsGal F)} (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ v ∈ S, Hits U v := by
  classical
  obtain ⟨w, d, hd, hp, _, hw, hn⟩ := FrobeniusDensity.target ho hne
  have hm := (hp.mass_window (-1) 1 (fun t => Set.Icc (t-1) (t+1)) (fun t => .Icc (by linarith))).comp
    hs.tendsto
  by_contra! h
  have : ((1:ℝ)- -1) • d ≤ 0 := by
    apply le_of_tendsto_of_tendsto' hm (hs.missing 1 zero_lt_one)
    intro n
    simp only [Function.comp_apply, missingMass, Size.mass]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [smul_eq_mul, smul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg ?_ (by positivity))
    · split
      · exact hw v
      · rename_i hv
        by_contra! hz
        obtain ⟨hdeg, hh⟩ := hn v hz.ne'
        exact hv ⟨hdeg, fun hv => h v hv hh⟩
    · exact ((ideals F).L_pos v).le
  exact (not_lt_of_ge this) (smul_pos (by norm_num) hd)

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {I I' : Type} [Fintype I] [Fintype I']
variable {c : Chorus (QpBar p) (AbsGal F) I} {ι : AlgClosure ℚ →+* QpBar p}
variable {c' : Chorus (QpBar p') (AbsGal F) I'} {ι' : AlgClosure ℚ →+* QpBar p'}

lemma nonzero_sample [Nonempty I] (h : c.OK) {S : Set (FinPlace F)} {u} (hs : SampleSet S u) :
    ∃ v ∈ S, c.char v.aFrob ≠ 0 := by
  have hc : Continuous c.char :=
    continuous_finsetSum _ fun i _ => continuous_const.mul (h.cont i).continuous_char
  obtain ⟨g, hg⟩ := Function.ne_iff.mp h.full.char_ne_zero
  obtain ⟨v, hv, a, ha⟩ := sample_hits hs (isOpen_ne_fun hc continuous_const) ⟨g, hg⟩
  specialize ha (AbsGal.aFrob _) (AbsGal.degree_aFrob _)
  change c.char (a * v.aFrob * a⁻¹) ≠ 0 at ha
  simp only [Chorus.char, FRep.char_conj] at ha
  exact ⟨v, hv, ha⟩

lemma nonempty_iff (h : c.OK) (h' : c'.OK) (hh : c.PolySample ι c' ι') :
    Nonempty I ↔ Nonempty I' := by
  obtain ⟨_, _, hs, _, _, _, _, _, _, hm⟩ := hh
  obtain ⟨_, _, ht, hv⟩ := hs.shrink hm
  constructor
  · intro hi
    by_contra! he
    obtain ⟨v, w, hn⟩ := nonzero_sample h ht
    obtain ⟨z, _, h₁, h₂, _⟩ := hv v w
    have : ι' z = 0 := h₂.symm.trans (by simp [Chorus.char])
    exact hn (by rw [h₁, (map_eq_zero _).mp this, map_zero])
  · intro hi
    by_contra! he
    obtain ⟨v, w, hn⟩ := nonzero_sample h' ht
    obtain ⟨z, _, h₁, h₂, _⟩ := hv v w
    have : ι z = 0 := h₁.symm.trans (by simp [Chorus.char])
    exact hn (by rw [h₂, (map_eq_zero _).mp this, map_zero])

omit [FrobeniusDensity] in
lemma sample_of (h : c.PolyMatches ι c' ι' (degreeOne F)) : c.PolySample ι c' ι' := by
  refine ⟨{v | v.q = v.p.val}, (fun i => (i : ℝ)),
    SampleSet.of_degreeOne tendsto_natCast_atTop_atTop (fun _ h => h)
      eventually_degreeOne, h⟩

public theorem Goal.jTests (go : Goal) : JTests := by
  constructor
  intro F _ _ p p' _ _ I I' _ _ c ι c' ι' h h' hs v hv hv' f
  rw [← Chorus.rank_translations, ← Chorus.rank_translations]
  have e := nonempty_iff h h' hs
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have : IsEmpty I' := not_nonempty_iff.mp (fun x => not_nonempty_iff.mpr hi (e.mpr x))
    simp [Chorus.rank]
  | inr hi =>
    have := e.mp hi
    exact go.rank_nonempty h h' hs hv hv' f

public theorem Goal.rank (go : Goal) : Trace.RankJ := go.jTests.rank

public theorem Goal.gram (go : Goal) : Trace.Gram := by
  constructor
  intro F _ _ p p' _ _ I I' _ _ c ι c' ι' h h' hs v w hv hv' hw hw' f g
  have e := nonempty_iff h h' (sample_of hs.poly)
  cases isEmpty_or_nonempty I with
  | inl hi =>
    have : IsEmpty I' := not_nonempty_iff.mp (fun x => not_nonempty_iff.mpr hi (e.mpr x))
    simp [Chorus.gram]
  | inr hi =>
    have := e.mp hi
    exact go.gram_nonempty h h' hs.poly hv hv' hw hw' f g

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin
