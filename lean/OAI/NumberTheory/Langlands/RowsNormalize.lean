module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chorus.Full.ForExists
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox
import OAI.NumberTheory.Langlands.FRep.FRepDensity
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis

/-!
# Arithmetic normalization

Realize one or two choruses by rows over local coefficient completions. The
common scale is integral away from the chosen places. Although it need not be
integral, scaling preserves integrality for values realized at each chosen place,
thanks to row bounds.
-/

@[expose] public section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands

variable {E : Type} [Field E] [NumberField E]

/-- Integral away from a set of finite places. -/
def IntegralAway (s : Set (FinPlace E)) (x : E) : Prop :=
  ∀ v : FinPlace E, v ∉ s → v.toPlace.abv x ≤ 1

/-- Preserve integrality on the elements satisfying the local conditions. -/
theorem IntegralAway.mul_integral {s : Set (FinPlace E)} {x y : E}
    (hx : IntegralAway s x) (hy : IsIntegral ℤ y)
    (h : ∀ v ∈ s, v.toPlace.abv (x * y) ≤ 1) :
    IsIntegral ℤ (x * y) := by
  have hv (v : FinPlace E) : v.toPlace.abv (x * y) ≤ 1 := by
    by_cases hvs : v ∈ s
    · exact h v hvs
    rw [map_mul]
    exact (mul_le_of_le_one_left (v.toPlace.abv.nonneg _) (hx v hvs)).trans (v.abv_int_le_one ⟨y, hy⟩)
  obtain ⟨z, hz⟩ := FinPlace.integral_of_forall _ hv
  exact hz ▸ z.property

namespace FinPlace

theorem exists_abv_strong {I : Type} [Finite I] (v : I → FinPlace E)
    (hv : Function.Injective v) (z : ∀ i, (v i).Comp) (hz : ∀ i, z i ≠ 0) :
    ∃ x : E, (∀ i, (v i).toPlace.abv x = ‖z i‖) ∧ IntegralAway (Set.range v) x := by
  obtain ⟨x, hx, h⟩ := exists_strong v hv (fun i => Metric.ball (z i) ‖z i‖)
    (fun _ => Metric.isOpen_ball)
    (fun i => ⟨z i, Metric.mem_ball_self (norm_pos_iff.mpr (hz i))⟩)
  refine ⟨x, fun i => ?_, h⟩
  rw [← Place.norm_algebraMap, ← norm_neg (z i)]
  apply IsUltrametricDist.norm_eq_of_add_norm_lt_max
  rw [← sub_eq_add_neg, ← dist_eq_norm_sub, norm_neg]
  exact lt_of_lt_of_le (Metric.mem_ball.mp (hx i)) (le_max_right ..)

theorem exists_abv_one {v : FinPlace E} {z : v.Comp} (hz : z ≠ 0) :
    ∃ x : E, v.toPlace.abv x = ‖z‖ ∧ IntegralAway {v} x := by
  simpa using exists_abv_strong (fun _ : Unit => v) (Function.injective_of_subsingleton _)
    (fun _ => z) (fun _ => hz)

theorem exists_abv_pair {v w : FinPlace E} (hne : v ≠ w)
    {z : v.Comp} {y : w.Comp} (hz : z ≠ 0) (hy : y ≠ 0) :
    ∃ x : E, v.toPlace.abv x = ‖z‖ ∧ w.toPlace.abv x = ‖y‖ ∧ IntegralAway {v, w} x := by
  let f : Bool → FinPlace E
    | false => v
    | true => w
  let b : ∀ i, (f i).Comp
    | false => z
    | true => y
  have hf : Function.Injective f := by
    rintro (_|_) (_|_) h
    · rfl
    · exact (hne h).elim
    · exact (hne.symm h).elim
    · rfl
  have hb : ∀ i, b i ≠ 0 := by rintro (_|_); exact hz; exact hy
  obtain ⟨x, hx, h⟩ := exists_abv_strong f hf b hb
  refine ⟨x, hx false, hx true, fun u hu => h u ?_⟩
  rintro ⟨(_|_), rfl⟩ <;> simp [f] at hu

end FinPlace

namespace WeightMonodromy

variable {G I I' : Type} [Group G] [TopologicalSpace G]
  {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] [Fintype I] [Fintype I']

namespace Rows

/-- Arithmetic rows with scale in the number field. -/
abbrev Normalized {v : FinPlace E} (R : Rows G v.Comp)
    (c : Chorus (QpBar p) G I) (τ : PEmbedding p v.Comp) (γ : E) : Prop :=
  R.For c τ.val (pEmbeddingRes ⟨v, τ⟩ γ)

variable {v : FinPlace E} {R : Rows G v.Comp} {c : Chorus (QpBar p) G I}
  {τ : PEmbedding p v.Comp} {γ : E}

/-- Values realized arithmetically scale to local row coefficients. -/
theorem Normalized.map_eq (h : R.Normalized c τ γ)
    {g : G} {t : E} (ht : c.char g = pEmbeddingRes ⟨v, τ⟩ t) :
    algebraMap E v.Comp (γ * t) = R.coeff g := by
  apply τ.val.injective
  rw [h.coeff, ht, ← map_mul]
  rfl

theorem Normalized.abv_le (h : R.Normalized c τ γ)
    {g : G} {t : E} (ht : c.char g = pEmbeddingRes ⟨v, τ⟩ t) :
    v.toPlace.abv (γ * t) ≤ 1 := by
  rw [← Place.norm_algebraMap, h.map_eq ht]
  exact R.norm_coeff_le _

theorem Normalized.nonzero (h : R.Normalized c τ γ) : γ ≠ 0 :=
  (map_ne_zero _).mp h.ne_zero

end Rows

namespace Chorus

open Filter

variable [IsTopologicalGroup G] [CompactSpace G] [Nonempty I] [Nonempty I']
  {c : Chorus (QpBar p) G I} {c' : Chorus (QpBar p') G I'}

theorem Full.normalize (hc : c.Full) (h : ∀ i, (c.V i).IsContinuous)
    (σ : AlgClosure ℚ →+* QpBar p) :
    ∀ᶠ L : LField in atTop, ∀ (v : FinPlace L) (τ : PEmbedding p v.Comp),
      pEmbeddingRes ⟨v, τ⟩ = σ.comp L.emb →
      ∃ (γ : L) (R : Rows G v.Comp), IntegralAway {v} γ ∧ R.Normalized c τ γ := by
  filter_upwards [hc.eventually_for h σ] with L hl v τ hτ
  obtain ⟨z, hz, hf⟩ := hl v τ hτ
  obtain ⟨γ, he, ha⟩ := FinPlace.exists_abv_one hz
  rw [← Place.norm_algebraMap] at he
  obtain ⟨R, hr⟩ := hf _ he
  exact ⟨γ, R, ha, hr⟩

theorem Full.normalize_pair (hc : c.Full) (hc' : c'.Full)
    (h : ∀ i, (c.V i).IsContinuous) (h' : ∀ i, (c'.V i).IsContinuous)
    (σ : AlgClosure ℚ →+* QpBar p) (σ' : AlgClosure ℚ →+* QpBar p') :
    ∀ᶠ L : LField in atTop, ∀ (v w : FinPlace L)
      (τ : PEmbedding p v.Comp) (τ' : PEmbedding p' w.Comp),
      v ≠ w → pEmbeddingRes ⟨v, τ⟩ = σ.comp L.emb → pEmbeddingRes ⟨w, τ'⟩ = σ'.comp L.emb →
      ∃ (γ : L) (R : Rows G v.Comp) (R' : Rows G w.Comp), IntegralAway {v, w} γ ∧
        R.Normalized c τ γ ∧ R'.Normalized c' τ' γ := by
  filter_upwards [hc.eventually_for h σ, hc'.eventually_for h' σ'] with
    L hl hl' v w τ τ' hne hτ hτ'
  obtain ⟨z, hz, hf⟩ := hl v τ hτ
  obtain ⟨z', hz', hf'⟩ := hl' w τ' hτ'
  obtain ⟨γ, he, he', ha⟩ := FinPlace.exists_abv_pair hne hz hz'
  rw [← Place.norm_algebraMap] at he he'
  obtain ⟨R, hr⟩ := hf _ he
  obtain ⟨R', hr'⟩ := hf' _ he'
  exact ⟨γ, R, R', ha, hr, hr'⟩

end Chorus

end WeightMonodromy
end OAI.NumberTheory.Langlands

/-! ## Specialization to a single simple constituent -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chorus

variable {k G I : Type} [Field k] [IsAlgClosed k] [Group G] [Finite I]

theorem full_of_simple {c : Chorus k G I} (hs : ∀ i, (c.V i).Simple)
    (hd : Pairwise fun i j => ¬ (c.V i).Iso (c.V j)) (hne : ∀ i, c.a i ≠ 0) : c.Full :=
  ⟨FRep.span_range_simple _ hs hd, fun i => (hs i).dim_pos, hne⟩

theorem full_single {X : FRep k G} (h : X.Simple) : (single X).Full :=
  full_of_simple (fun _ => h)
    (fun _ _ h => False.elim (h (Subsingleton.elim ..))) (fun _ => one_ne_zero)

end OAI.NumberTheory.Langlands.WeightMonodromy.Chorus

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G]

private theorem norm_char {K : Type} [NormedField K] [IsUltrametricDist K]
    {X : FRep K G} (h : X.IsContinuous) (g : G) : ‖X.char g‖ ≤ 1 := by
  obtain ⟨b, hb⟩ := h.exists_stable_basis (Module.finBasis K X)
  rw [FRep.char, LinearMap.trace_eq_matrix_trace _ b, Matrix.trace]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hb ..

theorem Normalized.one_le_abv_single {E : Type} [Field E] [NumberField E]
    {v : FinPlace E} {R : Rows G v.Comp} {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) G} {τ : PEmbedding p v.Comp} {γ : E}
    (h : R.Normalized (Chorus.single X) τ γ) (hx : X.IsContinuous) :
    1 ≤ v.toPlace.abv γ := by
  obtain ⟨g, hg⟩ := R.exists_norm_coeff
  have he : ‖τ.val (R.coeff g)‖ = 1 :=
    (τ.property.norm_map_of_map_zero (map_zero _) _).trans hg
  rw [h.coeff, Chorus.char_single, norm_mul, norm_pEmbeddingRes] at he
  exact he ▸ mul_le_of_le_one_right (v.toPlace.abv.nonneg _) (norm_char hx g)

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
