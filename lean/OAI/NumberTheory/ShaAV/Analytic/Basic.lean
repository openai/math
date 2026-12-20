module

public import OAI.NumberTheory.ShaAV.Analytic.Defs

/-!
# Elementary properties
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPowerSeries
variable {ι : Type*} (w : World) {r s : ι → ℝ} {x : ι → ℂ}
  {f g : (ι → ℂ) → ℂ} {F G : MvPowerSeries ι ℂ} {B : ℝ}

lemma mem_disc : x ∈ w.disc r ↔ ∀ i, w.v (x i) < r i := Iff.rfl

lemma mem_cdisc : x ∈ w.cdisc r ↔ ∀ i, w.v (x i) ≤ r i := Iff.rfl

lemma zero_mem_disc (hr : ∀ i, 0 < r i) : (0 : ι → ℂ) ∈ w.disc r :=
  fun i => by simpa using hr i

lemma zero_mem_cdisc (hr : ∀ i, 0 ≤ r i) : (0 : ι → ℂ) ∈ w.cdisc r :=
  fun i => by simpa using hr i

lemma disc_pos (hx : x ∈ w.disc r) (i : ι) : 0 < r i :=
  (w.v.nonneg _).trans_lt (hx i)

lemma cdisc_nonneg (hx : x ∈ w.cdisc r) (i : ι) : 0 ≤ r i :=
  (w.v.nonneg _).trans (hx i)

lemma disc_mono (h : r ≤ s) : w.disc r ⊆ w.disc s := fun _ hx i => (hx i).trans_le (h i)

lemma cdisc_mono (h : r ≤ s) : w.cdisc r ⊆ w.cdisc s := fun _ hx i => (hx i).trans (h i)

lemma disc_subset_cdisc : w.disc r ⊆ w.cdisc r := fun _ hx i => (hx i).le

lemma cdisc_subset_disc (h : ∀ i, r i < s i) : w.cdisc r ⊆ w.disc s :=
  fun _ hx i => (hx i).trans_lt (h i)

lemma exists_disc (hx : x ∈ w.disc r) :
    ∃ s : ι → ℝ, (∀ i, s i < r i) ∧ x ∈ w.disc s := by
  choose s h hs using fun i => exists_between (hx i)
  exact ⟨s, hs, h⟩

open Filter Topology in
lemma exists_mul [Finite ι] (hs : ∀ i, s i < r i) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ i, s i < a * r i := by
  have : ∀ᶠ a in 𝓝[<] (1 : ℝ), 0 < a ∧ a < 1 ∧ ∀ i, s i < a * r i := by
    refine (eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds zero_lt_one)).and
      (Eventually.and self_mem_nhdsWithin (eventually_all.2 fun i => ?_))
    exact eventually_nhdsWithin_of_eventually_nhds <|
      (continuous_id'.mul continuous_const).continuousAt.eventually <|
        lt_mem_nhds (by simpa using hs i)
  exact this.exists

lemma exists_disc_mul [Finite ι] (hx : x ∈ w.disc r) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ x ∈ w.disc (fun i => a * r i) :=
  exists_mul hx

lemma exists_pos_lt [Finite ι] (hr : ∀ i, 0 < r i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a < r i := by
  open Filter Topology in
  have : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ ∀ i, a < r i :=
    Eventually.and self_mem_nhdsWithin <|
      eventually_all.2 fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr i))
  exact this.exists

variable {w}

lemma PolyApprox.restrict {S T : Set (ι → ℂ)} (hf : w.PolyApprox S f) (h : T ⊆ S) :
    w.PolyApprox T f := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => hp _ (h hx)⟩

lemma PolyApprox.congr {S : Set (ι → ℂ)} (hf : w.PolyApprox S f) (h : S.EqOn f g) :
    w.PolyApprox S g := by
  intro ε hε
  obtain ⟨p, hp⟩ := hf ε hε
  exact ⟨p, fun _ hx => h hx ▸ hp _ hx⟩

lemma Analytic.restrict (hf : w.Analytic r f) (h : s ≤ r) :
    w.Analytic s f := fun t ht => hf t fun i => (ht i).trans_le (h i)

lemma Analytic.congr (hf : w.Analytic r f) (h : (w.disc r).EqOn f g) :
    w.Analytic r g := fun _ ht => (hf _ ht).congr (h.mono (w.cdisc_subset_disc ht))

lemma Analytic.of_pos (hf : (∀ i, 0 < r i) → w.Analytic r f) :
    w.Analytic r f := by
  by_cases hr : ∀ i, 0 < r i
  · exact hf hr
  · exact fun _ ht _ _ => ⟨0, fun _ hx =>
      (hr (w.disc_pos (w.cdisc_subset_disc ht hx))).elim⟩

lemma eq_of_v_eps {a b : ℂ} (h : ∀ ε : ℝ, 0 < ε → w.v (a - b) ≤ ε) : a = b := by
  have : w.v (a - b) ≤ 0 := le_of_forall_pos_le_add fun ε hε => by simpa using h ε hε
  simpa using le_antisymm this (w.v.nonneg _)

lemma HasSum.unique {α : Type*} {u : α → ℂ} {a b : ℂ}
    (ha : w.HasSum u a) (hb : w.HasSum u b) : a = b := by
  classical
  refine eq_of_v_eps (w := w) fun ε hε => ?_
  obtain ⟨s, hs⟩ := ha _ (half_pos hε)
  obtain ⟨t, ht⟩ := hb _ (half_pos hε)
  apply (w.v.sub_le _ (∑ i ∈ s ∪ t, u i) _).trans
  rw [w.v.map_sub]
  exact (add_le_add (hs _ Finset.subset_union_left)
    (ht _ Finset.subset_union_right)).trans_eq (add_halves ε)

lemma Sums.unique {a b : ℂ} (ha : w.Sums F x a) (hb : w.Sums F x b) : a = b :=
  HasSum.unique ha hb

lemma Sums.eq {a : ℂ} (ha : w.Sums F x a) : w.sum F x = a :=
  Sums.unique (Classical.epsilon_spec ⟨_, ha⟩) ha

lemma Converges.restrict (hF : w.Converges r F) (h : s ≤ r) :
    w.Converges s F := fun _ hx => hF _ (w.disc_mono h hx)

lemma Converges.hasSeries (hF : w.Converges r F) :
    w.HasSeries r (w.sum F) F :=
  fun _ hx => Classical.epsilon_spec (hF _ hx)

lemma HasSeries.converges (hf : w.HasSeries r f F) : w.Converges r F :=
  fun _ hx => ⟨_, hf _ hx⟩

lemma HasSeries.restrict (hf : w.HasSeries r f F) (h : s ≤ r) :
    w.HasSeries s f F := fun _ hx => hf _ (w.disc_mono h hx)

lemma HasSeries.sum_eq (hf : w.HasSeries r f F) (hx : x ∈ w.disc r) :
    w.sum F x = f x := (hf _ hx).eq

lemma HasSeries.congr (hf : w.HasSeries r f F) (h : (w.disc r).EqOn f g) :
    w.HasSeries r g F := fun _ hx => h hx ▸ hf _ hx

lemma HasSeries.of_pos (hf : (∀ i, 0 < r i) → w.HasSeries r f F) :
    w.HasSeries r f F := fun _ hx => hf (w.disc_pos hx) _ hx

lemma Gauss.mono (hF : w.Gauss r F B) {B' : ℝ} (h : B ≤ B') :
    w.Gauss r F B' := ⟨hF.converges, fun _ hx => (hF.bound _ hx).trans h⟩

lemma Gauss.restrict (hF : w.Gauss r F B) (h : s ≤ r) :
    w.Gauss s F B :=
  ⟨hF.converges.restrict h, fun _ hx => hF.bound _ (w.disc_mono h hx)⟩

lemma Gauss.nonneg (hF : w.Gauss r F B) (hr : ∀ i, 0 < r i) : 0 ≤ B :=
  (w.v.nonneg _).trans (hF.bound _ (w.zero_mem_disc hr))

lemma HasSeries.gauss (hf : w.HasSeries r f F)
    (h : ∀ x ∈ w.disc r, w.v (f x) ≤ B) : w.Gauss r F B :=
  ⟨hf.converges, fun _ hx => by rw [hf.sum_eq hx]; exact h _ hx⟩

/-! ### Monomials -/

section
variable {R : Type*} [CommMonoid R]

/-- Evaluation of a monomial. -/
def monomialValue (d : ι →₀ ℕ) (x : ι → R) : R :=
  d.prod fun i n => x i ^ n

variable (d : ι →₀ ℕ)

lemma monomialValue_mul (x y : ι → R) :
    monomialValue d (fun i => x i * y i) = monomialValue d x * monomialValue d y := by
  simp only [monomialValue, mul_pow, Finsupp.prod_mul]

lemma monomialValue_const (a : R) :
    monomialValue d (fun _ => a) = a ^ d.degree := by
  simp [monomialValue, Finsupp.prod, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]

lemma monomialValue_pos (hr : ∀ i, 0 < r i) : 0 < monomialValue d r :=
  Finset.prod_pos fun _ _ => pow_pos (hr _) _

lemma monomialValue_nonneg (hr : ∀ i, 0 ≤ r i) : 0 ≤ monomialValue d r :=
  Finset.prod_nonneg fun _ _ => pow_nonneg (hr _) _

lemma monomialValue_mono (hr : ∀ i, 0 ≤ r i) (h : r ≤ s) :
    monomialValue d r ≤ monomialValue d s :=
  Finset.prod_le_prod₀ (fun _ _ => pow_nonneg (hr _) _)
    fun _ _ => pow_le_pow_left₀ (hr _) (h _) _

lemma v_monomialValue (w : World) (x : ι → ℂ) :
    w.v (monomialValue d x) = monomialValue d (fun i => w.v (x i)) := by
  simp [monomialValue, Finsupp.prod]

lemma v_monomialValue_le (hx : x ∈ w.cdisc r) :
    w.v (monomialValue d x) ≤ monomialValue d r := by
  rw [v_monomialValue]
  exact monomialValue_mono d (fun _ => w.v.nonneg _) hx

end

lemma sums_iff {a : ℂ} :
    w.Sums F x a ↔ w.HasSum (fun d => coeff d F * monomialValue d x) a :=
  Iff.rfl

variable (w)

/-- Finite support sums. -/
lemma hasSum_finite {α : Type*} (u : α → ℂ) (s : Finset α)
    (h : ∀ i ∉ s, u i = 0) : w.HasSum u (∑ i ∈ s, u i) := by
  refine fun _ he => ⟨s, fun _ ht => ?_⟩
  rw [← Finset.sum_subset ht (fun i _ => h i)]
  simpa using he.le

lemma sums_zero_arg (F : MvPowerSeries ι ℂ) :
    w.Sums F 0 (constantCoeff F) := by
  classical
  rw [sums_iff]
  let u (d : ι →₀ ℕ) := coeff d F * monomialValue d (0 : ι → ℂ)
  have : constantCoeff F = ∑ d ∈ ({0} : Finset _), u d := by simp [u, monomialValue]
  rw [this]
  refine w.hasSum_finite u _ fun d hd => ?_
  have hd' : d.degree ≠ 0 := by simpa [Finsupp.degree_eq_zero_iff] using hd
  dsimp only [u]
  rw [show (0 : ι → ℂ) = fun _ => 0 from rfl, monomialValue_const, zero_pow hd', mul_zero]

@[simp] lemma sum_apply_zero (F : MvPowerSeries ι ℂ) :
    w.sum F 0 = constantCoeff F :=
  (w.sums_zero_arg F).eq

lemma HasSeries.constantCoeff {w : World} (hf : w.HasSeries r f F) (hr : ∀ i, 0 < r i) :
    constantCoeff F = f 0 := by
  simpa using hf.sum_eq (w.zero_mem_disc hr)

/-! ### Polynomials -/

lemma sums_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    w.Sums p x (p.eval x) := by
  rw [sums_iff, MvPolynomial.eval_eq]
  refine w.hasSum_finite _ _ fun d hd => ?_
  have : p.coeff d = 0 := by simpa using hd
  simp [this]

lemma sum_poly (p : MvPolynomial ι ℂ) (x : ι → ℂ) :
    w.sum p x = p.eval x :=
  (w.sums_poly p x).eq

variable (r)

lemma hasSeries_poly (p : MvPolynomial ι ℂ) :
    w.HasSeries r (fun x => p.eval x) p :=
  fun _ _ => w.sums_poly _ _

lemma converges_poly (p : MvPolynomial ι ℂ) : w.Converges r p :=
  (w.hasSeries_poly r p).converges

lemma polyApprox_poly (S : Set (ι → ℂ)) (p : MvPolynomial ι ℂ) :
    w.PolyApprox S (fun x => p.eval x) :=
  fun _ he => ⟨p, fun _ _ => by simpa using he.le⟩

lemma analytic_poly (p : MvPolynomial ι ℂ) :
    w.Analytic r (fun x => p.eval x) :=
  fun _ _ => w.polyApprox_poly _ _

@[simp] lemma sum_zero (x : ι → ℂ) :
    w.sum 0 x = 0 := by
  simpa using w.sum_poly 0 x

lemma hasSeries_zero : w.HasSeries r (fun _ => 0) 0 := by
  simpa using w.hasSeries_poly r 0

lemma converges_zero : w.Converges r 0 :=
  (w.hasSeries_zero r).converges

lemma gauss_zero : w.Gauss r 0 0 :=
  (w.hasSeries_zero r).gauss fun _ _ => by simp

lemma analytic_zero : w.Analytic r (fun _ => 0) := by
  simpa using w.analytic_poly r 0

@[simp] lemma sum_one (x : ι → ℂ) :
    w.sum 1 x = 1 := by
  simpa using w.sum_poly 1 x

lemma hasSeries_one : w.HasSeries r (fun _ => 1) 1 := by
  simpa using w.hasSeries_poly r 1

lemma converges_one : w.Converges r 1 :=
  (w.hasSeries_one r).converges

lemma gauss_one : w.Gauss r 1 1 :=
  (w.hasSeries_one r).gauss fun _ _ => by simp

lemma analytic_one : w.Analytic r (fun _ => 1) := by
  simpa using w.analytic_poly r 1

@[simp] lemma sum_C (c : ℂ) (x : ι → ℂ) :
    w.sum (C c) x = c := by
  simpa using w.sum_poly (MvPolynomial.C c) x

lemma hasSeries_C (c : ℂ) : w.HasSeries r (fun _ => c) (C c) := by
  simpa using w.hasSeries_poly r (MvPolynomial.C c)

lemma converges_C (c : ℂ) : w.Converges r (C c) :=
  (w.hasSeries_C r c).converges

lemma gauss_C (c : ℂ) : w.Gauss r (C c) (w.v c) :=
  (w.hasSeries_C r c).gauss fun _ _ => le_rfl

lemma analytic_const (c : ℂ) : w.Analytic r (fun _ => c) := by
  simpa using w.analytic_poly r (MvPolynomial.C c)

@[simp] lemma sum_X (i : ι) (x : ι → ℂ) :
    w.sum (X i) x = x i := by
  simpa using w.sum_poly (MvPolynomial.X i) x

lemma hasSeries_X (i : ι) : w.HasSeries r (fun x => x i) (X i) := by
  simpa using w.hasSeries_poly r (MvPolynomial.X i)

lemma converges_X (i : ι) : w.Converges r (X i) :=
  (w.hasSeries_X r i).converges

lemma gauss_X (i : ι) : w.Gauss r (X i) (r i) :=
  (w.hasSeries_X r i).gauss fun _ hx => (hx i).le

lemma analytic_apply (i : ι) : w.Analytic r (fun x => x i) := by
  simpa using w.analytic_poly r (MvPolynomial.X i)

end OAI.NumberTheory.RankCircuits.EC.World
