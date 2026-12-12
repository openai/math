module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympTools
public import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Combinatorics.SetFamily.Shatter

/-!
# Some combinatorial tools for the ray argument

* A selection principle to get savings on a whole weighted sum by
  controlling some group averages.
* Pigeonholing by codes.
* Few sign patterns.
* Sparse approximation (deterministic sampling).

These will be used for the part of the argument that encodes
the responses to a variety of probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray

open Finset Real Ultra
open scoped BigOperators

variable {α : Type*} {β : Type*} {ι : Type*}

/-! ## Selection principle -/

/-- Think of C as allowing subpower losses and D polynomial losses (in a
logarithmic scale). To bound a weighted sum, one can focus on a *large*
group of terms with controlled auxiliary cost. Within that group, one
is allowed to pass to a smaller nonempty subgroup when proving a saving
in the (unweighted) average.

Indeed, were there no overall saving, we could choose a large group with
all biases pointed the same way and no term saving.
-/
theorem saving_groups {C : Cut} {V : Fam ℝ} {s : Fam (Finset α)} {w f : Fam (α → ℝ)}
    (D : Cut) (M : Fam ℝ) (g : Fam (α → ℝ))
    (cd : C ≤ D)
    (pos : Ev (0 < V)) (nn : Ev (∀ a ∈ s, 0 ≤ w a ∧ 0 ≤ g a))
    (bounds : ∀ a : Fam α, Ev (a ∈ s) → w a ≪[D] M ∧ f a ≪[D] 1)
    (total : ∑ a ∈ s, w a ≪[C] V)
    (budget : ∑ a ∈ s, g a ≪[D] V)
    (localize : ∀ t : Fam (Finset α), Ev (t ⊆ s) →
      V ≪[D] #t * M →
      (∀ a : Fam α, Ev (a ∈ t) → g a ≪[D] w a) →
      ∃ u : Fam (Finset α), Ev (u ⊆ t) ∧ Ev u.Nonempty ∧
        𝔼 a ∈ u, f a ≪≪[C] 1) :
    ∑ a ∈ s, w a * f a ≪≪[C] V := by
  by_contra hf
  -- Align biases by multiplying by the target sum F.
  let F : Fam ℝ := ∑ a ∈ s, w a * f a
  have big : V ≪[C] F := not_saving.mp hf
  let A : Fam ℝ := F^2 / 4 / (V + ∑ a ∈ s, w a)
  let B : Fam ℝ := F^2 / 4 / (V + ∑ a ∈ s, g a)
  have wn : Ev (0 ≤ ∑ a ∈ s, w a) :=
    nn.mono fun _ hi => sum_nonneg fun _ ha => (hi _ ha).1
  have gn : Ev (0 ≤ ∑ a ∈ s, g a) :=
    nn.mono fun _ hi => sum_nonneg fun _ ha => (hi _ ha).2
  have hp : Ev (0 < A ∧ 0 < B) := by
    rw [ev_and]
    constructor
    all_goals price [big,pos,wn,gn] unfold [A,B]
  have a_size : F ≪[C] A := by price [big,pos,total,wn] unfold [A]
  have b_size : F ≪[D] B := by price [big,pos,cd,budget,gn] unfold [B]

  let t : Fam (Finset α) := {a ∈ s | A * w a + B * g a < F * (w a * f a)}
  have sub : Ev (t ⊆ s) := always fun he => (mem_filter.mp he).1
  have mass : Ev (F^2 / 2 ≤ F * ∑ a ∈ t, w a * f a) := by
    filter_upwards [nn,pos,hp,wn,gn] with i hi hv hpos hw hg
    calc
      _ ≤ F * F - (A * ∑ a ∈ s, w a) - (B * ∑ a ∈ s, g a) := by
        have ha : A * (V + ∑ a ∈ s, w a) = F ^ 2 / 4 := div_mul_cancel₀ _ (by positivity)
        have hb : B * (V + ∑ a ∈ s, g a) = F ^ 2 / 4 := div_mul_cancel₀ _ (by positivity)
        linarith only [ha,hb,mul_pos hpos.1 hv,mul_pos hpos.2 hv]
      _ ≤ _ := by
        change F * (∑ a ∈ s, w a * f a) - _ - _ ≤ _
        rw [mul_sum,mul_sum,mul_sum, ← sum_sub_distrib, ← sum_sub_distrib,
          mul_sum]
        unfold t
        rw [sum_filter]
        apply sum_le_sum
        intro a ha
        split
        · exact (sub_le_self _ (mul_nonneg hpos.2.le (hi a ha).2)).trans
            (sub_le_self _ (mul_nonneg hpos.1.le (hi a ha).1))
        · rename_i hnot
          linarith only [hnot]
  have total_t : V ≪[D] #t * M := by
    apply price_via (∑ a ∈ t, w a * f a)
    · price [mass,big,pos,cd]
    apply price_sum_const
    intro a ha
    price [bounds a ((sub.and ha).mono fun _ hx => hx.1 hx.2)]
  have cheap (a : Fam α) (ha : Ev (a ∈ t)) : g a ≪[D] w a := by
    have hs : Ev (a ∈ s) := (sub.and ha).mono fun _ hx => hx.1 hx.2
    price [ha.mono (fun _ hi => (mem_filter.mp hi).2), (nn.and hs).mono
      (fun _ hi => hi.1 _ hi.2), hp, b_size, bounds a hs]

  -- But then no sub-average saves.
  obtain ⟨u,hu,ne,save⟩ := localize t sub total_t cheap
  have h : Ev (A ≤ F * (𝔼 a ∈ u, f a)) := by
    filter_upwards [hu,ne,nn,hp] with i hi hn hm hpos
    rw [mul_expect]
    apply le_expect hn
    intro a ha
    obtain ⟨hs,h⟩ := mem_filter.mp (hi ha)
    have h' := (le_add_of_nonneg_right (mul_nonneg hpos.2.le (hm _ hs).2)).trans_lt h
    rw [mul_left_comm F, mul_comm A] at h'
    exact (lt_of_mul_lt_mul_left h' (hm _ hs).1).le
  price [save,h,a_size,hp]

theorem pigeonhole (s : Finset α) (hs : s.Nonempty) (codes : Finset β)
    (R : α → β → Prop) (h : ∀ a ∈ s, ∃ b ∈ codes, R a b) :
    ∃ u ⊆ s, #s ≤ #codes * #u ∧ ∃ b ∈ codes, ∀ a ∈ u, R a b := by
  classical
  let t (b : β) := {a ∈ s | R a b}
  have cov : s ⊆ codes.biUnion t := by
    intro a ha
    obtain ⟨b,hb,hR⟩ := h a ha
    exact mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨ha,hR⟩⟩
  have ne : codes.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    obtain ⟨b,hb,_⟩ := h a ha
    exact ⟨b,hb⟩
  obtain ⟨b,hb,hmax⟩ := exists_max_image codes (fun b => #(t b)) ne
  refine ⟨t b,filter_subset ..,?_,b,hb,fun _ ha => (mem_filter.mp ha).2⟩
  exact (card_le_card cov).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ hmax))

/-- A group can be pigeonholed to a common code without a saving
in its size (if the code count is cheap). -/
theorem thin {C : Cut} {s : Fam (Finset α)} (hs : Ev s.Nonempty)
    (codes : Fam (Finset β)) (R : Fam (α → β → Prop))
    (cost : ↑(#codes) ≪[C] 1)
    (h : Ev (∀ a ∈ s, ∃ b ∈ codes, R a b)) :
    ∃ u : Fam (Finset α), Ev (u ⊆ s) ∧
      ↑(#s) ≪[C] ↑(#u) ∧ Ev (∃ b ∈ codes, ∀ a ∈ u, R a b) := by
  obtain ⟨u,hu⟩ := ev_exists.mp ((hs.and h).mono fun _ hi => pigeonhole _ hi.1 _ _ hi.2)
  rw [ev_and, ev_and] at hu
  refine ⟨u,hu.1,?_,hu.2.2⟩
  have size := cast_le hu.2.1
  simp only [Nat.cast_mul] at size
  price [size,cost]

/-! ## Polynomially many sign patterns -/

section

open scoped Classical
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Strict linear threshold patterns. -/
def patterns (s : Finset α) (v : α → E) : Finset (Finset α) :=
  {t ∈ s.powerset | ∃ L : E →ₗ[ℝ] ℝ, t = {i ∈ s | 0 < L (v i)}}

private theorem patterns_shatter {s t : Finset α} {v : α → E}
    (h : (patterns s v).Shatters t) :
    t ⊆ s ∧ LinearIndepOn ℝ v t := by
  have sub : t ⊆ s := by
    obtain ⟨u,hu,hsub⟩ := h.exists_superset
    exact hsub.trans (mem_powerset.mp (mem_filter.mp hu).1)
  refine ⟨sub, linearIndepOn_finset_iff.mpr ?_⟩
  -- Separate positive and nonpositive weights.
  have np (f : α → ℝ) (hf : ∑ i ∈ t, f i • v i = 0) (j : α) (hj : j ∈ t) : f j ≤ 0 := by
    obtain ⟨u,hu,eq⟩ := h (filter_subset (fun i => 0 < f i) t)
    obtain ⟨_,L,rfl⟩ := mem_filter.mp hu
    have sign (i : α) (hi : i ∈ t) : 0 < L (v i) ↔ 0 < f i := by
      simpa [hi, sub hi] using (Finset.ext_iff.mp eq i)
    have total := congrArg L hf
    simp only [map_sum, map_smul, smul_eq_mul, map_zero] at total
    by_contra! hj'
    have nn (i) (hi : i ∈ t) : 0 ≤ f i * L (v i) := by
      by_cases he : 0 < f i
      · exact mul_nonneg he.le ((sign i hi).mpr he).le
      · exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp he)
          (not_lt.mp (mt (sign i hi).mp he))
    exact (mul_pos hj' ((sign j hj).mpr hj')).not_ge
      ((single_le_sum nn hj).trans_eq total)
  intro f hf j hj
  exact le_antisymm (np f hf j hj)
    (neg_nonpos.mp (np (fun i => - f i) (by simp [hf]) j hj))

theorem patterns_bound [Module.Finite ℝ E] (s : Finset α) (v : α → E) :
    #(patterns s v) ≤ (Module.finrank ℝ E + 1) * (#s + 1) ^ Module.finrank ℝ E := by
  let d := Module.finrank ℝ E
  have sub : (patterns s v).shatterer ⊆ (range (d+1)).biUnion (fun j => s.powersetCard j) := by
    intro t ht
    obtain ⟨ts,hli⟩ := patterns_shatter (mem_shatterer.mp ht)
    have hd : #t ≤ d := by
      simpa using LinearIndependent.fintype_card_le_finrank hli
    exact mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le hd),
      mem_powersetCard.mpr ⟨ts,rfl⟩⟩
  apply (card_le_card_shatterer _).trans
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _j ∈ range (d+1), (#s + 1) ^ d := by
      apply sum_le_sum
      intro j hj
      rw [card_powersetCard]
      apply (Nat.choose_le_pow ..).trans
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ (mem_range.mp hj)))
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

theorem mem_patterns (s : Finset α) (v : α → E) (L : E →ₗ[ℝ] ℝ) (x : ℝ) :
    {i ∈ s | x < L (v i)} ∈ patterns s (fun i => (v i, (1:ℝ))) := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..),
    L.coprod ((-x) • LinearMap.id), ?_⟩
  simp [LinearMap.coprod_apply]

variable (ι) [Fintype ι]

/-- A list of all possible feasible sets for an axis box test after a
linear map. -/
def boxPatterns (s : Finset α) (v : α → E) : Finset (Finset α) :=
  let P := patterns s (fun i => (v i, (1:ℝ)))
  (Fintype.piFinset fun _ : ι => P ×ˢ P).image
    (fun p => {a ∈ s | ∀ i, a ∈ (p i).1 ∧ a ∉ (p i).2})

theorem boxPatterns_bound [Module.Finite ℝ E] (s : Finset α) (v : α → E) :
    let d := Module.finrank ℝ E
    #(boxPatterns ι s v) ≤
      (((d + 2) * (#s + 1) ^ (d + 1)) ^ 2) ^ Fintype.card ι := by
  intro d
  apply card_image_le.trans
  rw [Fintype.card_piFinset, prod_const, card_product, card_univ, ← pow_two]
  apply Nat.pow_le_pow_left
  apply Nat.pow_le_pow_left
  apply (patterns_bound ..).trans
  rw [Module.finrank_prod, Module.finrank_self]

variable {ι}

theorem mem_boxPatterns (s : Finset α) (v : α → E)
    (L : ι → E →ₗ[ℝ] ℝ) (x y : ι → ℝ) :
    {a ∈ s | ∀ i, L i (v a) ∈ Set.Ioc (x i) (y i)} ∈ boxPatterns ι s v := by
  refine mem_image.mpr ⟨fun i =>
    ({a ∈ s | x i < L i (v a)}, {a ∈ s | y i < L i (v a)}),
    Fintype.mem_piFinset.mpr fun i =>
      mem_product.mpr ⟨mem_patterns .., mem_patterns ..⟩, ?_⟩
  ext a
  rw [mem_filter, mem_filter]
  apply and_congr_right
  intro ha
  simp [ha]

end

/-! ## Sparse approximation

A finite sampling lemma. Use a product potential of expectation 1 for
each probe and choice of sign; no measure theory needed.
-/

private theorem log_step {δ x : ℝ} (hδ : δ ≤ 1/2) (hx : |x| ≤ δ) :
    x - 2*δ^2 ≤ log (1+x) := by
  have lo : 1/2 ≤ 1+x := by linarith [(abs_le.mp hx).1]
  have pos : 0 < 1+x := by linarith
  apply le_trans _ (one_sub_inv_le_log_of_pos pos)
  apply (mul_le_mul_iff_left₀ pos).mp
  rw [sub_mul 1, inv_mul_cancel₀ pos.ne']
  have hsq : x^2 ≤ δ^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
  linarith [mul_le_mul_of_nonneg_left lo (sq_nonneg δ)]

private theorem sample_one_sided {s : Finset α} (hs : s.Nonempty)
    {n : ℕ} (hn : n ≠ 0) (t : Finset β)
    (x : α → β → ℝ) (δ : ℝ) (hδ : δ ≤ 1/2)
    (size : log (#t) ≤ n * δ^2)
    (bound : ∀ a ∈ s, ∀ j ∈ t, |x a j| ≤ δ)
    (center : ∀ j ∈ t, 𝔼 a ∈ s, x a j = 0) :
    ∃ p : Fin n → α, (∀ i, p i ∈ s) ∧ ∀ j ∈ t, 𝔼 i, x (p i) j ≤ 3 * δ^2 := by
  let S := Fintype.piFinset (fun _ : Fin n => s)
  have ne : S.Nonempty := by
    obtain ⟨a,ha⟩ := hs
    exact ⟨fun _ => a, Fintype.mem_piFinset.mpr fun _ => ha⟩
  have cost : 𝔼 p ∈ S, ∑ j ∈ t, ∏ i, (1+x (p i) j) = #t := by
    rw [expect_sum_comm]
    calc
      _ = ∑ _j ∈ t, (1:ℝ) := by
        refine sum_congr rfl fun j hj => ?_
        rw [← expect_pow s (fun a => 1+x a j) n, expect_add_distrib, center j hj,
          expect_const hs, add_zero, one_pow]
      _ = _ := by simp
  obtain ⟨p,hp,cheap⟩ := exists_le_of_expect_le ne cost.le
  have mem := Fintype.mem_piFinset.mp hp
  refine ⟨p,mem,?_⟩
  have pos (j) (hj : j ∈ t) (i) : 0 < 1+x (p i) j := by
    linarith [(abs_le.mp (bound _ (mem i) _ hj)).1]
  intro j hj
  have key : ∑ i, (x (p i) j - 2 * δ^2) ≤ (n:ℝ) * δ^2 := by
    calc
      _ ≤ ∑ i, log (1+x (p i) j) :=
        sum_le_sum fun i _ => log_step hδ (bound _ (mem i) _ hj)
      _ ≤ log (#t) := by
        rw [← log_prod (fun i _ => (pos j hj i).ne')]
        apply log_le_log (prod_pos (fun i _ => pos j hj i))
        exact le_trans (single_le_sum (fun k hk =>
          prod_nonneg fun i _ => (pos k hk i).le) hj) cheap
      _ ≤ _ := size
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at key
  rw [expect_eq_sum_div_card, card_univ, Fintype.card_fin,
    div_le_iff₀ (by positivity : 0 < (n:ℝ))]
  linarith only [key]

open scoped Classical in
/-- Codebook for means of signals. -/
def book (pool : Finset (β → ℝ)) (n : ℕ) : Finset (β → ℝ) :=
  (Fintype.piFinset fun _ : Fin n => pool).image (fun w j => 𝔼 i, w i j)

theorem book_card (pool : Finset (β → ℝ)) (n : ℕ) :
    #(book pool n) ≤ #pool ^ n := by
  classical
  unfold book
  apply card_image_le.trans
  simp [Fintype.card_piFinset]

/-- A mean can be approximately encoded, with sample size only logarithmic
in number of probes (for fixed relative precision). -/
theorem encode {s : Finset α} (hs : s.Nonempty) {pool : Finset (β → ℝ)}
    {n : ℕ} (hn : n ≠ 0) (t : Finset β)
    {T δ : ℝ} (hT : 0 < T) (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (size : log (2 * (#t:ℝ)) ≤ n * δ^2)
    (f : α → β → ℝ) (hf : ∀ a ∈ s, f a ∈ pool)
    (bound : ∀ a ∈ s, ∀ j ∈ t, f a j ∈ Set.Icc 0 T) :
    ∃ g ∈ book pool n, ∀ j ∈ t, |g j - 𝔼 a ∈ s, f a j| ≤ 3*δ*T := by
  classical
  let μ (j : β) := 𝔼 a ∈ s, f a j
  let c (b : Bool) := if b then δ/T else -(δ/T)
  let probes := (univ : Finset Bool) ×ˢ t
  have dev (a) (ha : a ∈ s) (q : Bool × β) (hq : q ∈ probes) :
      |c q.1 * (f a q.2 - μ q.2)| ≤ δ := by
    have ht := (mem_product.mp hq).2
    have lo : 0 ≤ μ q.2 := expect_nonneg fun _ hi => (bound _ hi _ ht).1
    have hi : μ q.2 ≤ T := expect_le hs fun _ hi => (bound _ hi _ ht).2
    have hd : |f a q.2 - μ q.2| ≤ T := by
      obtain ⟨_,_⟩ := bound _ ha _ ht
      rw [abs_le]; constructor <;> linarith
    rw [abs_mul, show |c q.1| = δ/T by
      unfold c; split
      · exact abs_of_pos (by positivity)
      · rw [abs_neg, abs_of_pos (by positivity)]]
    exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (div_mul_cancel₀ _ hT.ne')
  obtain ⟨p,hp,h⟩ := sample_one_sided hs hn probes
    (fun a q => c q.1 * (f a q.2 - μ q.2))
    δ hδ' (by simpa [probes]) dev
    (by intro q _; simp [← mul_expect, expect_sub_distrib, expect_const hs, μ])
  refine ⟨fun j => 𝔼 i, f (p i) j,
    mem_image.mpr ⟨fun i => f (p i), Fintype.mem_piFinset.mpr (fun i => hf _ (hp i)), rfl⟩,
    ?_⟩
  let : NeZero n := ⟨hn⟩
  intro j hj
  simp only [← mul_expect, expect_sub_distrib, Fintype.expect_const] at h
  apply (mul_le_mul_iff_right₀ (div_pos hδ hT)).mp
  rw [show δ/T * (3*δ*T) = 3*δ^2 by field_simp]
  rw [← abs_of_pos (div_pos hδ hT), ← abs_mul, abs_le]
  constructor
  · rw [neg_le, ← neg_mul]
    exact h (false,j) (mem_product.mpr ⟨mem_univ _,hj⟩)
  · exact h (true,j) (mem_product.mpr ⟨mem_univ _,hj⟩)

/-! ### Coding consequence in asymptotic form -/

theorem thin_means {N R T : Fam ℝ} (hN : Large N) (hR : Large R)
    (scale : log R ≪[subpower (log N)] log N ^ (1/4:ℝ))
    {s : Fam (Finset ι)} (hne : Ev s.Nonempty)
    (pool : Fam (Finset (β → ℝ))) (probes : Fam (Finset β))
    (samples : Fam (ι → Finset α)) (f : Fam (ι → α → β → ℝ))
    (hpool : ↑(#pool) ≪[power R] 1) (hprobe : ↑(#probes) ≪[power R] 1)
    (hT : Ev (0 < T)) (limit : T ≪≪[subpower (log N)] log N ^ (1/16:ℝ))
    (hf : Ev (∀ i ∈ s, (samples i).Nonempty ∧ ∀ a ∈ samples i,
      f i a ∈ pool ∧ ∀ p ∈ probes, f i a p ∈ Set.Icc 0 T)) :
    ∃ u : Fam (Finset ι), Ev (u ⊆ s) ∧
      ↑(#s) ≪[subpower N] ↑(#u) ∧
      ∀ i j : Fam ι, ∀ p : Fam β, Ev (i ∈ u) → Ev (j ∈ u) → Ev (p ∈ probes) →
        (𝔼 a ∈ samples i, f i a p) - (𝔼 a ∈ samples j, f j a p)
          ≪≪[subpower (log N)] 1 := by
  let n : Fam ℕ := ⌈log N ^ (1/2:ℝ)⌉₊
  let δ : Fam ℝ := log N ^ (-1/16:ℝ)
  have ns : ↑n ≍[base] log N ^ (1/2:ℝ) := comparable_ceil (by price [hN.log])
  have hn : Ev (n ≠ 0) := by
    have : Ev ((n:ℝ) ≠ 0) := by price [hN.log,ns]
    simpa using this
  have hd : Ev (0 < δ) := by price [hN.log] unfold [δ]
  have hd' : Ev (δ ≤ 1/2) := by price [hN.log] unfold [δ]

  have size : Ev (log (2 * (#probes:ℝ)) ≤ n * δ^2) := by
    by_cases he : Ev (#probes = 0)
    · filter_upwards [he] with _ he
      simp only [he, Nat.cast_zero, mul_zero, log_zero]
      positivity
    · have lb := cast_one_le (ev_not.mpr he)
      have l : log (2 * (#probes:ℝ)) ≪[base] log R :=
        log_price hR (by price [lb,hprobe])
      price [l,scale,hN.log,ns] unfold [δ]

  have costs : ↑(#(book pool n)) ≪[subpower N] 1 := by
    have ub : Ev ((#(book pool n):ℝ) ≤ ((#pool:ℝ)+1)^n) := by
      apply always
      intro
      apply le_trans (Nat.cast_le.mpr (book_card _ _))
      rw [Nat.cast_pow]
      gcongr; linarith
    apply (price_of_nonneg (always (Nat.cast_nonneg _)) ub).trans
    apply And.left
    apply (subpower_logs hN).mpr
    have l : log ((#pool:ℝ)+1) ≪[base] log R :=
      log_price hR (by price [hpool])
    exact ⟨by price, by price [l,always (log_pow ((#pool:ℝ)+1) n),ns,hN.log,scale]⟩

  obtain ⟨u,sub,count,same⟩ := thin hne (book pool n)
    (fun i g => ∀ p ∈ probes, |g p - 𝔼 a ∈ samples i, f i a p| ≤ 3*δ*T) costs (by
      filter_upwards [hn,hT,hd,hd',size,hf] with _ hn0 hp hp' hp'' sz h i hi
      exact encode (h i hi).1 hn0 probes hp hp' hp'' sz (f i)
        (fun a ha => ((h i hi).2 a ha).1) (fun a ha => ((h i hi).2 a ha).2))
  refine ⟨u,sub,count,fun i j p hi hj hp => ?_⟩
  have le : Ev (|(𝔼 a ∈ samples i, f i a p) - (𝔼 a ∈ samples j, f j a p)| ≤
      2 * (3*δ*T)) := by
    filter_upwards [same,hi,hj,hp] with _ hs hi hj hp
    obtain ⟨g,_,hg⟩ := hs
    rw [two_mul]
    exact (abs_sub_le _ (g p) _).trans (add_le_add
      ((abs_sub_comm ..).trans_le (hg i hi p hp)) (hg j hj p hp))
  price [le,hN.log,limit] unfold [δ]

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray
