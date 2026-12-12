module

public import OAI.NumberTheory.Transcendence.Tensor.Flat.Profile

/-!
# Cold score extension of a plane price

Towards Schanuel, following MH §B7 “Scored tensors and the cold wire”.
Here we extend the Tensor.Flat.Profile API for scores.

Scores on a tensor format are just a function of the index. We
particularly want scores that are sums of per-leg contributions
(`IsScore`). For flexibility some definitions don't require `IsScore`.

Main prices:

* `rate`: exponential units, like Profile's `ρ`. Pairing be much less
  than one even on nonzero tensors (negative scores).
* `fee`: evaluated on **nonzero** tensors, the natural logarithm,
  i.e. MH's H⁎.

Scores are in nats. Beware `Profile.log` in bits.
`Profile.overhead` on a finite set of sites is the temperature/width
parameter, i.e. price in bits of one shared bit. So sharp (direct) sum
rules should use exponent inverse-overhead on exponential prices;
coarse sum incurs fee increment at most overhead × log (term count).

We formulate the sector supremum using all pure masks (and score lower
bounds on the mask's support) for simplicity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Tensor Tensor.Flat
open scoped Classical

variable {S X Y : Type}

/-! ### Scores -/

/-- Additive score: sum of per-site contributions (and a constant). -/
def IsScore (L : Layout S X) (s : X → ℝ) : Prop :=
  L.Pure (fun x => Multiplicative.ofAdd (s x))

/-- Scores at a power. -/
abbrev total (s : X → ℝ) (n : ℕ) : (Fin n → X) → ℝ := fun x => ∑ i, s (x i)

namespace IsScore

open Multiplicative
variable {L : Layout S X} {M : Layout S Y} {s : X → ℝ}

theorem const (L : Layout S X) (c : ℝ) : IsScore L (fun _ => c) :=
  L.pure_const _

theorem zero (L : Layout S X) : IsScore L 0 := const L 0

theorem of_at {a : S} (h : L.At a s) : IsScore L s :=
  (h.then_apply ofAdd).pure

theorem atom (a : S) (s : X → ℝ) : IsScore (Layout.atom a X) s :=
  of_at (Layout.at_atom a s)

theorem congr (hs : IsScore L s) {t} (h : ∀ x, s x = t x) : IsScore L t :=
  funext h ▸ hs

theorem add (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x + t x) :=
  Layout.Pure.mul hs ht

theorem mul (hs : IsScore L s) (c : ℝ) : IsScore L (fun x => c * s x) :=
  Layout.Pure.hom hs
    (⟨⟨fun x => ofAdd (c * x.toAdd), by simp⟩, by simp [mul_add]⟩ :
      Multiplicative ℝ →* Multiplicative ℝ)

theorem neg (hs : IsScore L s) : IsScore L (fun x => -s x) :=
  (hs.mul (-1)).congr (fun _ => neg_one_mul _)

theorem sub (hs : IsScore L s) {t} (ht : IsScore L t) :
    IsScore L (fun x => s x - t x) :=
  (hs.add ht.neg).congr (fun _ => (sub_eq_add_neg _ _).symm)

theorem finset_sum {I : Type*} {B : Finset I} {t : I → X → ℝ}
    (h : ∀ i ∈ B, IsScore L (t i)) :
    IsScore L (fun x => ∑ i ∈ B, t i x) :=
  (Layout.pure_prod h).congr fun _ => by simp

theorem sum {I : Type*} [Fintype I] {t : I → X → ℝ}
    (h : ∀ i, IsScore L (t i)) :
    IsScore L (fun x => ∑ i, t i x) :=
  finset_sum (fun i _ => h i)

theorem pull (hs : IsScore L s) {f : Y → X} (hf : M.Local L f) :
    IsScore M (fun y => s (f y)) :=
  Layout.Pure.pull (T := fun x => ofAdd (s x)) hs hf

theorem prod (hs : IsScore L s) {t} (ht : IsScore M t) :
    IsScore (L.prod M) (fun z => s z.1 + t z.2) :=
  Layout.Pure.tmul hs ht

theorem pi {I : Type} [Fintype I] {A : I → Type} {D : ∀ i, Layout S (A i)}
    {u : ∀ i, A i → ℝ} (h : ∀ i, IsScore (D i) (u i)) :
    IsScore (Layout.pi D) (fun x => ∑ i, u i (x i)) :=
  sum fun i => (h i).pull (Layout.local_eval D i)

theorem pow (hs : IsScore L s) (n : ℕ) : IsScore (L.pow n) (total s n) :=
  pi fun _ => hs

theorem map (hs : IsScore L s) {S' : Type} (f : S → S') : IsScore (L.map f) s :=
  Layout.Pure.map hs f

theorem factor (hs : IsScore L s) (A : Finset S) (hA : L.supp ⊆ A) :
    ∃ c : ℝ, ∃ f : S → X → ℝ, (∀ a, L.At a (f a)) ∧
      ∀ x, s x = c + ∑ a ∈ A, f a x := by
  obtain ⟨c, f, hf, he⟩ := Layout.Pure.factor hs A hA
  refine ⟨c.toAdd, fun a x => (f a x).toAdd, hf, fun x => ?_⟩
  simpa using congrArg toAdd (he x)

end IsScore

/-! ### Rates -/

/-- A price witnessed by a pure mask and lower bound on its scores. -/
def Hit (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  ∃ (M : X → ℂ) (c : ℝ), L.Pure M ∧
    (∀ x, M x ≠ 0 → c ≤ s x) ∧ r = v.ρ L (T * M) * Real.exp c

/-- Organization of lower bounds on `rate`. -/
def Bid (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ)
    (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ n : ℕ, 0 < n ∧ Hit v (L.pow n) (tpow T n) (total s n) (r ^ n)

/-- Exponential-unit cold price with scores. -/
def rate (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  sSup {r | Bid v L T s r}

/-- Cold price with scores, for use on **nonzero** tensors.
In natural logarithmic units. -/
def fee (v : Profile) (L : Layout Plane X) (T : X → ℂ) (s : X → ℝ) : ℝ :=
  Real.log (rate v L T s)

variable [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
variable {v : Profile} {L : Layout Plane X} {T : X → ℂ} {s : X → ℝ} {r : ℝ}

lemma Hit.nonneg (h : Hit v L T s r) : 0 ≤ r := by
  obtain ⟨M, c, -, -, rfl⟩ := h
  exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le

lemma Hit.bound (h : Hit v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨M, c, hM, hc, rfl⟩ := h
  by_cases hz : T * M = 0
  · rw [hz, v.zero, zero_mul]
    exact mul_nonneg (v.nonneg ..) (Real.exp_pos _).le
  obtain ⟨x, hx⟩ : ∃ x, (T * M) x ≠ 0 :=
    not_forall.mp fun e => hz (funext e)
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hx
  exact mul_le_mul (v.mono (Layout.res_mul _ hM))
    (Real.exp_le_exp.mpr ((hc x h2).trans (hb x h1)))
    (Real.exp_pos _).le (v.nonneg ..)

lemma Bid.bound (h : Bid v L T s r) {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    r ≤ v.ρ L T * Real.exp b := by
  obtain ⟨hr,n,hn,hb'⟩ := h
  apply (pow_le_pow_iff_left₀ hr (mul_nonneg (v.nonneg ..) (Real.exp_pos _).le) hn.ne').mp
  rw [mul_pow, ← v.pow, ← Real.exp_nat_mul]
  apply hb'.bound
  intro x hx
  simpa using (Finset.sum_le_sum fun i hi => hb _ (Finset.prod_ne_zero_iff.mp hx i hi))

lemma Hit.pi {I : Type} [Fintype I] {A : I → Type}
    [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
    {D : ∀ i, Layout Plane (A i)} {U : ∀ i, A i → ℂ} {t : ∀ i, A i → ℝ} {b : I → ℝ}
    (h : ∀ i, Hit v (D i) (U i) (t i) (b i)) :
    Hit v (Layout.pi D) (tpi U) (fun x => ∑ i, t i (x i)) (∏ i, b i) := by
  choose M c hM hc he using h
  refine ⟨tpi M, ∑ i, c i, Layout.pure_tpi hM, fun x hx => ?_, ?_⟩
  · exact Finset.sum_le_sum fun i hi => hc i _ (Finset.prod_ne_zero_iff.mp hx i hi)
  · have hh : tpi U * tpi M = tpi (fun i => U i * M i) := by
      ext x; simp [Finset.prod_mul_distrib]
    rw [hh, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simp only [he]

lemma Hit.pow (h : Hit v L T s r) (n : ℕ) :
    Hit v (L.pow n) (tpow T n) (total s n) (r ^ n) := by
  simpa using Hit.pi fun (_ : Fin n) => h

lemma Hit.bid (h : Hit v L T s r) : Bid v L T s r :=
  ⟨h.nonneg, 1, by simp, h.pow _⟩

lemma Bid.le (h : Bid v L T s r) : r ≤ rate v L T s := by
  obtain ⟨x,hx⟩ := Finite.exists_max s
  exact le_csSup ⟨_, fun _ hr => Bid.bound hr (fun y _ => hx y)⟩ h

lemma Hit.le (h : Hit v L T s r) : r ≤ rate v L T s := h.bid.le

lemma Bid.zero : Bid v L T s 0 :=
  Hit.bid ⟨0, 0, L.pure_const _, fun _ h => (h rfl).elim, by rw [mul_zero, v.zero, zero_mul]⟩

lemma rate_le (h : ∀ a, Bid v L T s a → a ≤ r) : rate v L T s ≤ r :=
  csSup_le ⟨_, Bid.zero⟩ h

variable (v L T s)

lemma rate_nonneg : 0 ≤ rate v L T s := Bid.zero.le

lemma rate_le_of_bound {b} (hb : ∀ x, T x ≠ 0 → s x ≤ b) :
    rate v L T s ≤ v.ρ L T * Real.exp b :=
  rate_le fun _ hr => hr.bound hb

lemma mask_le_rate {M : X → ℂ} {c} (hM : L.Pure M) (hc : ∀ x, M x ≠ 0 → c ≤ s x) :
    v.ρ L (T * M) * Real.exp c ≤ rate v L T s :=
  Hit.le ⟨M, c, hM, hc, rfl⟩

lemma le_rate {b} (hb : ∀ x, b ≤ s x) : v.ρ L T * Real.exp b ≤ rate v L T s := by
  simpa using mask_le_rate v L T s (M := 1) (L.pure_const _) (fun x _ => hb x)

lemma entry_le_rate (x) (hx : T x ≠ 0) : Real.exp (s x) ≤ rate v L T s := by
  let M : X → ℂ := fun y => if y = x then 1 else 0
  have hM : L.Pure M := Layout.pure_eq L.local_id (L.local_const L x)
  refine le_trans ?_ (mask_le_rate v L T s (c := s x) hM ?_)
  · refine le_mul_of_one_le_left (Real.exp_pos _).le (v.one_le L ?_)
    intro h
    exact hx (by simpa [M] using congrFun h x)
  · simp [M]

lemma rate_const (c : ℝ) : rate v L T (fun _ => c) = v.ρ L T * Real.exp c :=
  le_antisymm (rate_le_of_bound v L T _ (fun _ _ => le_rfl)) (le_rate v L T _ (fun _ => le_rfl))

lemma rate_plain : rate v L T 0 = v.ρ L T :=
  (rate_const v L T 0).trans (by simp)

@[simp] lemma rate_zero : rate v L 0 s = 0 := by
  apply le_antisymm _ (rate_nonneg ..)
  exact (rate_le_of_bound v L 0 s (b := 0) (by simp)).trans (by rw [v.zero, zero_mul])

variable {T}
lemma rate_pos (h : T ≠ 0) : 0 < rate v L T s := by
  obtain ⟨x, hx⟩ : ∃ x, T x ≠ 0 := not_forall.mp (fun e => h (funext e))
  exact (Real.exp_pos _).trans_le (entry_le_rate v L T s x hx)

@[simp] lemma rate_eq_zero : rate v L T s = 0 ↔ T = 0 :=
  ⟨fun he => by_contra fun h => (rate_pos v L s h).ne' he, fun he => he ▸ rate_zero ..⟩

lemma exp_fee (h : T ≠ 0) : Real.exp (fee v L T s) = rate v L T s :=
  Real.exp_log (rate_pos v L s h)

variable {v L s} {M : Layout Plane Y} {U : Y → ℂ} {t : Y → ℝ}

lemma Hit.equiv (h : Hit v L T s r)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r := by
  obtain ⟨m,c,hm,hc,rfl⟩ := h
  refine ⟨_, c, hm.pull he, fun y hy => (ht y).symm ▸ hc _ hy, ?_⟩
  symm
  congr 1
  exact v.equiv e he (fun y => by simp [hU])

lemma Hit.equiv_iff
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    Hit v M U t r ↔ Hit v L T s r :=
  ⟨fun h => h.equiv e.symm he.symm (by simp [hU]) (by simp [ht]),
    fun h => h.equiv e he hU ht⟩

lemma rate_equiv (v : Profile)
    (e : Y ≃ X) (he : M.Local L e)
    (hU : ∀ y, U y = T (e y)) (ht : ∀ y, t y = s (e y)) :
    rate v M U t = rate v L T s := by
  unfold rate Bid
  congr 1
  ext r
  refine and_congr_right fun _ => exists_congr fun n => and_congr_right fun _ =>
    Hit.equiv_iff (Equiv.piCongrRight fun _ => e) (fun _ _ _ h i => he _ (h i)) ?_ ?_
  · simp [hU]
  · simp [total, ht]

lemma hit_pow_mul (m n : ℕ) :
    Hit v (L.pow (m*n)) (tpow T (m*n)) (total s (m*n)) r ↔
    Hit v ((L.pow n).pow m) (tpow (tpow T n) m) (total (total s n) m) r := by
  refine Hit.equiv_iff ((finProdFinEquiv.symm.arrowCongr (.refl _)).trans
    (Equiv.curry ..)) (fun _ _ _ h i j => h _) (fun x => ?_) (fun x => ?_)
  · simpa only [Fintype.prod_prod_type] using!
      (finProdFinEquiv.prod_comp (fun i => T (x i))).symm
  · simpa only [Fintype.sum_prod_type] using!
      (finProdFinEquiv.sum_comp (fun i => s (x i))).symm

lemma Hit.repeat {n : ℕ} (h : Hit v (L.pow n) (tpow T n) (total s n) (r ^ n))
    {m : ℕ} (hm : n ∣ m) :
    Hit v (L.pow m) (tpow T m) (total s m) (r ^ m) := by
  obtain ⟨k,rfl⟩ := hm
  rw [mul_comm n, hit_pow_mul, pow_mul']
  exact h.pow k

open Filter Topology

lemma rate_limit (v : Profile) (L : Layout Plane X) (T s) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 (rate v L T s)) ∧ ∀ n, Bid v L T s (a n) := by
  obtain ⟨a, -, ht, ha⟩ := exists_seq_tendsto_sSup (S := {r | Bid v L T s r})
    ⟨_,Bid.zero⟩ ⟨_,fun _ => Bid.le⟩
  exact ⟨a,ht,ha⟩

section Product
variable {I : Type} [Fintype I] {A : I → Type} [∀ i, Finite (A i)] [∀ i, Nonempty (A i)]
variable {D : ∀ i, Layout Plane (A i)} {V : ∀ i, A i → ℂ} {u : ∀ i, A i → ℝ}

lemma hit_transpose (n : ℕ) :
    Hit v ((Layout.pi D).pow n) (tpow (tpi V) n) (total (fun x => ∑ i, u i (x i)) n) r ↔
    Hit v (Layout.pi fun i => (D i).pow n) (tpi fun i => tpow (V i) n)
      (fun x => ∑ i, total (u i) n (x i)) r :=
  Hit.equiv_iff (Equiv.piComm _) (fun _ _ _ h i j => h j i)
   (fun _ => Finset.prod_comm) (fun _ => Finset.sum_comm)

lemma Bid.pi {b : I → ℝ} (h : ∀ i, Bid v (D i) (V i) (u i) (b i)) :
    Bid v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) (∏ i, b i) := by
  choose n hn he using fun i => (h i).2
  refine ⟨Finset.prod_nonneg (fun i _ => (h i).1), ∏ i, n i,
    Finset.prod_pos (fun i _ => hn i), ?_⟩
  rw [hit_transpose, ← Finset.prod_pow]
  exact Hit.pi fun i => (he i).repeat (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

variable (v D V u)
lemma le_rate_pi :
    ∏ i, rate v (D i) (V i) (u i) ≤
    rate v (Layout.pi D) (tpi V) (fun x => ∑ i, u i (x i)) := by
  choose a ht ha using fun i => rate_limit v (D i) (V i) (u i)
  exact le_of_tendsto (tendsto_finsetProd _ (fun i _ => ht i))
    (Eventually.of_forall fun n => (Bid.pi fun i => ha i n).le)

end Product

lemma rate_pow (v : Profile) (L : Layout Plane X) (T s) (n : ℕ) :
    rate v (L.pow n) (tpow T n) (total s n) = rate v L T s ^ n := by
  apply le_antisymm
  · rcases eq_or_ne n 0 with rfl | hn
    · apply le_trans (rate_le_of_bound v _ _ _ (b := 0) (by simp [total]))
      simp [v.pow]
    refine rate_le fun r ⟨hr,m,hm,he⟩ => ?_
    let a := r ^ (n : ℝ)⁻¹
    have ha : a ^ n = r := Real.rpow_inv_natCast_pow hr hn
    rw [← ha]
    refine pow_le_pow_left₀ (Real.rpow_nonneg hr _) (Bid.le ?_) _
    refine ⟨Real.rpow_nonneg hr _, m*n, mul_pos hm (Nat.pos_of_ne_zero hn), ?_⟩
    rw [hit_pow_mul, pow_mul', ha]; exact he
  · simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      using! le_rate_pi v (fun _ : Fin n => L) (fun _ => T) (fun _ => s)

section Sum
variable {I : Type} [Fintype I] {B : Finset Plane}

/-- Coarse sum estimate from word bounds. -/
lemma sum_words (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (h : ∀ n (f : Fin n → I),
      rate v (L.pow n) (Profile.word w f) (total s n) ≤ r ^ n) :
    rate v L (∑ i, w i) s ≤ r * 2 ^ (v.overhead B * bits I) := by
  cases isEmpty_or_nonempty I
  · rw [Finset.univ_eq_empty, Finset.sum_empty, rate_zero]; positivity
  refine rate_le fun a ⟨_,n,hn,M,c,hM,hc,he⟩ => ?_
  refine le_of_pow_le_pow_left₀ hn.ne' (by positivity) ?_
  rw [he, Profile.pow_words, Finset.sum_mul, mul_pow,
    ← Real.rpow_mul_natCast (by norm_num), mul_assoc]
  obtain ⟨f,hf⟩ := v.sum ((L.supp_pow n).trans hL) (fun f => Profile.word w f * M)
  apply le_trans (mul_le_mul_of_nonneg_right hf (Real.exp_pos _).le)
  rw [mul_right_comm, bits_fun, Nat.card_fin, mul_comm (n : ℝ)]
  gcongr
  exact (mask_le_rate _ _ _ _ hM hc).trans (h n f)

/-- Coarse upper estimate from a decomposition. No score additivity assumptions. -/
lemma rate_le_ticket (hL : L.supp ⊆ B) (w : I → X → ℂ) (hr : 0 ≤ r)
    (hw : ∑ i, w i = T)
    (h : ∀ i, ∃ c, (∀ x, w i x ≠ 0 → s x ≤ c) ∧ v.ρ L (w i) * Real.exp c ≤ r) :
    rate v L T s ≤ r * 2 ^ (v.overhead B * bits I) := by
  rw [← hw]
  choose c hc hp using h
  apply sum_words hL w hr
  intro n f
  refine le_trans (rate_le_of_bound _ _ _ _ (b := ∑ j, c (f j)) ?_) ?_
  · intro x hx
    exact Finset.sum_le_sum fun j hj => hc _ _ (Finset.prod_ne_zero_iff.mp hx j hj)
  · rw [Profile.word, Layout.pow, v.prod, Real.exp_sum, ← Finset.prod_mul_distrib]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun _ _ => mul_nonneg (v.nonneg ..) (Real.exp_pos _).le)
      (fun j _ => hp (f j))

end Sum
end OAI.NumberTheory.Transcendence.PeriodRelations.Score
