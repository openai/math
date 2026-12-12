module

public import OAI.NumberTheory.Transcendence.MixedTate.Interpolation.Residues

/-!
# Small noise, sieve, and coloring

We construct very small noise on the lattice so each translate is
exactly equidistributed modulo all positive integers ≤ `W²`. Also,
for a prime > Z the chance of dividing the norm is O(1/Z). These
properties are easy to arrange simultaneously, just by adding
independent samples.

Via shallow inclusion-exclusion, after restricting to rough points
we obtain a formula for the Fourier transform at low-order torsion,
uniform in the translate. This is a Ramanujan sum times a density
plus negligible error.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Interpolation

open CurvePeriods.Pair.Ultra Scales Filter Topology Finset NumberField

variable {F : Type} [Field F] [NumberField F]


/-! ## Noise -/

/-- Accumulate independent uniform classes. -/
def walk (F : Type) [Field F] [NumberField F] : ℕ → Law (𝓞 F)
  | 0 => Law.single 0
  | n+1 => (walk F n).bind fun x => (Haar F (n+1)).map (· + x)

omit [NumberField F] in
theorem Level.add {μ : Law (𝓞 F)} {n}
    (hμ : Level n μ) (ν : Law (𝓞 F)) :
    Level n (μ.bind (fun x => ν.map (· + x))) := by
  have e : μ.bind (fun x => ν.map (· + x)) = ν.bind (fun y => μ.map (· + y)) := by
    refine Law.ext_avg fun f => ?_
    simp only [Law.avg_bind, Law.avg_map]
    rw [Law.avg_comm]
    exact Law.avg_congr fun _ _ => Law.avg_congr fun _ _ => by rw [add_comm]
  rw [e]
  exact Level.bind ν fun y _ => hμ.shift y

private theorem walk_level {n m} (hm : 0 < m) (h : m ≤ n) :
    Level m (walk F n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [walk]
    rcases h.eq_or_lt with rfl|h
    · exact Level.bind _ fun x _ => (Haar_level hm).shift x
    · exact (ih (by omega)).add _

private theorem walk_coord (n : ℕ) {x : 𝓞 F} (hx : x ∈ (walk F n).supp) :
    ‖coord x‖ ≤ (n:ℝ)^2 := by
  induction n generalizing x with
  | zero => simp [walk] at hx; simp [hx]
  | succ n ih =>
    rw [walk,Law.mem_supp_bind] at hx
    obtain ⟨y,hy,hx⟩ := hx
    obtain ⟨z,hz,rfl⟩ := Law.mem_supp_map.mp hx
    rw [map_add]
    apply (norm_add_le ..).trans ((add_le_add (coord_Haar hz) (ih hy)).trans _)
    push_cast; linarith [(n.cast_nonneg (α:=ℝ))]

attribute [irreducible] walk

def noise (F : Type) [Field F] [NumberField F] : Fam (Law (𝓞 F)) :=
  (walk F (W^2)).bind fun x =>
    ((shortLaw (Nat.pos_of_neZero Z)).map Nat.cast).map (· + x)

/-- Jitter about a. -/
def jitter [Step] (a : 𝓞 F) : Law (𝓞 F) := (noise F).map (· + a)

theorem jitter_level [Step] (a : 𝓞 F) {n} (hn : 0 < n) (h : n ≤ W^2) :
    Level n (jitter a) :=
  ((walk_level hn h).add _).shift _

theorem jitter_bad [Step] (a : 𝓞 F) {p : ℕ} (hp : p.Prime) (h : Z ≤ p) :
    (jitter a).prob (fun x => p ∣ Nm x) ≤ (dim F:ℝ) / Z := by
  simp only [jitter,noise,Law.prob_map,Law.prob_bind]
  refine Law.avg_le _ fun x _ => ?_
  simpa only [add_assoc, add_comm _ (x+a)] using short_bad (Nat.pos_of_neZero _) hp h (x+a)

theorem noise_size [Step] {x : 𝓞 F} (hx : x ∈ (noise F).supp) :
    ‖coord x‖ ≤ Z * ‖coord (1:𝓞 F)‖ + (W:ℝ)^4 := by
  simp only [noise,Law.mem_supp_bind,Law.map_map,Law.mem_supp_map, shortLaw] at hx
  obtain ⟨y,hy,k,hk,rfl⟩ := hx
  change k ∈ (Law.uniformOn (range (Z : ℕ))
    ⟨0, mem_range.mpr (Nat.pos_of_neZero Z)⟩).supp at hk
  have hsupport := Law.supp_uniformOn (range (Z : ℕ)) ⟨0, mem_range.mpr (Nat.pos_of_neZero Z)⟩
  have hk' : k < Z := mem_range.mp (Eq.mp (congrArg (fun s : Finset ℕ => k ∈ s) hsupport) hk)
  rw [map_add]
  refine (norm_add_le ..).trans (add_le_add ?_ ?_)
  · rw [← nsmul_one k,map_nsmul]
    exact (norm_nsmul_le ..).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hk'.le) (norm_nonneg _))
  · simpa only [Nat.cast_pow,← pow_mul] using walk_coord _ hy

theorem jitter_small {a x : Fam (𝓞 F)} (hx : Ev (x ∈ (jitter a).supp)) :
    ‖coord (x-a)‖ ≪≪[modest] ↑X := by
  have h : Ev (x-a ∈ (noise F).supp) := by
    filter_upwards [hx] with i hi
    obtain ⟨y,hy,e⟩ := Law.mem_supp_map.mp hi
    rwa [← e,add_sub_cancel_right]
  have hb := Price.of_norm_le (C:=base) (h.mono fun _ => noise_size)
  price [hb,gapBP,gapPZ,gapZW,hugeW,Xbound]

attribute [irreducible] noise

/-! ## Elementary sieve

We will compare two expectations of a function times the indicator
of avoiding all bad events. We assume corresponding expectations
with at most t events tested agree.

Here's a recurrence lemma carrying out the truncated
inclusion-exclusion. At node `(s,u)` we have a list `s` of events
required to occur, and a disjoint list `u` required *not* to occur.
When `u` is empty the discrepancy is zero. If #s < t, we recurse by
taking one p from u and writing the avoidance indicator as 1 minus the
bad indicator. At size t, we instead stop with a bound for that
piece by twice the probability of the events of s. We estimate
conveniently in terms of an Euler product with a free weight.
-/

private theorem recurrence {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (t : ℕ) (b : ι → ℝ) (hb : ∀ p, 0 ≤ b p)
    (D : Finset ι → Finset ι → ℝ)
    (h0 : ∀ s ⊆ S, #s ≤ t → D s ∅ = 0)
    (ht : ∀ s ⊆ S, #s = t → ∀ u, D s u ≤ 2 * ∏ p ∈ s, b p)
    (hr : ∀ p s u, p ∉ s → p ∉ u →
      D s (insert p u) ≤ D s u + D (insert p s) u)
    (K : ℝ) (hK : 0 ≤ K) :
    D ∅ S * K^t ≤ 2 * ∏ p ∈ S, (1 + K * b p) := by
  let A s := ∏ p ∈ s, K * b p
  let G u := ∏ p ∈ u, (1 + K * b p)
  have a s : 0 ≤ A s := prod_nonneg fun _ _ => mul_nonneg hK (hb _)
  have g u : 1 ≤ G u := Finset.one_le_prod₀ fun _ _ =>
    le_add_of_nonneg_right (mul_nonneg hK (hb _))
  have key (s u) (hs : s ⊆ S) (hu : u ⊆ S) (hd : Disjoint u s) (hc : #s ≤ t) :
      D s u * K^t ≤ 2 * A s * G u := by
    induction u using Finset.induction_on generalizing s with
    | empty =>
      rw [h0 s hs hc,zero_mul]
      exact mul_nonneg (mul_nonneg zero_le_two (a s)) (zero_le_one.trans (g _))
    | @insert p u hp ih =>
      rcases hc.eq_or_lt with he|hlt
      · apply le_trans _ (le_mul_of_one_le_right (mul_nonneg zero_le_two (a s)) (g _))
        apply (mul_le_mul_of_nonneg_right (ht s hs he _) (pow_nonneg hK _)).trans
        dsimp only [A]
        rw [prod_mul_distrib,prod_const,he,mul_right_comm,mul_assoc]
      obtain ⟨hp',hd'⟩ := disjoint_insert_left.mp hd
      obtain ⟨hpS,hu⟩ := insert_subset_iff.mp hu
      apply (mul_le_mul_of_nonneg_right (hr p s u hp' hp) (pow_nonneg hK _)).trans
      rw [add_mul]
      apply (add_le_add (ih s hs hu hd' hlt.le)
        (ih _ (insert_subset hpS hs) hu (disjoint_insert_right.mpr ⟨hp,hd'⟩)
          (by rw [card_insert_of_notMem hp']; exact hlt))).trans
      dsimp only [A,G]
      rw [prod_insert hp,prod_insert hp']
      exact le_of_eq (by ring)
  simpa [A,G] using key ∅ S (empty_subset _) (Subset.refl _) (by simp) (by simp)

section
variable {s : Finset PrimeNat}

private def hit (s : Finset PrimeNat) (x : 𝓞 F) :=
  ∏ p ∈ s, red p.val x

omit [NumberField F] in
private theorem hit_periodic (s) : Periodic (wheel s) (hit (F:=F) s) :=
  fun _ _ hd => prod_congr rfl fun p hp =>
    (red_periodic p.val).up (dvd_prod_of_mem Subtype.val hp) hd

private def bad (F : Type) [Field F] [NumberField F] (p : PrimeNat) :=
  1 - density F p.val

private theorem avg_hit {μ : Law (𝓞 F)} (h : Level (wheel s) μ) :
    μ.avg (hit s) = ∏ p ∈ s, bad F p := by
  induction s using Finset.induction_on generalizing μ with
  | empty =>
    rw [show hit (F:=F) ∅ = (fun _ => 1) from funext fun _ => prod_empty,Law.avg_const,prod_empty]
  | @insert p s hp ih =>
    rw [wheel_insert hp] at h
    rw [show hit (F:=F) (insert p s) = (fun x => red p.val x * hit s x) from
      funext fun _ => prod_insert hp,
      h.crt p.property.pos (wheel_pos s) (wheel_cop hp) (red_periodic _) (hit_periodic _),
      avg_red, ih (Haar_level (wheel_pos s)), prod_insert hp]
    rfl

private def node (μ : Law (𝓞 F)) (ξ : Freq F) (s u : Finset PrimeNat) :=
  μ.avg (fun x => hit s x * (green (wheel u) x * wave ξ x))

private theorem node_insert (μ : Law (𝓞 F)) (ξ : Freq F) {p u} (hs : p ∉ s) (hu : p ∉ u) :
    node μ ξ s (insert p u) = node μ ξ s u - node μ ξ (insert p s) u := by
  unfold node
  rw [← Law.avg_sub]
  refine Law.avg_congr fun x _ => ?_
  rw [wheel_insert hu,green_mul]
  unfold hit
  rw [prod_insert hs,red]
  push_cast
  ring

private theorem norm_node {μ : Law (𝓞 F)} (h : Level (wheel s) μ)
    (ξ : Freq F) (u) : ‖node μ ξ s u‖ ≤ ∏ p ∈ s, bad F p := by
  rw [← avg_hit h]
  refine (Law.norm_avg ..).trans (Law.avg_mono _ fun x _ => ?_)
  have hx : 0 ≤ hit s x := prod_nonneg fun _ _ => red_nonneg ..
  rw [norm_mul,norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg hx,
    Complex.norm_of_nonneg (green_nonneg ..)]
  exact mul_le_of_le_one_right hx (green_le ..)

private theorem sieve_compare (S : Finset PrimeNat) (t q : ℕ) (ξ : Freq F) (hξ : q • ξ = 0)
    (μ ν : Law (𝓞 F))
    (hl : ∀ s ⊆ S, #s ≤ t → Level (q * wheel s) μ ∧ Level (q * wheel s) ν)
    (K : ℝ) (hK : 0 ≤ K) :
    ‖μ.avg (fun x => green (wheel S) x * wave ξ x) -
      ν.avg (fun x => green (wheel S) x * wave ξ x)‖ * K^t ≤
        2 * ∏ p ∈ S, (1 + K * bad F p) := by
  have e (law : Law (𝓞 F)) : law.avg (fun x => green (wheel S) x * wave ξ x) =
      node law ξ ∅ S := by simp [node,hit]
  rw [e μ,e ν]
  refine recurrence S t (bad F) (fun _ => sub_nonneg.mpr (density_le _))
    (fun s u => ‖node μ ξ s u - node ν ξ s u‖) ?_ ?_ ?_ K hK
  · intro s hs hc
    obtain ⟨hm,hn⟩ := hl s hs hc
    simp only [node,wheel_empty,green_one,Complex.ofReal_one,one_mul,norm_eq_zero,sub_eq_zero]
    exact hm.avg_eq hn fun _ _ hd =>
      congrArg₂ _ (congrArg _ ((hit_periodic _).up (dvd_mul_left ..) hd))
        ((wave_periodic hξ).up (dvd_mul_right ..) hd)
  · intro s hs hc u
    obtain ⟨hm,hn⟩ := hl s hs hc.le
    rw [two_mul]
    exact (norm_sub_le ..).trans (add_le_add
      (norm_node (hm.lower (dvd_mul_left ..)) ξ u)
      (norm_node (hn.lower (dvd_mul_left ..)) ξ u))
  · intro p s u hs hu
    rw [node_insert _ _ hs hu,node_insert _ _ hs hu,sub_sub_sub_comm]
    exact norm_sub_le ..

end

/-! ## Roughness modulus -/

def smallPrimes : Fam (Finset PrimeNat) := (Iic Z).subtype Nat.Prime

theorem small_mem [Step] (p : PrimeNat) : p ∈ smallPrimes ↔ p.val ≤ Z := by simp [smallPrimes]

def drum : Fam ℕ := wheel smallPrimes

theorem drum_pos [Step] : 0 < drum := wheel_pos _

theorem drum_primes [Step] {p : ℕ} :
    p ∈ drum.primeFactors ↔ p.Prime ∧ p ≤ Z := by
  by_cases hp : p.Prime
  · simpa [small_mem,hp,drum] using mem_wheel_primes smallPrimes ⟨p,hp⟩
  · simp [Nat.mem_primeFactors,hp]

theorem drum_rough [Step] (x : 𝓞 F) :
    IsCoprime x (drum:𝓞 F) ↔ Rough x := by
  simp only [cop_all drum_pos,drum_primes,and_imp,Rough]

open Classical in
theorem green_drum [Step] (x : 𝓞 F) :
    green drum x = if Rough x then 1 else 0 := by simp [green,drum_rough]

def sifted (F : Type) [Field F] [NumberField F] : Fam ℝ := density F drum

theorem sifted_pos [Step] : 0 < sifted F := density_pos drum_pos

private theorem drum_extra [Step] {q : ℕ} (hq : 0 < q) (h : q ≤ Z) :
    drum.primeFactors = (q*drum).primeFactors := by
  rw [Nat.primeFactors_mul hq.ne' drum_pos.ne']
  symm
  exact union_eq_right.mpr fun _ hp =>
    let ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    drum_primes.mpr ⟨hp,(Nat.le_of_dvd hq hd).trans h⟩

private theorem jitter_compare [Step] (a : 𝓞 F) {q : ℕ} (hq : 0 < q) (h : q ≤ Z)
    (ξ : Freq F) (hξ : q • ξ = 0) (K : ℝ) (hK : 0 ≤ K) :
    ‖(jitter a).avg (fun x => green drum x * wave ξ x) - sifted F * ram ξ‖ * K^T ≤
      2 * ∏ p ∈ smallPrimes, (1 + K * bad F p) := by
  have hp := mul_pos hq drum_pos
  let ν := Haar F (q * drum)
  have hl : Level (q*drum) ν := Haar_level hp
  have he := drum_extra hq h
  have eq : ν.avg (fun x => green drum x * wave ξ x) = sifted F * ram ξ := by
    rw [sifted,density_congr drum_pos hp he,green_congr drum_pos hp he]
    exact hl.ram_eq hp (by rw [mul_comm,mul_smul,hξ,smul_zero])
  rw [← eq]
  refine sieve_compare _ _ q _ hξ _ _ (fun s hs hc =>
    ⟨jitter_level a (mul_pos hq (wheel_pos s)) ?_,
     hl.lower (mul_dvd_mul_left q (wheel_mono hs))⟩) K hK
  have hz := Nat.pos_of_neZero Z
  rw [sq]
  refine Nat.mul_le_mul (h.trans (le_self_pow₀ hz (NeZero.ne _))) ?_
  exact (Finset.prod_le_prod (fun p hp => (small_mem p).mp (hs hp))).trans
    (by rw [prod_const]; exact Nat.pow_le_pow_right hz hc)

/-! ## Asymptotics -/

private def harmonicSmall : Fam ℝ := ∑ p ∈ smallPrimes, (p.val : ℝ)⁻¹

private theorem harmonicSmall_small : harmonicSmall ≪≪[base] ↑T := by
  have h := sum_prime_reciprocal (smallPrimes.map (Function.Embedding.subtype _)) (always
    (by intro _ _ hp
        obtain ⟨p,hs,rfl⟩ := Finset.mem_map.mp hp
        exact ⟨p.property,(small_mem p).mp hs⟩))
  simpa [harmonicSmall] using h

private theorem small_product (f : PrimeNat → ℝ) (hf : ∀ p, 0 ≤ f p)
    (C : ℝ) (h : ∀ p, f p ≤ 1 + C / p.val) :
    Ev (∏ p ∈ smallPrimes, f p ≤ B) := by
  have e : Ev (C * harmonicSmall ≤ Real.log B) := by
    price [harmonicSmall_small,logB,largeB,Real.log_pos one_lt_two]
  filter_upwards [e] with i hi
  have hb := Nat.pos_of_neZero B
  apply le_trans _ ((Real.exp_le_exp.mpr hi).trans_eq (Real.exp_log (by positivity)))
  rw [harmonicSmall,mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => hf _) fun p _ =>
    (h p).trans (by rw [add_comm,div_eq_mul_inv]; exact Real.add_one_le_exp _)

theorem sifted_modest : sifted F ≍[modest] 1 := by
  obtain ⟨C,-,h⟩ := density_ratio (F:=F)
  have hlo : Ev ((sifted F)⁻¹ ≤ B) := by
    simp only [sifted,drum,density_wheel,← prod_inv_distrib]
    refine small_product (fun p => (density F p.val)⁻¹)
      (fun p => inv_nonneg.mpr (density_pos p.property.pos).le) C fun p => ?_
    have hp := h p.val p.property
    rw [sub_div,one_div,div_self (density_pos p.property.pos).ne'] at hp
    linarith
  have hhi : Ev (sifted F ≤ 1) := always (density_le _)
  price [hlo,hhi,always (sifted_pos (F:=F)),largeB]

/-- The elementary sieve Fourier estimate for jitter. -/
theorem jitter_sieve (a : Fam (𝓞 F)) {ξ : Fam (Freq F)} (hξ : Low ξ) :
    ‖(jitter a).avg (fun x => green drum x * wave ξ x) -
      sifted F * ram ξ‖ ≪≪[modest] 1 := by
  let d : Fam ℝ := ‖(jitter a).avg (fun x => green drum x * wave ξ x) - sifted F * ram ξ‖
  change d ≪≪[modest] 1
  apply negligible_iff.mpr
  intro n
  let K : ℝ := 2^(n+2)
  have hK : 0 ≤ K := by unfold K; positivity
  have hp : Ev (∏ p ∈ smallPrimes, (1 + K * bad F p) ≤ B) := by
    refine small_product (fun p => 1 + K * bad F p)
      (fun p => add_nonneg zero_le_one (mul_nonneg hK (sub_nonneg.mpr (density_le _))))
      (K * dim F) ?_
    intro p
    rw [mul_div_assoc]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (density_lower p.property) hK)
  filter_upwards [hp,hξ.pos,hξ.le hugeZ,largeB.gt 2] with i hp hpos hlo hb
  have h : d * K^T ≤ 2 * B :=
    (jitter_compare a hpos hlo ξ (addOrderOf_nsmul_eq_zero _) K hK).trans
      (mul_le_mul_of_nonneg_left hp zero_le_two)
  rw [show K^T = (B:ℝ)^(n+2) by simp [K,B,pow_right_comm],pow_add] at h
  rw [abs_of_nonneg (show 0 ≤ d from norm_nonneg _),mul_comm]
  have hb' := zero_lt_two.trans hb
  apply lt_of_mul_lt_mul_right _ (sq_nonneg (B:ℝ))
  rw [mul_assoc,one_mul]
  exact h.trans_lt (by rw [sq]; exact mul_lt_mul_of_pos_right hb hb')

/-! ## Random palette

We'll augment the sieve with a coloring of rational primes so that
labels used for different rows have disjoint prime support. Use a
second-moment argument to get an aggregate discrepancy bound for a
single coloring. (Compare also the analogous unweighted setup in
`OAI/Computability/BorderVNP/CubeBalancing`. We need complex weights
and nonuniform laws here.)

We start with finite probability facts.
-/

abbrev Palette := ℕ → Option Row

/-- A random palette, coloring on a finite set. -/
def paint (S : Finset ℕ) : Law Palette :=
  (Law.pi (fun _ : S => Law.uniform Row)).map fun c p =>
    if h : p ∈ S then some (c ⟨p,h⟩) else none

/-- Reweight for a given color by matching at a set of sites.

The single-site factor is three on a match and zero otherwise. -/
def swatch (i : Row) (s : Finset ℕ) (P : Palette) : ℝ :=
  ∏ p ∈ s, if P p = some i then 3 else 0

section Color
variable {S s t : Finset ℕ} (i : Row)

theorem swatch_nonneg (P : Palette) : 0 ≤ swatch i s P :=
  prod_nonneg fun _ _ => by split <;> norm_num

theorem swatch_le (P : Palette) : swatch i s P ≤ 3 ^ #s := by
  rw [← prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ => by split <;> norm_num) (fun _ _ => by split <;> norm_num)

theorem swatch_match {i : Row} {P : Palette} (h : swatch i s P ≠ 0) :
    ∀ p ∈ s, P p = some i := by
  intro p hp
  by_contra hn
  exact prod_ne_zero_iff.mp h p hp (ite_eq_right hn)

theorem avg_swatch (hs : s ⊆ S) : (paint S).avg (swatch i s) = 1 := by
  let e : s → S := Set.inclusion hs
  let f (j : Row) : ℝ := if j = i then 3 else 0
  have hav : (Law.uniform Row).avg f = 1 := by
    rw [Law.avg_uniform]
    simp [f,Row]
  calc
    _ = ((Law.pi (fun _ : S => Law.uniform Row)).map (fun c p => c (e p))).avg
        (fun c => ∏ p, f (c p)) := by
      rw [paint,Law.avg_map,Law.avg_map]
      refine Law.avg_congr fun c _ => ?_
      rw [swatch, ← prod_attach]
      refine prod_congr rfl fun p _ => ?_
      rw [dite_eq_left (hs p.property)]
      simp [f,e]
    _ = _ := by
      rw [Law.pi_reindex _ (by exact Set.inclusion_injective hs),Law.pi_avg_prod]
      simp [hav]

open Classical in
theorem swatch_cov (hs : s ⊆ S) (ht : t ⊆ S) :
    |(paint S).avg (fun P => (swatch i s P - 1) * (swatch i t P - 1))| ≤
      if Disjoint s t then 0 else 3 ^ #s := by
  simp only [sub_mul,mul_sub,mul_one,one_mul,Law.avg_sub,
    Law.avg_const,avg_swatch i hs,avg_swatch i ht]
  simp only [sub_self,sub_zero]
  split
  · rename_i hd
    have e : (fun P => swatch i s P * swatch i t P) = swatch i (s ∪ t) :=
      funext fun _ => (prod_union hd).symm
    rw [e,avg_swatch _ (union_subset hs ht),sub_self,abs_zero]
  · apply abs_sub_le_iff.mpr
    constructor
    · apply (sub_le_self _ zero_le_one).trans
      calc
        _ ≤ (paint S).avg (fun P => 3 ^ #s * swatch i t P) :=
          Law.avg_mono _ fun _ _ =>
            mul_le_mul_of_nonneg_right (swatch_le ..) (swatch_nonneg ..)
        _ = _ := by rw [Law.avg_const_mul,avg_swatch _ ht,mul_one]
    · apply le_trans _ (one_le_pow₀ (by norm_num))
      exact sub_le_self _ (Law.avg_nonneg _ fun _ _ => mul_nonneg (swatch_nonneg ..)
        (swatch_nonneg ..))

open scoped ComplexConjugate

theorem Law.avg_sq_repr {A : Type*} (μ : Law A) (g : A → ℂ) :
    (‖μ.avg g‖ ^ 2 : ℝ) = μ.avg (fun x =>
      μ.avg (fun y => (conj (g x) * g y).re)) := by
  have he : ∀ f : A → ℂ, μ.avg (fun a => (f a).re) = (μ.avg f).re :=
    fun f => (μ.map_avg_linear Complex.reLm f).symm
  simp_rw [he,avg_const_mul,avg_mul_const]
  have h : μ.avg (fun a => conj (g a)) = conj (μ.avg g) :=
    (μ.map_avg_linear Complex.conjAe.toLinearEquiv.toLinearMap g).symm
  rw [h, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

/-- Variance bounded by overlaps. -/
theorem swatch_variance {A : Type*} (μ : Law A) (sites : A → Finset ℕ)
    (hs : ∀ x ∈ μ.supp, sites x ⊆ S)
    (f : A → ℂ) (hf : ∀ x ∈ μ.supp, ‖f x‖ ≤ 1) :
    (paint S).avg (fun P => ‖μ.avg (fun x => (swatch i (sites x) P - 1) * f x)‖ ^ 2) ≤
      μ.avg (fun x => 3 ^ #(sites x) *
        μ.prob (fun y => ¬Disjoint (sites x) (sites y))) := by
  classical
  simp_rw [Law.avg_sq_repr]
  rw [Law.avg_comm]
  refine Law.avg_mono _ fun x hx => ?_
  rw [Law.avg_comm,Law.prob_eq, ← Law.avg_const_mul]
  refine Law.avg_mono _ fun y hy => ?_
  let c := (conj (f x) * f y).re
  have hc : |c| ≤ 1 := (Complex.abs_re_le_norm ..).trans (by
    rw [norm_mul,Complex.norm_conj]
    simpa using mul_le_mul (hf x hx) (hf y hy) (norm_nonneg _) zero_le_one)
  calc
    _ = (paint S).avg (fun P =>
        ((swatch i (sites x) P - 1) * (swatch i (sites y) P - 1)) * c) := by
      refine Law.avg_congr fun _ _ => ?_
      simp only [c,map_mul,mul_mul_mul_comm (conj _)]
      simp
    _ ≤ _ := by
      rw [Law.avg_mul_const]
      apply (le_abs_self _).trans
      rw [abs_mul]
      apply (mul_le_of_le_one_right (abs_nonneg _) hc).trans
      exact (swatch_cov i (hs _ hx) (hs _ hy)).trans (by split <;> simp [*])

end Color

/-- Survival condition on labels. -/
structure Allowed [Step] (p : Palette) (i : Row) (x : 𝓞 F) : Prop where
  rough : Rough x
  color : ∀ l ∈ primes x, p l = some i

namespace Allowed
variable [Step] {p : Palette} {i j : Row} {x y : 𝓞 F}

theorem one (p) (i) : Allowed p i (1 : 𝓞 F) := ⟨.one,by simp [primes]⟩

theorem mul (hx : Allowed p i x) (hy : Allowed p i y) : Allowed p i (x*y) := by
  refine ⟨hx.rough.mul hy.rough, ?_⟩
  rw [primes,map_mul,Nat.primeFactors_mul (Nm_pos hx.rough.ne).ne' (Nm_pos hy.rough.ne).ne']
  intro l hl
  exact (mem_union.mp hl).elim (hx.color l) (hy.color l)

theorem prod {ι : Type*} {s : Finset ι} {x : ι → 𝓞 F}
    (h : ∀ a ∈ s, Allowed p i (x a)) : Allowed p i (∏ a ∈ s, x a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [prod_empty]; exact one ..
  | insert _ _ ha ih =>
    rw [prod_insert ha]
    exact (h _ (mem_insert_self ..)).mul (ih fun _ hb => h _ (mem_insert_of_mem hb))

theorem cop (h : i ≠ j) (hx : Allowed p i x) (hy : Allowed p j y) : IsCoprime x y :=
  cop_of_disjoint hx.rough.ne hy.rough.ne <| disjoint_left.mpr fun _ hl hl' =>
    h (Option.some.inj ((hx.color _ hl).symm.trans (hy.color _ hl')))

end Allowed

open Classical in
def sites [Step] (x : 𝓞 F) := if Rough x then primes x else ∅

def hue [Step] (p : Palette) (i : Row) (x : 𝓞 F) :=
  swatch i (sites x) p * green drum x

theorem hue_nonneg [Step] (p) (i) (x : 𝓞 F) : 0 ≤ hue p i x :=
  mul_nonneg (swatch_nonneg ..) (green_nonneg ..)

theorem hue_le [Step] (p) (i) (x : 𝓞 F) : hue p i x ≤ 3 ^ #(sites x) :=
  (mul_le_of_le_one_right (swatch_nonneg ..) (green_le ..)).trans (swatch_le ..)

theorem allowed_of_hue [Step] {p i} {x : 𝓞 F} (h : hue p i x ≠ 0) : Allowed p i x := by
  classical
  by_cases hr : Rough x
  · rw [hue,sites,ite_eq_left hr] at h
    exact ⟨hr, swatch_match (left_ne_zero_of_mul h)⟩
  · simp [hue,green_drum,hr] at h

theorem of_site [Step] {p} {x : 𝓞 F} (h : p ∈ sites x) :
    p.Prime ∧ Z < p ∧ p ∣ Nm x := by
  rw [sites] at h
  split at h
  · rename_i hr
    obtain ⟨hp,hd⟩ := (mem_primes hr.ne).mp h
    exact ⟨hp,hr.gt_of_dvd hd hp.ne_one,hd⟩
  · simp at h

private theorem overlap [Step] (a x : 𝓞 F) :
    (jitter a).prob (fun y => ¬Disjoint (sites x) (sites y)) ≤
      #(sites x) * ((dim F : ℝ) / Z) := by
  apply (Law.union_bound _ (sites x) (fun p y => p ∣ Nm y) (fun _ _ h => by
    obtain ⟨p,hp,hp'⟩ := Finset.not_disjoint_iff.mp h
    exact ⟨p,hp,(of_site hp').2.2⟩)).trans
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ (fun _ hp => jitter_bad _ (of_site hp).1 (of_site hp).2.1.le)

def workspace (F : Type) [Field F] [NumberField F] : Fam (Finset (𝓞 F)) := box F (T*X)

theorem workspace_card :
    ↑(#(workspace F)) ≪[modest] ↑X^dim F := by
  refine card_box_price hugeX.price ?_
  simp only [Nat.cast_mul]
  price [modestT]

theorem in_workspace {a : Fam (𝓞 F)} (h : ‖coord a‖ ≪[base] ↑X) :
    Ev (a ∈ workspace F) := by
  have hm : ‖coord a‖ ≪≪[base] ↑T*↑X := by price [h,largeT,largeX]
  filter_upwards [hm.lt] with i hi
  rw [workspace,mem_box,Nat.cast_mul]
  simpa [abs_mul] using hi.le

variable [IsTotallyComplex F]

theorem jitter_sites {a x : Fam (𝓞 F)} (ha : Ev (a ∈ workspace F))
    (hx : Ev (x ∈ (jitter a).supp)) :
    ↑(#(sites x)) ≪[base] ↑T := by
  have h : ‖coord a‖ ≪[base] ↑T*↑X := .of_norm_le (ha.mono fun _ hi => by
    simpa only [Nat.cast_mul] using mem_box.mp hi)
  have h' : ‖coord (x-a)‖ ≪[base] ↑T*↑X := by price [jitter_small hx,largeT]
  have hx' : ‖coord x‖ ≪[base] ↑T*↑X := by simpa using h'.norm_add h
  have hm : ‖im x‖ ≪[power ↑X] 1 := by price [hx',comparable_coord x,gapTB,gapBX]
  by_cases hr : Ev (Rough x)
  · exact (rough_primes hr ((price_Nm x).of_base.trans (hm.pow_bound _))).congr_left
      (hr.mono fun _ hi => by rw [sites,ite_eq_left hi])
  · exact price_zero ((ev_not.mpr hr).mono fun _ hi => by simp [sites,hi])

theorem jitter_hue (p : Fam Palette) (i : Fam Row)
    {a x : Fam (𝓞 F)} (ha : Ev (a ∈ workspace F)) (hx : Ev (x ∈ (jitter a).supp)) :
    hue p i x ≪[modest] 1 :=
  Price.trans (.of_le (always (hue_nonneg ..)) (always (hue_le ..)))
    (modest_const_pow (jitter_sites ha hx) (by norm_num))

/-- Discrepancy in a Fourier test due to coloring. -/
def discrepancy [Step] (a : 𝓞 F) (ξ : Freq F) (i : Row) (p : Palette) :=
  (jitter a).avg (fun x => hue p i x * wave ξ x) -
    (jitter a).avg (fun x => green drum x * wave ξ x)

private def canvas (F : Type) [Field F] [NumberField F] : Fam (Finset ℕ) :=
  (workspace F).biUnion (fun a => (jitter a).supp.biUnion sites)

private theorem discrepancy_price {a : Fam (𝓞 F)} (ha : Ev (a ∈ workspace F))
    (ξ : Fam (Freq F)) (i : Fam Row) :
    (paint (canvas F)).avg (fun p => ‖discrepancy a ξ i p‖ ^ 2) ≪[modest] (↑Z)⁻¹ := by
  let g : Fam (𝓞 F → ℝ) := fun x => 3 ^ #(sites x) *
    (jitter a).prob (fun y => ¬Disjoint (sites x) (sites y))
  have h : Ev ((paint (canvas F)).avg (fun p => ‖discrepancy a ξ i p‖ ^ 2) ≤
      (jitter a).avg g) := by
    filter_upwards [ha] with j hj
    apply le_trans _ (swatch_variance i _ sites
      (S := canvas F) (fun _ hx => (subset_biUnion_of_mem _ hx).trans
        (subset_biUnion_of_mem (fun a => (jitter a).supp.biUnion sites) hj))
      (fun x => green drum x * wave ξ x) (fun _ _ => by
        rw [norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg (green_nonneg ..)]
        exact green_le ..))
    exact le_of_eq (Law.avg_congr fun _ _ => by
      rw [discrepancy, ← Law.avg_sub]
      simp only [hue,Complex.ofReal_mul,mul_assoc,sub_mul,one_mul])
  refine Price.trans (.of_le (always (Law.avg_nonneg _ fun _ _ => sq_nonneg _)) h)
    (price_avg fun x hx => ?_)
  have hs := jitter_sites ha hx
  have hp := Price.of_le (C:=modest) (always (Law.prob_nonneg ..)) (always (overlap a x))
  unfold g
  price [hp,hs,modestT,modest_const_pow hs (show (0:ℝ) < 3 by norm_num)]

theorem Law.exists_le_avg {A : Type*} (μ : Law A) (f : A → ℝ) :
    ∃ a ∈ μ.supp, f a ≤ μ.avg f := by
  obtain ⟨a,ha,h⟩ := exists_min_image _ f μ.nonempty
  exact ⟨a,ha,(μ.avg_const _).symm.trans_le (μ.avg_mono h)⟩

def Fair (F : Type) [Field F] [NumberField F] (p : Fam Palette) : Prop :=
  ∀ (ξ : Fam (Freq F)), Low ξ → ∀ i : Fam Row,
    (∑ a ∈ workspace F, ‖discrepancy a ξ i p‖ ^ 2) ≪≪[modest] ↑X ^ dim F

attribute [local irreducible] discrepancy

/-- One palette with small discrepancy in aggregate, for all low frequencies. -/
theorem fair_palette : ∃ p : Fam Palette, Fair F p := by
  let tests : Fam (Finset (Freq F × Row)) := rationals F P ×ˢ univ
  let f : Fam (Palette → ℝ) := fun p => ∑ t ∈ tests,
    ∑ a ∈ workspace F, ‖discrepancy a t.1 t.2 p‖ ^ 2
  let μ : Fam (Law Palette) := paint (canvas F)
  have ht : ↑(#(tests)) ≪[power ↑P] 1 := by
    have hr : ↑(#(rationals F P)) ≪[power ↑P] 1 :=
      Price.trans (.of_le (always (Nat.cast_nonneg _))
        (always (by intro; exact_mod_cast card_rationals (F:=F) P)))
        ((show ↑P ≪[power ↑P] 1 by price [largeP]).pow_bound (dim F + 1))
    simp only [tests,card_product,Nat.cast_mul]
    price [hr]
  have hf : μ.avg f ≪≪[modest] ↑X ^ dim F := by
    simp only [f, Law.avg_sum]
    refine Price.trans_saving
      (.sum_card (fun t _ => .sum_card (fun _ ha => discrepancy_price ha t.1 t.2))) ?_
    have hl : 1 ≪[modest] ↑X ^ dim F := by simpa using hugeX.price.pow (dim F)
    price [hl,ht,gapBP,gapPZ,workspace_card (F:=F)]
  obtain ⟨p,hp⟩ := ev_exists.mp (always (μ.exists_le_avg f))
  refine ⟨p,fun ξ hξ i => Price.trans_saving
    (.of_le (always (sum_nonneg fun _ _ => sq_nonneg _)) ?_) hf⟩
  filter_upwards [hp,hξ.mem hugeP] with j hj hx
  apply le_trans _ hj.2
  exact single_le_sum (f := fun t : Freq F × Row =>
    ∑ a ∈ workspace F, ‖discrepancy a t.1 t.2 p‖ ^ 2)
    (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (show (ξ,i) ∈ tests from mem_product.mpr ⟨hx,mem_univ _⟩)


end OAI.NumberTheory.Transcendence.MixedTate.Interpolation
