module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.LatticeCuts

/-!
# Row diversity panel

At modulus t the lattice is the cut t ∣ k. Using short basis columns,
the map k/t on this parent lattice becomes a row z(t) in integer
coordinates. Two more modulus factors will be considered: primes q
and r, with separated log scales.

Here we prove a collision probability bound for borrowing z(t) as a
row on any parent node (via its own basis coordinates), with a
q-divisibility test.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray

open Ultra Lat Arith Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι]

/-- Root and row. -/
structure Stem (ι : Type) [Fintype ι] where
  L : Lat ι
  k : Row ι

def Stem.node (A : Stem ι) (b : ℕ) := A.L.sieve A.k b
def Stem.row (A : Stem ι) (b : ℕ) := divide A.k b
def Stem.child (A : Stem ι) (b r : ℕ) := (A.node b).sieve (A.row b) r

abbrev Probe := ℕ × ℕ

def probes (s qs : Finset ℕ) : Finset Probe := s ×ˢ qs

section

/-- Determinantal test vector. -/
def wed [DecidableEq ι] (z : ι → ℤ) (i j : ι) : ι → ℤ :=
  Pi.single j (z i) - Pi.single i (z j)

def minor (z z' : ι → ℤ) (i j : ι) : ℤ := z i * z' j - z j * z' i

lemma dot_wed [DecidableEq ι] (z z' : ι → ℤ) (i j : ι) :
    z' ⬝ᵥ wed z i j = minor z z' i j := by
  rw [wed, dotProduct_sub, dotProduct_single, dotProduct_single, minor]; ring

lemma self_wed [DecidableEq ι] (z : ι → ℤ) (i j : ι) :
    z ⬝ᵥ wed z i j = 0 := by rw [dot_wed, minor]; ring

def Unimod (z : ι → ℤ) : Prop := ∃ v, z ⬝ᵥ v = 1

private lemma proportional_dvd {z z' : ι → ℤ} {i : ι} (h : Unimod z)
    (hm : ∀ j, z i * z' j = z' i * z j) :
    z i ∣ z' i := by
  obtain ⟨v,hv⟩ := h
  use z' ⬝ᵥ v
  calc z' i
    _ = z' i * (z ⬝ᵥ v) := by rw [hv, mul_one]
    _ = _ := by
      unfold dotProduct
      simp_rw [mul_sum, ← mul_assoc, hm]

lemma minor_ne {z z' : ι → ℤ} {i : ι} (h : Unimod z) (h' : Unimod z')
    (hne : (z' i).natAbs ≠ (z i).natAbs) :
    ∃ j, minor z z' i j ≠ 0 := by
  by_contra! hm
  have hm' (j) : z i * z' j = z' i * z j :=
    (sub_eq_zero.mp (hm j)).trans (mul_comm ..)
  exact hne (Nat.dvd_antisymm
    (Int.natAbs_dvd_natAbs.mpr (proportional_dvd h' (fun j => (hm' j).symm)))
    (Int.natAbs_dvd_natAbs.mpr (proportional_dvd h hm')))

variable [GonLaws.{0}]

/-- Use a borrowed row with the coordinates of M. -/
def borrow (M : Lat ι) (z : ι → ℤ) : Row ι :=
  fun x => z ⬝ᵥ M.coord x

lemma borrow_lin (M : Lat ι) (z : ι → ℤ) : M.Lin (borrow M z) := by
  intro x y hx hy
  simp only [borrow, M.lin_coord hx hy, dotProduct_add]

lemma borrow_prim (M : Lat ι) {z : ι → ℤ} (h : Unimod z) :
    M.Primitive (borrow M z) := by
  obtain ⟨v,hv⟩ := h
  exact ⟨borrow_lin .., M.vec v, M.vec_mem v, by rw [borrow, coord_vec, hv]⟩

namespace Stem

variable (A : Stem ι)

def z (b : ℕ) (i : ι) : ℤ := A.row b ((A.node b).col i)

def trial (b : ℕ) (p : Probe) := borrow (A.node b) (A.z p.1)

def Collide (p p' : Probe) : Prop :=
  p.2 = p'.2 ∧ ∀ i j, (p.2 : ℤ) ∣ minor (A.z p.1) (A.z p'.1) i j

def collision (p p' : Probe) : ℝ := if A.Collide p p' then 1 else 0

lemma trial_lin (b : ℕ) (p : Probe) :
    (A.node b).Lin (A.trial b p) := borrow_lin ..

lemma trial_prim (b : ℕ) (p : Probe) (hp : Unimod (A.z p.1)) :
    (A.node b).Primitive (A.trial b p) := borrow_prim _ hp

lemma trial_independent (b : ℕ) (p p' : Probe)
    (hp : p.2.Prime) (hp' : p'.2.Prime) (hu : Unimod (A.z p'.1))
    (hne : ¬A.Collide p p') :
    let M := (A.node b).sieve (A.trial b p) p.2
    (M.sieve (A.trial b p') p'.2).dens = M.dens / p'.2 := by
  by_cases he : p.2 = p'.2
  case neg =>
    exact (A.trial_prim b p' hu).dens_distinct (A.trial_lin b p) hp' hp (Ne.symm he)
  obtain ⟨i,j,hij⟩ : ∃ i j, ¬(p.2 : ℤ) ∣ minor (A.z p.1) (A.z p'.1) i j :=
    by_contra fun h => hne ⟨he, by simpa using h⟩
  dsimp only
  apply ((A.trial_lin b p').mono (sieve_le ..)).dens_prime hp'
    (x := (A.node b).vec (wed (A.z p.1) i j))
  · rw [(A.trial_lin b p).mem_sieve hp.pos]
    exact ⟨vec_mem .., by rw [trial, borrow, coord_vec, self_wed]; exact dvd_zero _⟩
  · rwa [trial, borrow, coord_vec, dot_wed, ← he]

variable {b : ℕ}

lemma row_coord (hl : (A.node b).Lin (A.row b))
    {x : ι → ℝ} (hx : x ∈ (A.node b).sub) :
    A.row b x = A.z b ⬝ᵥ (A.node b).coord x :=
  hl.on_point hx

lemma unimod (hp : (A.node b).Primitive (A.row b)) : Unimod (A.z b) := by
  obtain ⟨x,hx,e⟩ := hp.one
  rw [A.row_coord hp.lin hx] at e
  exact ⟨_, e⟩

lemma k_col (hl : A.L.Lin A.k) (hb : 0 < b) (i : ι) :
    (b : ℤ) * A.z b i = A.k ((A.node b).col i) :=
  hl.divide_mul hb (col_mem ..)

end Stem

end

structure Scales (N Q R : Fam ℝ) : Prop where
  gaps : Gap (log N) Q ∧ Gap Q R ∧ Gap R N
  log_bound : log R ≪[subpower (log N)] log N ^ (1/4:ℝ)

/-- Many primes near P; cardinality cost measured in powers of log N. -/
structure Many (N P : Fam ℝ) (s : Fam (Finset ℕ)) : Prop where
  band : Sized (subpower (log N)) s P
  mass : P ≪[power (log N)] ↑(#s)
  prime : ∀ p : Fam ℕ, Ev (p ∈ s) → Ev p.Prime

/-- Panel of parents s and prime sets qs, rs. -/
structure Panel (N Q R : Fam ℝ) (A : Fam (Stem ι))
    (s qs rs : Fam (Finset ℕ)) : Prop extends Scales N Q R where
  root : Law N A.L A.k
  q : Many N Q qs
  r : Many N R rs
  parents : Sized (subpower (log N)) s (N/(Q*R))
  mass : N ≪[subpower N] ↑(#s)
  mesh : ∀ b : Fam ℕ, Ev (b ∈ s) → (A.node b).mesh ≪≪[subpower R] 1

lemma ev_nonempty {α : Type*} {s : Fam (Finset α)} (h : Ev (#s ≠ 0)) : Ev s.Nonempty :=
  h.mono fun _ => Finset.card_ne_zero.mp

lemma Many.nonempty {N P : Fam ℝ} {s : Fam (Finset ℕ)} (h : Many N P s) :
    Ev s.Nonempty :=
  ev_nonempty (by scale_lp [h.mass, h.band.pos])

/-- Divisibility gate. -/
def hit (p : ℕ) (m : ℤ) : ℝ := if (p:ℤ) ∣ m then 1 else 0

lemma hit_nn (p : ℕ) (m : ℤ) : 0 ≤ hit p m := by unfold hit; split <;> norm_num

lemma Many.hit_rate {N P : Fam ℝ} {s : Fam (Finset ℕ)} (h : Many N P s)
    (hN : Large N) {m : Fam ℤ} (hne : Ev (m ≠ 0)) (hm : ↑m ≪[power N] 1) :
    𝔼 p ∈ s, hit p m ≪[power (log N)] P⁻¹ := by
  have hsum : ∑ p ∈ s, hit p m ≪[base] log N := by
    have hn : Ev (m.natAbs ≠ 0) := by simpa using hne
    apply Price.trans _ (KT.factors_price hN hn (by scale_lp [hm]))
    simp only [hit, sum_boole]
    apply Price.of_le (always (Nat.cast_nonneg _))
    have hp : Ev (∀ p ∈ s, p.Prime) := ev_forall.mpr fun p => ev_imp.mpr (h.prime p)
    filter_upwards [hp, hn] with _ hi hj
    refine Nat.cast_le.mpr (card_le_card ?_)
    intro p hmem
    obtain ⟨hp,hd⟩ := mem_filter.mp hmem
    exact Nat.mem_primeFactors.mpr ⟨hi _ hp, by rw [← Int.ofNat_dvd]; simpa, hj⟩
  simp only [expect_eq_sum_div_card]
  price [hsum, hN.log, h.mass, h.band.pos]

namespace Panel

variable {N Q R : Fam ℝ} {A : Fam (Stem ι)} {s qs rs : Fam (Finset ℕ)}
variable (h : Panel N Q R A s qs rs) {b : Fam ℕ}

include h

lemma restrict {u : Fam (Finset ℕ)} (hu : Ev (u ⊆ s)) (hn : N ≪[subpower N] ↑(#u)) :
    Panel N Q R A u qs rs :=
  { h with
    parents := h.parents.subset hu
    mass := hn
    mesh := fun b hb => h.mesh b ((hu.and hb).mono fun _ hi => hi.1 hi.2) }

lemma sn : Ev s.Nonempty :=
  ev_nonempty (by scale_lp [h.mass, h.root.large])

lemma pn : Ev (probes s qs).Nonempty :=
  (h.sn.and h.q.nonempty).mono fun _ hi => hi.1.product hi.2

lemma pos (hb : Ev (b ∈ s)) : Ev (0 < b) := h.parents.positive hb

lemma dens (hb : Ev (b ∈ s)) :
    (A.node b).dens ≍[subpower (log N)] Q * R := by
  price [h.root.dens (h.pos hb), h.parents.size b hb, h.gaps] unfold [Stem.node]

lemma ne {q r : Fam ℕ} (hq : Ev (q ∈ qs)) (hr : Ev (r ∈ rs)) :
    Ev (q ≠ r) := by
  scale_lp [h.q.band.size q hq, h.r.band.size r hr, h.gaps]

lemma row (hb : Ev (b ∈ s)) :
    Ev ((A.node b).Primitive (A.row b)) :=
  (h.root.prim.and (h.pos hb)).mono fun _ hi => hi.1.sieve hi.2

lemma lin (hb : Ev (b ∈ s)) : Ev ((A.node b).Lin (A.row b)) :=
  (h.row hb).mono fun _ => Primitive.lin

lemma row_info (hb : Ev (b ∈ s)) {x : Fam (ι → ℝ)}
    (hmem : Ev (x ∈ (A.node b).sub)) (hx : Ev (x ≠ 0)) (hbdd : ‖x‖ ≪[subpower N] 1) :
    Ev (A.row b x ≠ 0) ∧ ↑(A.row b x) ≪[power N] 1 := by
  have hx' : Ev (x ∈ A.L.sub) := hmem.mono fun _ => sieve_le _ _ _ (x := _)
  have he : Ev ((b : ℤ) * A.row b x = A.k x) := by
    filter_upwards [h.root.lin, hmem, h.pos hb] with _ hi hj hk
    exact hi.divide_mul hk hj
  scale_lp [h.root.gap _ hx' hx hbdd, h.root.height _ hx' hbdd, he, h.pos hb]

variable [GonLaws.{0}]

lemma uni (hb : Ev (b ∈ s)) : Ev (Unimod (A.z b)) :=
  (h.row hb).mono fun _ => A.unimod

lemma small_col (hb : Ev (b ∈ s)) (i : Fam ι) :
    ‖(A.node b).col i‖ ≪≪[subpower R] 1 :=
  (col_price _ _).of_base.trans_saving (h.mesh b hb)

lemma z_info (hb : Ev (b ∈ s)) (i : Fam ι) :
    Ev (A.z b i ≠ 0) ∧ ↑(A.z b i) ≪[power N] 1 :=
  h.row_info hb (always (col_mem ..)) (always (col_ne _ _))
    (by price [h.small_col hb i, h.gaps])

variable [Nontrivial ι]

/-- Large coordinate by the kernel gap in dimension ≥2. -/
lemma large_coord (hb : Ev (b ∈ s)) : ∃ i : ι, 1 ≪≪[subpower N] ↑(A.z b i) := by
  by_contra! hn
  obtain ⟨i,j,hij⟩ := exists_pair_ne ι
  let x : Fam (ι → ℝ) := A.z b j • (A.node b).col i + (-A.z b i) • (A.node b).col j
  have mem : Ev (x ∈ (A.node b).sub) :=
    always (Submodule.add_mem _
      (Submodule.smul_mem _ _ (col_mem ..)) (Submodule.smul_mem _ _ (col_mem ..)))
  have bd : ‖x‖ ≪[subpower N] 1 := by
    unfold x
    apply Price.norm_add <;> simp only [norm_zsmul ℝ, Int.cast_neg, Real.norm_eq_abs] <;>
      price [hn i, hn j, h.small_col hb i, h.small_col hb j, h.gaps]
  have nz : Ev (x ≠ 0) := by
    filter_upwards [(h.z_info hb j).1] with _ hj e
    have hi := congrArg (fun y => (A.node b).coord y i) e
    dsimp only [x] at hi
    have hl := (A.node b).lin_coord
    rw [hl.zero, hl (Submodule.smul_mem _ _ (col_mem ..)) (Submodule.smul_mem _ _ (col_mem ..)),
        hl.zsmul _ (col_mem ..), hl.zsmul _ (col_mem ..), coord_col, coord_col] at hi
    simp [hij,hj] at hi
  obtain ⟨_, hx, hl⟩ := ((h.row_info hb mem nz bd).1.and (h.lin hb)).exists
  apply hx
  unfold x
  rw [hl (Submodule.smul_mem _ _ (col_mem ..)) (Submodule.smul_mem _ _ (col_mem ..)),
      hl.mul _ (col_mem ..), hl.mul _ (col_mem ..)]
  unfold Stem.z
  ring

lemma fiber (i : ι) (n : Fam ℕ) (hn : 1 ≪≪[subpower N] ↑n) :
    ↑(#{b ∈ s | (A.z b i).natAbs = n}) ≪≪[subpower N] ↑(#s) := by
  have hp : Ev (0 < n) := by scale_lp [hn]
  have hsmall : Ev (∀ b ∈ s, ‖(A.node b).col i‖ ≤ 1) :=
    ev_forall.mpr fun b => ev_imp.mpr fun hb => by price [h.small_col hb i]
  have le : Ev (#{b ∈ s | (A.z b i).natAbs = n} ≤ (A.L.sieve A.k n).count (Box.cube 1)) := by
    filter_upwards [hp, hsmall, h.root.lin, h.parents.all_pos] with _ hi hs hl pos
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun t => (A.node t).col i)
    · intro t ht
      obtain ⟨ht,e⟩ := mem_filter.mp ht
      rw [mem_coe, mem_pts, Box.mem_cube zero_le_one, hl.mem_sieve hi]
      refine ⟨col_ne _ _, hs t ht, sieve_le _ _ _ ((A.node t).col_mem i), ?_⟩
      rw [← A.k_col hl (pos t ht), ← e, Int.natAbs_dvd]
      exact dvd_mul_left ..
    · intro t ht u hu eq
      obtain ⟨ht,et⟩ := mem_filter.mp ht
      obtain ⟨hu,eu⟩ := mem_filter.mp hu
      have he := congrArg A.k eq
      rw [← A.k_col hl (pos t ht), ← A.k_col hl (pos u hu)] at he
      exact mul_right_cancel₀ hi.ne' (by simpa [Int.natAbs_mul, et, eu] using congrArg Int.natAbs he)
  have bound := sparse_sub _ (Box.moderate_cube (.const 1)) h.root.mesh
    (A.L.sieve A.k n) (always fun hx => sieve_le _ _ _ hx)
    (by price [dens_sieve h.root.prim hp, hn, always A.L.dens_pos])
  price [le, bound, h.root.density, h.gaps, h.mass]

omit h [Nontrivial ι] in
lemma collision_nn (A : Stem ι) (p p' : Probe) : 0 ≤ A.collision p p' := by
  unfold Stem.collision; split <;> norm_num

private lemma same_q (hb : Ev (b ∈ s)) :
    𝔼 t ∈ s, 𝔼 q ∈ qs, A.collision (b,q) (t,q) ≪[subpower Q] Q⁻¹ := by
  obtain ⟨i,hi⟩ := h.large_coord hb
  let w : Fam (ℕ → ℝ) := fun t =>
    if (A.z t i).natAbs = (A.z b i).natAbs then 1 else 0
  have wnn : Ev (∀ t, 0 ≤ w t) := always fun _ => by unfold w; split <;> norm_num
  apply price_expect_via (fun t => Q⁻¹ + w t)
  · filter_upwards [h.gaps.1.right.ge 0, wnn] with _ hq hw
    exact fun _ _ => add_nonneg (inv_nonneg.mpr hq) (hw _)
  · simp only [expect_add_distrib]
    apply Price.add (price_expect_const fun _ _ => .refl _)
    have he := h.fiber i (A.z b i).natAbs (by scale_lp [hi])
    simp only [expect_eq_sum_div_card, w, sum_boole]
    price [he, h.gaps]
  intro t ht
  by_cases he : Ev ((A.z t i).natAbs = (A.z b i).natAbs)
  · apply price_expect_const
    intro q _
    apply Price.of_le (always (collision_nn ..))
    filter_upwards [he, h.gaps.1.right.ge 0] with _ hi hp
    unfold w
    rw [ite_eq_left hi]
    refine le_trans ?_ (le_add_of_nonneg_left (inv_nonneg.mpr hp))
    unfold Stem.collision; split <;> norm_num
  obtain ⟨j,hj⟩ := ev_exists.mp (show Ev (∃ j, minor (A.z b) (A.z t) i j ≠ 0) by
    filter_upwards [h.uni hb, h.uni ht, ev_not.mpr he] with _ hu hu' hn
    exact minor_ne hu hu' hn)
  have rate := h.q.hit_rate h.root.large hj (by
    scale_lp [(h.z_info hb i).2, (h.z_info ht i).2, (h.z_info hb j).2, (h.z_info ht j).2]
      unfold [minor])
  refine Price.trans ?_ ((rate.mono h.gaps.1.le).trans ?_)
  · apply Price.of_le (always (expect_nonneg (fun _ _ => collision_nn ..)))
    exact always (expect_le_expect (fun q _ => by
      unfold Stem.collision
      split
      · rename_i hc
        rw [hit, ite_eq_left (hc.2 i j)]
      · exact hit_nn ..))
  · apply Price.of_le (by scale_lp [h.gaps])
    exact wnn.mono fun _ hi => le_add_of_nonneg_right (hi _)

/-- Collision probability for independent probes. -/
lemma collisions :
    𝔼 p ∈ probes s qs, 𝔼 p' ∈ probes s qs, A.collision p p' ≪[subpower Q] 1 / Q^2 := by
  simp only [probes, expect_product]
  apply price_expect_const
  intro b hb
  refine price_via ((𝔼 t ∈ s, 𝔼 q ∈ qs, A.collision (b,q) (t,q)) / #qs)
    (Price.of_eq (always ?_)) ?_
  · intro
    rw [expect_comm, expect_div]
    refine expect_congr rfl fun t _ => ?_
    rw [expect_div]
    refine expect_congr rfl fun q hq => ?_
    rw [expect_eq_sum_div_card, sum_eq_single_of_mem q hq]
    intro q' _ hne
    exact ite_eq_right (fun hc => hne hc.1.symm)
  · price [h.same_q hb, h.q.mass, h.gaps]

end Panel

/-! ## Variance

On a parent node, with its small mesh, a single probe has very small bias
on moderate boxes. This remains true after imposing a first probe, unless
the two probes collide. Thus the **average** of the centered gates is small
in mean square even relative to the natural density 1/Q.
-/

def bias (k : Row ι) (n : ℕ) (x : ι → ℝ) : ℝ :=
  hit n (k x) - (n:ℝ)⁻¹

section

variable {L : Lat ι} {k : Row ι} {n : ℕ}

lemma sum_hit_mul (h : L.Lin k) (hn : 0 < n) (B : Box ι) (f : (ι → ℝ) → ℝ) :
    ∑ x ∈ L.pts B, hit n (k x) * f x =
      ∑ x ∈ (L.sieve k n).pts B, f x := by
  rw [h.pts_sieve hn, sum_filter]
  simp [hit]

lemma sum_bias_mul (h : L.Lin k) (hn : 0 < n) (B : Box ι) (f : (ι → ℝ) → ℝ) :
    ∑ x ∈ L.pts B, bias k n x * f x =
      ∑ x ∈ (L.sieve k n).pts B, f x - (∑ x ∈ L.pts B, f x)/n := by
  simp only [bias, sub_mul, sum_sub_distrib, ← mul_sum, sum_hit_mul h hn, div_eq_inv_mul]

lemma sum_bias (h : L.Lin k) (hn : 0 < n) (B : Box ι) :
    ∑ x ∈ L.pts B, bias k n x =
      (L.sieve k n).count B - L.count B/n := by
  simpa [count] using sum_bias_mul h hn B (fun _ => 1)

omit [Fintype ι] in
lemma abs_bias (k : Row ι) (n : ℕ) (x : ι → ℝ) :
    |bias k n x| ≤ 1 := by
  have hi : (n:ℝ)⁻¹ ≤ 1 := by
    rcases n with _|n
    · simp
    · apply inv_le_one_of_one_le₀; simp
  have hj : 0 ≤ (n:ℝ)⁻¹ := by positivity
  rw [abs_le, bias, hit]
  split <;> constructor <;> linarith

lemma sum_bias_le (L : Lat ι) (k : Row ι) (n : ℕ) (B : Box ι) :
    |∑ x ∈ L.pts B, bias k n x| ≤ L.count B :=
  (abs_sum_le_sum_abs ..).trans
    ((sum_le_sum (fun x _ => abs_bias k n x)).trans (by simp [count]))

end

lemma bias_saving {C : Cut} {L : Fam (Lat ι)} {k : Fam (Row ι)} {n : Fam ℕ} {B : Fam (Box ι)}
    [Nonempty ι] [GonLaws.{0}]
    (hB : Box.Moderate C B) (hm : L.mesh ≪≪[C] 1)
    (hn : Ev (0 < n)) (hs : ↑n ≪[C] 1) (hl : Ev (L.Lin k))
    (hd : Ev ((L.sieve k n).dens = L.dens / n)) :
    ∑ x ∈ L.pts B, bias k n x ≪≪[C] L.dens := by
  have hm' := (mesh_sieve hl hn).of_base.trans_saving (hs.mul_saving_bound hm)
  have h₁ := (dense_count _ hB hm').trans_price
    (show (L.sieve k n).dens ≪[C] L.dens from by scale_lp [hd, hn])
  have h₂ : (L.count B - B.vol * L.dens)/n ≪≪[C] L.dens := by
    scale_lp [dense_count L hB hm, hn]
  refine (h₁.sub h₂).congr_left ?_
  filter_upwards [hd, hn, hl] with _ he hp hi
  rw [he, sum_bias hi hp]
  ring

def Stem.fluct [GonLaws.{0}] (A : Stem ι) (s qs : Finset ℕ) (b : ℕ) (x : ι → ℝ) :=
  𝔼 p ∈ probes s qs, bias (A.trial b p) p.2 x

lemma ev_probe {s qs : Fam (Finset ℕ)} {p : Fam Probe} (hp : Ev (p ∈ probes s qs)) :
    Ev (p.1 ∈ s) ∧ Ev (p.2 ∈ qs) := by simpa [probes, ev_and] using hp


namespace Panel

variable {N Q R : Fam ℝ} {A : Fam (Stem ι)} {s qs rs : Fam (Finset ℕ)}
variable (h : Panel N Q R A s qs rs) {b : Fam ℕ}

include h

variable {B : Fam (Box ι)} {p p' : Fam Probe} [GonLaws.{0}]

lemma trial (b : Fam ℕ) (hp : Ev (p ∈ probes s qs)) :
    Ev ((A.node b).Primitive (A.trial b p)) :=
  (h.uni (ev_probe hp).1).mono fun _ => A.trial_prim b p

variable [Nontrivial ι]

private lemma pair_bias (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B)
    (hp : Ev (p ∈ probes s qs)) (hp' : Ev (p' ∈ probes s qs)) :
    ∑ x ∈ (A.node b).pts B, bias (A.trial b p) p.2 x * bias (A.trial b p') p'.2 x
      ≪[subpower Q] (A.collision p p' + 1 / Q^2)*R := by
  obtain ⟨_,h2⟩ := ev_probe hp
  obtain ⟨h1',h2'⟩ := ev_probe hp'
  have pos := h.q.band.positive h2
  have pos' := h.q.band.positive h2'
  have size := h.q.band.size _ h2
  have small' : ↑p'.2 ≪[subpower R] 1 := by price [h.q.band.size _ h2', h.gaps]
  have dens := h.dens hb
  have hm := h.mesh b hb
  have hB' := hB.mono (show subpower Q ≤ subpower R by scale_lp [h.gaps])
  have err : 1/Q^2 ≪[base] A.collision p p' + 1/Q^2 :=
    .of_le (always (by intro; positivity)) (always (le_add_of_nonneg_left (collision_nn ..)))

  refine Price.trans (.of_eq (pos.mono fun _ hi =>
    sum_bias_mul (A.trial_lin b p) hi B (bias (A.trial b p') p'.2))) <|
    Price.sub ?_ ?_
  case refine_2 =>
    have save := bias_saving hB' hm pos' small' (always (fun [Step] => A.trial_lin b p'))
      (dens_sieve (h.trial b hp') pos')
    price [save, dens, size, err, h.gaps]

  let M : Fam (Lat ι) := (A.node b).sieve (A.trial b p) p.2
  have mm : M.mesh ≪≪[subpower R] 1 := by
    price [mesh_sieve (always (fun [Step] => A.trial_lin b p)) pos, size, hm, h.gaps] unfold [M]
  have md : M.dens ≪[subpower Q] R := by
    price [dens_sieve (h.trial b hp) pos, size, dens, h.gaps] unfold [M]

  by_cases hc : Ev (A.Collide p p')
  · have low : Ev (1 ≤ A.collision p p' + 1/Q^2) :=
      hc.mono fun _ hi => by rw [Stem.collision, ite_eq_left hi]; simp [sq_nonneg]
    refine Price.trans (.of_abs_le (always (sum_bias_le ..))) <|
      Price.trans (dense_count_price M hB (by price [mm, h.gaps])) ?_
    price [md, low]
  · have indep : Ev ((M.sieve (A.trial b p') p'.2).dens = M.dens / p'.2) := by
      filter_upwards [ev_not.mpr hc, h.uni h1', h.q.prime _ h2, h.q.prime _ h2']
        with _ hn hu hi hj
      exact A.trial_independent b p p' hi hj hu hn
    have hl : Ev (M.Lin (A.trial b p')) :=
      always (fun [Step] => (A.trial_lin b p').mono (sieve_le ..))
    price [bias_saving hB' mm pos' small' hl indep, md, err, h.gaps] unfold [M]

lemma variance (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B) :
    ∑ x ∈ (A.node b).pts B, A.fluct s qs b x ^ 2 ≪[subpower Q] R/Q^2 := by
  refine price_via (𝔼 p ∈ probes s qs, 𝔼 p' ∈ probes s qs,
    ∑ x ∈ (A.node b).pts B, bias (A.trial b p) p.2 x * bias (A.trial b p') p'.2 x)
    (.of_eq (always ?_)) ?_
  · intro
    simp only [expect_sum_comm, ← mul_expect, ← expect_mul, Stem.fluct, sq]
  let cost : Fam (Probe → Probe → ℝ) := fun p p' => (A.collision p p' + 1/Q^2)*R
  have nn : Ev (∀ p p', 0 ≤ cost p p') :=
    (h.gaps.2.2.left.ge 0).mono fun _ hr _ _ =>
      mul_nonneg (add_nonneg (collision_nn ..) (by positivity)) hr
  apply price_expect_via (fun p => 𝔼 p' ∈ probes s qs, cost p p')
  · exact nn.mono fun _ hi _ _ => expect_nonneg fun _ _ => hi _ _
  · simp only [cost, ← expect_mul, expect_add_distrib]
    have hc : 𝔼 _p ∈ probes s qs, 𝔼 _p' ∈ probes s qs, 1/Q^2 ≪[base] 1/Q^2 :=
      price_expect_const fun _ _ => price_expect_const fun _ _ => .refl _
    price [hc, h.collisions]
  · intro p hp
    exact price_expect (nn.mono fun _ hi _ _ => hi _ _) (fun _ hp' => h.pair_bias hb hB hp hp')

lemma mean_abs (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B) :
    ∑ x ∈ (A.node b).pts B, |A.fluct s qs b x| ≪≪[subpower Q] R := by
  have cs : Ev ((∑ x ∈ (A.node b).pts B, |A.fluct s qs b x|)^2 ≤
      (A.node b).count B * ∑ x ∈ (A.node b).pts B, A.fluct s qs b x ^ 2) :=
    always (by
      intro
      simpa [count] using sum_mul_sq_le_sq_mul_sq ((A.node b).pts B) (fun _ => 1)
        (fun x => |A.fluct s qs b x|))
  have hc := dense_count_price (A.node b) hB (by price [h.mesh b hb, h.gaps])
  scale_lp [cs, hc, h.variance hb hB, h.dens hb, h.gaps]

end Panel
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray
