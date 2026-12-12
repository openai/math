module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.RayDiversity
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.RayCombinatorics

/-!
# Two-factor mixing

Finish the mixed count estimate using the second moment and the
pressure principle. Then code the responses to transfer the estimate
to the genuine (same-parent) pairs on a subpanel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray

open Ultra Lat Arith Finset Real
open scoped Classical BigOperators

variable {ι : Type} [Fintype ι]

namespace Stem

variable (A : Stem ι)

/-- Mean count prediction. -/
def forecast (B : Box ι) (n : ℕ) := B.vol * (A.L.dens / n)

/-- Discrepancy after trimming. -/
def error (B : Box ι) (T : ℝ) (n : ℕ) :=
  min ((A.node n).count B) T - A.forecast B n

/-- Mean discrepancy over a block of two prime factors. -/
def block (B : Box ι) (T : ℝ) (b : ℕ) (qs rs : Finset ℕ) :=
  𝔼 q ∈ qs, 𝔼 r ∈ rs, A.error B T (b * (q*r))

variable [GonLaws.{0}]

def mix (b : ℕ) (p : Probe) (r : ℕ) :=
  (A.child b r).sieve (A.trial b p) p.2

def signal (B : Box ι) (T : ℝ) (b : ℕ) (p : Probe) (r : ℕ) :=
  min ((A.mix b p r).count B) T

lemma trial_child (b : ℕ) (p : Probe) (r : ℕ) :
    (A.child b r).Lin (A.trial b p) :=
  (A.trial_lin b p).mono (sieve_le ..)

variable {b q r : ℕ}

lemma mix_mem (lin : (A.node b).Lin (A.row b)) (hr : 0 < r) (p : Probe) (hp : 0 < p.2)
    (x : ι → ℝ) :
    x ∈ (A.mix b p r).sub ↔
      x ∈ (A.node b).sub ∧ (p.2 : ℤ) ∣ A.trial b p x ∧ (r : ℤ) ∣ A.row b x := by
  rw [mix, (A.trial_child b p r).mem_sieve hp, child, lin.mem_sieve hr]
  tauto

lemma diagonal (h : A.L.Primitive A.k)
    (hb : 0 < b) (hq : 0 < q) (hr : 0 < r) (hc : q.Coprime r) :
    A.mix b (b,q) r = A.node (b * (q*r)) := by
  have hl : (A.node b).Lin (A.row b) := (h.sieve hb).lin
  ext x
  rw [A.mix_mem hl hr _ hq, node, node, h.lin.mem_triple hb hq hr hc]
  refine and_congr_right ?_
  intro hx
  have ee : A.trial b (b,q) x = A.row b x := (A.row_coord hl hx).symm
  rw [ee]; rfl

end Stem


namespace Panel

variable {N Q R : Fam ℝ} {A : Fam (Stem ι)} {s qs rs : Fam (Finset ℕ)}
variable (h : Panel N Q R A s qs rs) {b : Fam ℕ}

include h

variable {B : Fam (Box ι)} {p : Fam Probe} {r : Fam ℕ}

/-- Survival to a random child costs 1/R. -/
lemma survival (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower N) B)
    (f : Fam ((ι → ℝ) → ℝ)) :
    𝔼 r ∈ rs, ∑ x ∈ (A.child b r).pts B, f x ≪[subpower Q]
      (∑ x ∈ (A.node b).pts B, |f x|) / R := by
  apply price_via (∑ x ∈ (A.node b).pts B, (𝔼 r ∈ rs, hit r (A.row b x))*f x)
  · apply Price.of_eq
    filter_upwards [h.lin hb, h.r.band.all_pos] with _ hl hp
    simp only [expect_mul]
    change _ = ∑ x ∈ _, 𝔼 r ∈ rs, hit r (A.row b x) * f x
    rw [← expect_sum_comm rs ((A.node b).pts B) (fun r x => hit r (A.row b x)*f x)]
    exact expect_congr rfl fun r hr => (sum_hit_mul hl (hp r hr) B f).symm
  simp only [sum_div]
  apply price_sum
  · exact (h.gaps.2.2.left.ge 0).mono fun _ hr _ _ => div_nonneg (abs_nonneg _) hr
  · intro x hx
    simp only [mem_pts, ev_and] at hx
    obtain ⟨nz, ht⟩ := h.row_info hb hx.2.2 hx.1 (hB.norm hx.2.1)
    price [h.r.hit_rate h.root.large nz ht, h.gaps]

lemma survival_count (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower N) B) :
    𝔼 r ∈ rs, (A.child b r).count B ≪[subpower Q] (A.node b).count B / R := by
  simpa [count] using h.survival hb hB (fun _ => 1)

lemma child_dens (hb : Ev (b ∈ s)) (hr : Ev (r ∈ rs)) :
    Ev ((A.child b r).dens = A.L.dens / b / r) := by
  have h₁ := dens_sieve h.root.prim (h.pos hb)
  have h₂ := dens_sieve (h.row hb) (h.r.band.positive hr)
  filter_upwards [h₁,h₂] with _ hi hj
  rw [Stem.child, hj, Stem.node, hi]

variable [GonLaws.{0}]

lemma mix_dens (hb : Ev (b ∈ s)) (hp : Ev (p ∈ probes s qs)) (hr : Ev (r ∈ rs)) :
    Ev ((A.mix b p r).dens = (A.child b r).dens / p.2) := by
  have hq := (ev_probe hp).2
  filter_upwards [h.trial b hp, h.lin hb, h.q.prime _ hq, h.r.prime _ hr, h.ne hq hr]
    with _ ht hi hj hk hn
  exact ht.dens_distinct hi hj hk hn

lemma mix_dens_size (hb : Ev (b ∈ s)) (hp : Ev (p ∈ probes s qs)) (hr : Ev (r ∈ rs)) :
    (A.mix b p r).dens ≪[subpower (log N)] 1 := by
  price [h.mix_dens hb hp hr, h.child_dens hb hr, h.parents.size b hb,
    h.q.band.size _ (ev_probe hp).2, h.r.band.size _ hr, h.root.density, h.gaps]

variable [Nontrivial ι]

lemma child_pressure (hb : Ev (b ∈ s)) :
    𝔼 r ∈ rs, (A.child b r).pressure (radius ι Q) ≪[subpower Q] Q := by
  have hQ := h.gaps.1.right
  have hp := hQ.gt 0
  have sm := radius_small ι hp (show 1 ≪≪[subpower Q] Q by price [hQ])
  have rd : radius ι Q ≍[subpower R] 1 := by
    -- from radius_pow
    constructor <;> apply (price_pow_iff (n := Fintype.card ι) Fintype.card_pos).mp <;>
      simp only [one_pow] <;> price [radius_pow ι hp, h.gaps]
  -- Parent pressure: mesh small compared radius in Q-cut.
  have mc : (A.node b).mesh ≪[subpower Q] radius ι Q := by
    price [h.mesh b hb, rd, h.gaps]
  have pd := pressure_mesh _ (radius_pos ι hp) mc

  let B₀ : Fam (Box ι) := Box.cube (radius ι Q)
  have surv := h.survival_count hb (B := B₀) (Box.moderate_cube (by price [sm, h.gaps]))
  have cp := count_price (C := subpower Q) (A.node b) B₀
  refine price_via (𝔼 r ∈ rs, (short (A.child b r) Q + Q)) (.of_eq ?_) ?_
  · have hh : Ev (∀ r, (A.child b r).pressure (radius ι Q) = short (A.child b r) Q + Q) :=
      ev_forall.mpr (fun _ => pressure_short _ hp)
    exact hh.mono fun _ he => expect_congr rfl fun r _ => he r
  · simp only [short, expect_add_distrib, ← expect_mul]
    refine Price.add ?_ (price_expect_const (fun _ _ => .refl _))
    price [surv, cp, pd, h.dens hb, radius_pow ι hp, h.gaps] unfold [pressure,B₀]

lemma child_discrepancy (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B) :
    𝔼 r ∈ rs, ((A.child b r).count B - B.vol * (A.child b r).dens)
      ≪≪[subpower Q] Q := by
  have hQ := h.gaps.1.right
  have hp := radius_pos ι (hQ.gt 0)
  exact saving_expect _ (hp.mono (fun _ hi _ _ => (pressure_pos _ hi).le))
    (by price [hQ]) (h.child_pressure hb) fun _ _ _ =>
      discrepancy_pressure _ hB hp (radius_small _ (hQ.gt 0) (by price [hQ]))

private lemma mix_bias (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B) :
    𝔼 p ∈ probes s qs, 𝔼 r ∈ rs,
      ((A.mix b p r).count B - (A.child b r).count B / p.2)
        ≪≪[subpower Q] 1 := by
  have hB' := hB.mono (show subpower Q ≤ subpower N by scale_lp [h.gaps])
  refine saving_via (𝔼 r ∈ rs, ∑ x ∈ (A.child b r).pts B, A.fluct s qs b x) (.of_eq ?_) ?_
  · filter_upwards [h.q.band.all_pos] with _ pos
    rw [expect_comm]
    refine expect_congr rfl fun r _ => ?_
    calc
      _ = 𝔼 p ∈ probes s qs,
          ∑ x ∈ (A.child b r).pts B, bias (A.trial b p) p.2 x :=
        expect_congr rfl fun p hp =>
          (sum_bias (A.trial_child b p r) (pos _ (mem_product.mp hp).2) B).symm
      _ = _ := by rw [expect_sum_comm]; rfl
  · price [h.survival hb hB' (A.fluct s qs b), h.mean_abs hb hB]

omit h [GonLaws] [Nontrivial ι] in
lemma ev_pr {z : Fam (Probe × ℕ)} (hz : Ev (z ∈ probes s qs ×ˢ rs)) :
    Ev (z.1 ∈ probes s qs) ∧ Ev (z.2 ∈ rs) := by simpa [ev_and] using hz

lemma mix_untrimmed (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower Q) B) :
    𝔼 z ∈ probes s qs ×ˢ rs,
      ((A.mix b z.1 z.2).count B - A.forecast B (b * (z.1.2 * z.2))) ≪≪[subpower Q] 1 := by
  have rest : (𝔼 p ∈ probes s qs, 𝔼 r ∈ rs,
      ((A.child b r).count B - B.vol * (A.child b r).dens) / p.2) ≪≪[subpower Q] 1 := by
    refine saving_expect_const (always one_ne_zero) ?_
    intro p hp
    simp only [← expect_div]
    price [h.child_discrepancy hb hB, h.q.band.size _ (ev_probe hp).2, h.gaps]
  have hd : Ev (∀ r ∈ rs, (A.child b r).dens = A.L.dens / b / r) :=
    ev_forall.mpr fun _ => ev_imp.mpr (h.child_dens hb)
  refine ((h.mix_bias hb hB).add rest).congr_left ?_
  filter_upwards [hd] with _ hi
  simp only [expect_product, ← expect_add_distrib]
  refine expect_congr rfl fun _ _ => expect_congr rfl fun r hr => ?_
  rw [Stem.forecast, hi r hr]
  simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv_rev]
  ring

end Panel

/-- Truncation threshold. -/
def cap (N : ℝ) := log N ^ (1/64:ℝ)

lemma cap_specs {N : Fam ℝ} (h : Large N) :
    Large (cap N) ∧ 1 ≪≪[subpower (log N)] cap N ∧ cap N ≪[power (log N)] 1 := by
  scale_lp [h] unfold [cap]


namespace Panel

variable {N Q R : Fam ℝ} {A : Fam (Stem ι)} {s qs rs : Fam (Finset ℕ)}
variable (h : Panel N Q R A s qs rs) {b : Fam ℕ}

include h

omit h in
lemma cap_pos (h : Large N) : Ev (0 < cap N) := (cap_specs h).1.gt 0

lemma forecast_price (hb : Ev (b ∈ s)) {q r : Fam ℕ} (hq : Ev (q ∈ qs)) (hr : Ev (r ∈ rs))
    (B : Fam (Box ι)) :
    A.forecast B (b * (q*r)) ≪[subpower (log N)] B.vol := by
  simp only [Stem.forecast, Nat.cast_mul]
  price [h.root.density, h.q.band.size q hq, h.r.band.size r hr, h.parents.size b hb, h.gaps]

variable [GonLaws.{0}] [Nontrivial ι]

lemma mix_short (hb : Ev (b ∈ s)) :
    𝔼 z ∈ probes s qs ×ˢ rs, short (A.mix b z.1 z.2) (cap N)
      ≪[subpower (log N)] 1 := by
  let B : Fam (Box ι) := Box.cube (radius ι (cap N))
  have hp := cap_pos h.root.large
  have ht := (cap_specs h.root.large).2
  have hv : B.vol ≍[base] (cap N)⁻¹ := radius_vol _ hp
  have hB : Box.Moderate (subpower Q) B :=
    (Box.moderate_cube (radius_small ι hp ht.1).price).mono (by scale_lp [h.gaps])
  have hf : 𝔼 z ∈ probes s qs ×ˢ rs, A.forecast B (b * (z.1.2 * z.2))
      ≪[subpower (log N)] B.vol := price_expect_const fun _ hz =>
    h.forecast_price hb (ev_probe (ev_pr hz).1).2 (ev_pr hz).2 B
  have e := h.mix_untrimmed hb hB
  simp only [expect_sub_distrib] at e
  simp only [short, ← expect_mul]
  scale_lp [hf, e, ht, hp, hv, h.gaps] unfold [B]

lemma mixed (hb : Ev (b ∈ s)) {B : Fam (Box ι)} (hB : Box.Moderate (subpower (log N)) B) :
    𝔼 t ∈ s, 𝔼 q ∈ qs, 𝔼 r ∈ rs,
      (A.signal B (cap N) b (t,q) r - A.forecast B (b * (q*r)))
        ≪≪[subpower (log N)] 1 := by
  have incl : subpower (log N) ≤ subpower Q := by scale_lp [h.gaps]
  have raw := (h.mix_untrimmed hb (hB.mono incl)).mono incl
  have trim :
      𝔼 z ∈ probes s qs ×ˢ rs, ((A.mix b z.1 z.2).count B - A.signal B (cap N) b z.1 z.2)
        ≪≪[subpower (log N)] 1 := by
    have hp := cap_pos h.root.large
    apply saving_expect (fun z => 1 + short (A.mix b z.1 z.2) (cap N))
      (hp.mono fun _ hi _ _ => add_nonneg zero_le_one (short_nn _ hi.le))
      (always one_ne_zero)
    · simp only [expect_add_distrib]
      exact Price.add (price_expect_const fun _ _ => .refl _) (h.mix_short hb)
    · intro z hz _
      exact trim_short _ (h.mix_dens_size hb (ev_pr hz).1 (ev_pr hz).2) hB hp
        (cap_specs h.root.large).2.1
  simpa only [← expect_sub_distrib, sub_sub_sub_cancel_left, probes, expect_product]
    using raw.sub trim

omit [Nontrivial ι] in
lemma diag (hb : Ev (b ∈ s)) (B : Fam (Box ι)) :
    Ev (A.block B (cap N) b qs rs =
      𝔼 q ∈ qs, 𝔼 r ∈ rs, (A.signal B (cap N) b (b,q) r - A.forecast B (b * (q*r)))) := by
  have e : Ev (∀ q ∈ qs, ∀ r ∈ rs, A.mix b (b,q) r = A.node (b * (q*r))) := by
    refine ev_forall.mpr fun q => ev_imp.mpr fun hq => ev_forall.mpr fun r =>
      ev_imp.mpr fun hr => ?_
    filter_upwards [h.ne hq hr, h.pos hb, h.q.prime q hq, h.r.prime r hr, h.root.prim]
      with _ hn hp hi hj hk
    exact A.diagonal hk hp hi.pos hj.pos ((Nat.coprime_primes hi hj).mpr hn)
  exact e.mono fun _ he =>
    expect_congr rfl fun q hq => expect_congr rfl fun r hr => by
      rw [Stem.error, Stem.signal, he q hq r hr]

/-- If responses to borrowed rows can be transferred, recover the diagonal
by averaging. -/
lemma transfer {B : Fam (Box ι)} (hB : Box.Moderate (subpower (log N)) B)
    (same : ∀ b t q : Fam ℕ, Ev (b ∈ s) → Ev (t ∈ s) → Ev (q ∈ qs) →
      (𝔼 r ∈ rs, A.signal B (cap N) t (t,q) r) -
      (𝔼 r ∈ rs, A.signal B (cap N) b (t,q) r) ≪≪[subpower (log N)] 1) :
    𝔼 b ∈ s, A.block B (cap N) b qs rs ≪≪[subpower (log N)] 1 := by
  have close :
      𝔼 b ∈ s, 𝔼 t ∈ s, 𝔼 q ∈ qs, 𝔼 r ∈ rs,
        (A.signal B (cap N) t (t,q) r - A.forecast B (b * (q*r)))
          ≪≪[subpower (log N)] 1 := by
    refine saving_expect_const (always one_ne_zero) fun b hb => ?_
    have d :
        𝔼 t ∈ s, 𝔼 q ∈ qs, 𝔼 r ∈ rs,
          (A.signal B (cap N) t (t,q) r - A.signal B (cap N) b (t,q) r)
            ≪≪[subpower (log N)] 1 :=
      saving_expect_const (always one_ne_zero) fun t ht =>
        saving_expect_const (always one_ne_zero) fun q hq => by
          simpa only [expect_sub_distrib] using same b t q hb ht hq
    simpa only [← expect_add_distrib, sub_add_sub_cancel] using d.add (h.mixed hb hB)

  refine close.congr_left ?_
  have e : Ev (∀ b ∈ s, A.block B (cap N) b qs rs =
      𝔼 q ∈ qs, 𝔼 r ∈ rs, (A.signal B (cap N) b (b,q) r - A.forecast B (b * (q*r)))) :=
    ev_forall.mpr fun _ => ev_imp.mpr fun hb => h.diag hb B
  filter_upwards [h.sn, e] with _ hs he
  rw [expect_congr rfl he]
  simp only [expect_sub_distrib, expect_const hs]

end Panel

/-! ## Response coding

For each b we will code the average over r of its response function.
This function's input is a prime q and an arbitrary row in basis
coordinates (we can use residue representatives). Before averaging, the
possible response functions live in a small pool: for each b and r, the
entire function is determined by

* the feasible basis-coordinate set for b (few sign patterns), and
* r and the residue row z(b) mod r.
-/

namespace Coding

private lemma threshold {α : Type} (s : Finset α) (f : α → ℝ) (a : ℝ) :
    ∃ c, ∀ x ∈ s, a ≤ f x ↔ c < f x := by
  let t := insert (a-1) ({b ∈ s.image f | b < a})
  have nt : t.Nonempty := insert_nonempty ..
  have lt : t.max' nt < a := by
    rcases mem_insert.mp (t.max'_mem nt) with h|h
    · rw [h]; linarith
    · exact (mem_filter.mp h).2
  refine ⟨_, fun x hx => ⟨fun h => lt.trans_le h, fun h => ?_⟩⟩
  by_contra! h'
  exact h.not_ge (t.le_max' _ (mem_insert_of_mem
    (mem_filter.mpr ⟨mem_image_of_mem _ hx, h'⟩)))

def lift (v : ι → ℤ) : ι → ℝ := fun i => v i

def feasible [GonLaws.{0}] (L : Lat ι) (B : Box ι) (G : Finset (ι → ℤ)) :=
  {v ∈ G | L.vec v ∈ B.area}

lemma feasible_mem [GonLaws.{0}] (L : Lat ι) (B : Box ι) (G : Finset (ι → ℤ)) :
    feasible L B G ∈ boxPatterns ι G lift := by
  choose c hc using fun i => threshold G (fun v => L.vec v i) (B.lo i)
  let P (i) := (LinearMap.proj i).comp L.vecReal
  have he : feasible L B G =
      {v ∈ G | ∀ i, P i (lift v) ∈ Set.Ioc (c i) (B.hi i)} := by
    apply filter_congr
    intro v hv
    rw [Box.mem]
    refine forall_congr' fun i => ?_
    change (_ ≤ _ ∧ _ ≤ _) ↔ (_ < L.vecReal _ i ∧ L.vecReal _ i ≤ _)
    unfold lift
    rw [vecReal_apply, hc i v hv]
  rw [he]
  exact mem_boxPatterns ..

def residue (n : ℕ) (z : ι → ℤ) : ι → ℤ :=
  fun i => z i % (n : ℤ)

lemma residue_dvd (n : ℕ) (z v : ι → ℤ) :
    (n : ℤ) ∣ residue n z ⬝ᵥ v ↔ (n : ℤ) ∣ z ⬝ᵥ v := by
  apply Int.ModEq.dvd_iff
  unfold dotProduct
  induction (univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact ((Int.mod_modEq ..).mul (Int.ModEq.refl _)).add ih

def response (T : ℝ) (D : Finset (ι → ℤ)) (r : ℕ) (z : ι → ℤ)
    (w : ℕ × (ι → ℤ)) : ℝ :=
  min (#{v ∈ D | v ≠ 0 ∧ (w.1 : ℤ) ∣ w.2 ⬝ᵥ v ∧ (r : ℤ) ∣ z ⬝ᵥ v} : ℝ) T

lemma response_bounds {T : ℝ} (hT : 0 ≤ T) (D : Finset (ι → ℤ)) (r : ℕ) (z : ι → ℤ)
    (w : ℕ × (ι → ℤ)) : response T D r z w ∈ Set.Icc 0 T :=
  ⟨le_min (Nat.cast_nonneg _) hT, min_le_right ..⟩

section
variable [GonLaws.{0}]

def sample (A : Stem ι) (B : Box ι) (T : ℝ) (G : Finset (ι → ℤ)) (b r : ℕ) :=
  response T (feasible (A.node b) B G) r (residue r (A.z b))

lemma signal (A : Stem ι) (B : Box ι) (T : ℝ) (G : Finset (ι → ℤ))
    {b t q r : ℕ} (h : (A.node b).Lin (A.row b)) (hq : 0 < q) (hr : 0 < r)
    (hG : ∀ x ∈ (A.node b).pts B, (A.node b).coord x ∈ G) :
    sample A B T G b r (q, residue q (A.z t)) = A.signal B T b (t,q) r := by
  unfold sample response Stem.signal count
  congr 2
  refine card_bij' (fun v _ => (A.node b).vec v) (fun x _ => (A.node b).coord x)
    ?_ ?_ (fun v _ => coord_vec _ _) ?_
  · simp only [feasible, mem_filter, residue_dvd, mem_pts, A.mix_mem h hr (t,q) hq]
    rintro v ⟨⟨_,hb⟩,hn,h₁,h₂⟩
    refine ⟨fun e => hn ?_, hb, vec_mem .., ?_⟩
    · rw [← coord_vec (A.node b) v, e, (A.node b).lin_coord.zero]
    · rw [A.row_coord h (vec_mem ..), Stem.trial, borrow, coord_vec]
      exact ⟨h₁,h₂⟩
  · simp only [feasible, mem_filter, residue_dvd, mem_pts, A.mix_mem h hr (t,q) hq]
    rintro x ⟨hn,hb,hx,h₁,h₂⟩
    rw [A.row_coord h hx] at h₂
    rw [vec_coord _ hx]
    refine ⟨⟨hG x ((mem_pts ..).mpr ⟨hn,hb,hx⟩), hb⟩, fun e => hn ?_, h₁, h₂⟩
    rw [← vec_coord _ hx, e, vec_zero]
  · simp only [mem_pts, A.mix_mem h hr (t,q) hq]
    exact fun _ hx => vec_coord _ hx.2.2.1

end

def grid (ι : Type) [Fintype ι] (K : ℕ) :=
  Fintype.piFinset fun _ : ι => Icc (-(K:ℤ)) K

lemma mem_grid {K : ℕ} {v : ι → ℤ} : v ∈ grid ι K ↔ ∀ i, |v i| ≤ K := by
  simp [grid, abs_le]

lemma grid_card (K : ℕ) : #(grid ι K) = (2*K+1)^Fintype.card ι := by
  simp [grid, Int.card_Icc]
  congr 1
  omega

lemma residue_mem {n K : ℕ} (hn : 0 < n) (h : n ≤ K) (z : ι → ℤ) :
    residue n z ∈ grid ι K := by
  refine mem_grid.mpr fun i => ?_
  have hn' : (n:ℤ) ≠ 0 := by positivity
  unfold residue
  rw [abs_of_nonneg (Int.emod_nonneg _ hn')]
  have := Int.emod_lt (z i) hn'
  omega

def pool (T : ℝ) (rs : Finset ℕ) (G : Finset (ι → ℤ)) :=
  (boxPatterns ι G lift ×ˢ rs ×ˢ G).image fun (D, r, y) => response T D r y

lemma sample_pool [GonLaws.{0}] (A : Stem ι) (B : Box ι) (T : ℝ) (rs : Finset ℕ)
    (K b : ℕ) {r : ℕ} (hr : r ∈ rs) (hp : 0 < r) (hr' : r ≤ K) :
    sample A B T (grid ι K) b r ∈ pool T rs (grid ι K) :=
  mem_image.mpr ⟨(_,r,_), mem_product.mpr ⟨feasible_mem ..,
    mem_product.mpr ⟨hr, residue_mem hp hr' _⟩⟩, rfl⟩

lemma grid_price {K : Fam ℕ} {C : Cut} (h : ↑K ≪[C] 1) :
    ↑(#(grid ι K)) ≪[C] 1 := by
  simp only [grid_card]
  push_cast
  exact Price.pow_bound (by price [h]) _

lemma pool_price {C : Cut} (T : Fam ℝ) {rs : Fam (Finset ℕ)} {G : Fam (Finset (ι → ℤ))}
    (hr : ↑(#rs) ≪[C] 1) (hg : ↑(#G) ≪[C] 1) :
    ↑(#(pool T rs G)) ≪[C] 1 := by
  have hp : ↑(#(boxPatterns ι G lift)) ≪[C] 1 := by
    refine Price.trans (Price.of_le (always (Nat.cast_nonneg _))
      (always (Nat.cast_le (α := ℝ) |>.mpr (boxPatterns_bound ι G lift)))) ?_
    push_cast
    refine Price.pow_bound (Price.pow_bound (Price.mul_bound (.const _)
      (Price.pow_bound ?_ _)) _) _
    price [hg]
  unfold pool
  apply Price.trans (Price.of_le (always (Nat.cast_nonneg _)) (always
    (Nat.cast_le.mpr card_image_le)))
  simp only [card_product, Nat.cast_mul]
  price [hp, hr, hg]

end Coding


namespace Panel

variable {N Q R : Fam ℝ} {A : Fam (Stem ι)} {s qs rs : Fam (Finset ℕ)}
variable (h : Panel N Q R A s qs rs) {b : Fam ℕ}

include h

open Coding
variable [GonLaws.{0}] {B : Fam (Box ι)}

lemma fit (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower (log N)) B) :
    Ev (∀ x ∈ (A.node b).pts B, (A.node b).coord x ∈ grid ι ⌈R^2⌉₊) := by
  refine ev_forall.mpr fun x => ev_imp.mpr fun hx => ?_
  simp only [mem_pts, ev_and] at hx
  simp only [mem_grid]
  refine ev_forall_static.mpr fun i => ?_
  scale_lp [coord_price _ (h.mesh b hb).price x i, hB.norm hx.2.1, h.dens hb, h.gaps]

lemma encode (hb : Ev (b ∈ s)) (hB : Box.Moderate (subpower (log N)) B)
    {q : Fam ℕ} (hq : Ev (q ∈ qs)) (t : Fam ℕ) :
    Ev ((𝔼 r ∈ rs, sample A B (cap N) (grid ι ⌈R^2⌉₊) b r (q, residue q (A.z t))) =
        (𝔼 r ∈ rs, A.signal B (cap N) b (t,q) r)) := by
  filter_upwards [h.lin hb, h.q.band.positive hq, h.r.band.all_pos, h.fit hb hB]
    with _ hl hp hr hf
  exact expect_congr rfl fun r hi => signal _ _ _ _ hl hp (hr _ hi) hf

/-- Find a nonempty subpanel with average discrepancy log-power small. -/
lemma select [Nontrivial ι] (hB : Box.Moderate (subpower (log N)) B) :
    ∃ u : Fam (Finset ℕ), Ev (u ⊆ s) ∧ Ev u.Nonempty ∧
      𝔼 b ∈ u, A.block B (cap N) b qs rs ≪≪[subpower (log N)] 1 := by
  let K : Fam ℕ := ⌈R^2⌉₊
  let G : Fam (Finset (ι → ℤ)) := grid ι K
  have hg : ↑(#G) ≪[power R] 1 :=
    grid_price (by scale_lp [h.gaps] unfold [K])
  have hprobes : ↑(#(qs ×ˢ G)) ≪[power R] 1 := by
    simp only [card_product, Nat.cast_mul]
    price [h.q.band.card, hg, h.gaps]
  have hrs : ↑(#rs) ≪[power R] 1 := by price [h.r.band.card, h.gaps]
  have hr : Ev (∀ r ∈ rs, 0 < r ∧ r ≤ K) :=
    ev_forall.mpr fun r => ev_imp.mpr fun hr => by
      scale_lp [h.r.band.size r hr, h.gaps] unfold [K]
  have hp := cap_pos h.root.large
  obtain ⟨u,sub,mass,close⟩ := thin_means h.root.large h.gaps.2.2.left h.log_bound
    h.sn (pool (cap N) rs G) (qs ×ˢ G) (fun _ => rs) (sample A B (cap N) G)
    (pool_price _ hrs hg) hprobes hp (by price [h.root.large.log] unfold [cap]) (by
      filter_upwards [hr, hp, h.r.nonempty] with _ hi hj hn
      exact fun _ _ => ⟨hn, fun r hm =>
        ⟨sample_pool _ _ _ _ _ _ hm (hi r hm).1 (hi r hm).2,
         fun _ _ => response_bounds hj.le ..⟩⟩)
  have hu := h.restrict sub (h.mass.trans mass)
  refine ⟨u, sub, hu.sn, hu.transfer hB ?_⟩
  intro b t q hb ht hq
  have hq' : Ev (0 < q ∧ q ≤ K) := by
    scale_lp [h.q.band.size q hq, h.gaps] unfold [K]
  refine (close t b (q,residue q (A.z t)) ht hb ((hq.and hq').mono fun _ hi =>
    mem_product.mpr ⟨hi.1, residue_mem hi.2.1 hi.2.2 _⟩)).congr_left ?_
  filter_upwards [hu.encode ht hB hq t, hu.encode hb hB hq t] with _ hi hj
  exact congrArg₂ (· - ·) hi hj

end Panel
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ray
