module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.ArrayBudget

/-!
# Arithmetic array replacement

`Law.replace` is the two-sided asymptotic. Without joint surjectivity
there is still a lower bound (`Law.lower`), using possibly smaller
lattices for the lower bound, so we have exact densities throughout.
`Law.wide` gives a useful upper bound over wider ranges.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Lat Arith Ultra Real Finset Function
open scoped Classical

namespace Tray

variable {H ι : Type} [Fintype ι] [Fintype H]

/-! ## Prefix decomposition -/

def Arm.lat (t : Arm ι) := t.M.sieve t.row

def Arm.total (t : Arm ι) (s : Finset ℕ) (B : Box ι) :=
  ∑ r ∈ s, (t.lat r).count B

def Arm.has (t : Arm ι) (s : Finset ℕ) (B : Box ι) (k : Row ι) :=
  ∑ r ∈ s, (#((t.lat r).sample B k) : ℝ)

def Arm.main (t : Arm ι) (s : Finset ℕ) (B : Box ι) :=
  ∑ r ∈ s, B.vol * (t.M.dens / r)

def Arm.error (t : Arm ι) (s : Finset ℕ) (B : Box ι) :=
  t.total s B - t.main s B

section

variable [DecidableEq H] {A : Tray H ι} {j : H} {n : H → ℕ} {t : Arm ι}
  {x : ι → ℝ} {r : ℕ}

lemma sum_fronts (I : H → Finset ℕ) (j : H) (f : (H → ℕ) → ℝ) :
    ∑ n ∈ Fintype.piFinset I, f n =
      ∑ n ∈ fronts I j, ∑ r ∈ I j, f (update n j r) := by
  rw [← sum_product']
  refine sum_nbij' (fun n => (update n j 1,n j))
    (fun x => update x.1 j x.2) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => ?_), hn _⟩
    by_cases h : i = j
    · simp [h]
    · simpa [h] using hn i
  · rintro ⟨n,r⟩ hm
    obtain ⟨hn,hr⟩ := mem_product.mp hm
    refine Fintype.mem_piFinset.mpr (fun i => ?_)
    by_cases h : i = j
    · simpa [h]
    · simpa [h] using Fintype.mem_piFinset.mp hn i
  · simp
  · rintro ⟨n,r⟩ hm
    have e : n j = 1 := fronts_at (mem_product.mp hm).1
    simp [← e]
  · simp

omit [Fintype H] in
lemma hit_update (h : n j = 1) :
    A.Hit (update n j r) x ↔ A.Hit n x ∧ (r : ℤ) ∣ A.k j x := by
  constructor
  · intro hd
    refine ⟨fun i => ?_, by simpa using hd j⟩
    by_cases hi : i = j
    · simp [hi,h]
    · simpa [hi] using hd i
  · rintro ⟨hd,hd'⟩ i
    by_cases hi : i = j
    · simpa [hi]
    · simpa [hi] using hd i

variable (B : Box ι)

lemma Sound.subset (h : A.Sound j n t) (hr : 0 < r) :
    (t.lat r).pts B ⊆ A.hits B (update n j r) := by
  intro x hx
  simp only [mem_pts, Arm.lat, h.prim.lin.mem_sieve hr, hits, mem_filter, hit_update h.last] at hx ⊢
  obtain ⟨hne,hb,hm,hd⟩ := hx
  exact ⟨⟨hne,hb,h.sub hm⟩, h.hit x hm, dvd_trans hd (h.dvd x hm)⟩

lemma Sound.exactly (h : A.Sound j n t) (hu : A.Joint) (hr : 0 < r) :
    (t.lat r).pts B = A.hits B (update n j r) := by
  apply Subset.antisymm (h.subset B hr)
  intro x hx
  simp only [mem_pts, Arm.lat, h.prim.lin.mem_sieve hr, hits, mem_filter, hit_update h.last] at hx ⊢
  obtain ⟨⟨hne,hb,hm⟩,hh,hd⟩ := hx
  exact ⟨hne,hb,h.full hu x hm hh, by rw [h.row hu]; exact hd⟩

lemma Sound.model_eq (h : A.Sound j n t) (r : ℕ) :
    A.model B (update n j r) = B.vol * (t.M.dens / r) := by
  have he (i : H) :
      (update n j r i : ℝ) = n i * (if i = j then (r : ℝ) else 1) := by
    by_cases hi : i = j <;> simp [hi, h.last]
  rw [model,h.density,rate,rate]
  simp only [he, prod_mul_distrib, Fintype.prod_ite_eq', div_mul_eq_div_div]

end

variable {N G J : Fam ℝ} {A : Fam (Tray H ι)}

local notation "dH" => Fintype.card H
local notation "C" => subpower N
local notation "F" => subpower (log N)
variable [DecidableEq H] {I : Fam (H → Finset ℕ)} {j : H}
variable {p : Fam ((H → ℕ) → Arm ι)} {n : Fam (H → ℕ)}
variable {B : Fam (Box ι)}

def sum (A : Tray H ι) (B : Box ι) (I : H → Finset ℕ) :=
  ∑ n ∈ Fintype.piFinset I, A.count B n

def expected (A : Tray H ι) (B : Box ι) (I : H → Finset ℕ) :=
  ∑ n ∈ Fintype.piFinset I, A.model B n

lemma Plan.sum_lower (h : Plan N A G J I j p) (B : Fam (Box ι)) :
    Ev (∑ n ∈ fronts I j, (p n).total (I j) B ≤ A.sum B I) := by
  filter_upwards [h.valid, h.positive] with _ hv hp
  rw [Tray.sum,sum_fronts I j]
  apply sum_le_sum
  intro n hn
  exact sum_le_sum fun r hr => Nat.cast_le.mpr (card_le_card
    ((hv n hn).subset B (hp _ _ hr)))

lemma Plan.sum_eq (h : Plan N A G J I j p) (B : Fam (Box ι)) (hu : Ev A.Joint) :
    Ev (∑ n ∈ fronts I j, (p n).total (I j) B = A.sum B I) := by
  filter_upwards [h.valid, h.positive,hu] with _ hv hp hu'
  rw [Tray.sum,sum_fronts I j]
  apply sum_congr rfl
  intro n hn
  refine sum_congr rfl fun r hr => ?_
  rw [Lat.count,Tray.count,(hv n hn).exactly B hu' (hp _ _ hr)]

lemma Plan.expected_eq (h : Plan N A G J I j p) (B : Fam (Box ι)) :
    Ev (∑ n ∈ fronts I j, (p n).main (I j) B = A.expected B I) := by
  filter_upwards [h.valid] with _ hv
  rw [expected,sum_fronts I j]
  apply sum_congr rfl
  intro n hn
  exact sum_congr rfl fun _ _ => ((hv n hn).model_eq ..).symm

/-! ## Coarse estimates -/

lemma Arm.loss (t : Arm ι) (s : Finset ℕ) (B : Box ι) (k : Row ι)
    {G : ℝ} (h : B.area ⊆ (Box.cube G).area) :
    |t.total s B - t.has s B k| ≤ #s * (#(zeros t.M k G) : ℝ) := by
  rw [Arm.total, Arm.has, ← sum_sub_distrib, ← nsmul_eq_mul, ← sum_const]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun r _ => ?_)
  let X := (t.lat r).pts B
  have e : (#X : ℝ) - #{x ∈ X | k x ≠ 0} = #{x ∈ X | k x = 0} := by
    rw [sub_eq_iff_eq_add]
    exact_mod_cast (card_filter_add_card_filter_not (p := fun x => k x = 0)).symm
  rw [Lat.count, Lat.sample,e,abs_of_nonneg (by positivity)]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  simp only [X, mem_filter, mem_pts, zeros] at hx ⊢
  exact ⟨⟨hx.1.1, h hx.1.2.1, sieve_le _ _ _ hx.1.2.2⟩, hx.2⟩

namespace Plan

variable (h : Plan N A G J I j p)
local notation "cost" => bill N (Arm.M (p n)) (Tray.k A j) G

include h

lemma components (n : Fam (H → ℕ)) :
    (p n).M.pressure (Ray.radius ι G) ≪[C] bill N (p n).M (A.k j) G ∧
    ↑(#(zeros (p n).M (A.k j) G)) * N ≪≪[C] bill N (p n).M (A.k j) G := by
  have hp : Ev (0 < (p n).M.pressure (Ray.radius ι G)) :=
    (Ray.radius_pos ι h.pos).mono fun _ hp => pressure_pos _ hp
  scale_lp [h.large, hp, h.big,h.pos] unfold [bill]

lemma loss (hB : Box.Moderate C B) :
    (p n).total (I j) B - (p n).has (I j) B (A.k j) ≪≪[C] cost := by
  have hs : Ev (B.size ≤ G) := by price [hB.size, h.big,h.pos]
  apply saving_via (#(I j) * #(zeros (p n).M (A.k j) G))
  · apply Price.of_abs_le
    filter_upwards [hs,h.pos] with _ hs' hp
    exact (p n).loss _ _ _ (fun _ hx => (Box.mem_cube hp.le).mpr ((Box.norm_size hx).trans hs'))
  · price [(h.components n).2, h.card j]

lemma main (hB : Box.Moderate C B) :
    (p n).main (I j) B ≪[C] (p n).M.dens := by
  simp only [Arm.main, div_eq_mul_inv, ← mul_sum]
  price [h.scale, (h.harmonic j).mono h.toLaw.cuts, hB.vol]

variable (hn : Ev (n ∈ fronts I j))
include hn

lemma point_height {x : Fam (ι → ℝ)} (hx : Ev (x ∈ (p n).M.sub))
    (hb : ‖x‖ ≪[C] 1) :
    ↑(A.k j x) ≪[power N] 1 :=
  h.height x (((h.sound hn).and hx).mono fun _ hi => hi.1.sub hi.2)
    (hb.mono (subpower_le_power N)) j

lemma has (hB : Box.Moderate C B) :
    (p n).has (I j) B (A.k j) ≪[C] (p n).M.count B := by
  apply price_via (∑ x ∈ (p n).M.sample B (A.k j), (#(options (I j) (A.k j x)) : ℝ))
  · apply Price.of_le (always (sum_nonneg fun _ _ => Nat.cast_nonneg _))
    filter_upwards [h.sound hn, h.positive] with _ hv hp
    apply charge
    intro r hr x hx
    simp only [sample, mem_filter, mem_pts, Arm.lat, hv.prim.lin.mem_sieve (hp j r hr)] at hx
    obtain ⟨⟨hne,hb,hm,hd⟩,hz⟩ := hx
    simp only [sample, mem_filter, mem_pts, options]
    exact ⟨⟨⟨hne,hb,hm⟩, hz⟩,hr,dvd_trans hd (hv.dvd x hm)⟩
  · apply price_sum_unit 1
    · simp only [mul_one]
      exact .of_le (always (Nat.cast_nonneg _))
        (always (Nat.cast_le.mpr (card_le_card (filter_subset ..))))
    · intro x hx
      simp only [sample, mem_filter, mem_pts, ev_and] at hx
      exact options_few h.large _ (h.point_height hn hx.1.2.2 (hB.norm hx.1.2.1)) hx.2

lemma stable [Nonempty ι] [GonLaws.{0}] (hB : Box.Moderate C B)
    (high : cost ≪[C] (p n).total (I j) B ∨ cost ≪[C] (p n).error (I j) B) :
    (p n).M.mesh ≪≪[C] 1 ∧ cost ≪[C] (p n).M.dens := by
  have ha := (h.has hn hB).trans ((count_price _ _).trans (countAll_pressure _ hB))
  have hb := (h.main (n := n) hB).trans (dens_pressure _ (always zero_lt_one)).of_base
  have hc : cost ≪[C] (p n).M.pressure 1 := by
    scale_lp [high,ha,hb,h.loss (n := n) hB] unfold [Arm.error]
  have hr := Ray.radius_small ι h.pos h.big
  have hm : (p n).M.mesh ≪≪[C] 1 := by
    by_contra hm
    exact pressure_saving _ (Ray.radius_pos ι h.pos) (always zero_lt_one) hr
      (hr.trans_price (not_saving.mp hm)) ((h.components n).1.trans hc)
  exact ⟨hm,hc.trans (pressure_mesh _ (always zero_lt_one) hm.price)⟩

end Plan

/-! ## Upper bound with wider ranges -/

section

variable {a b : Fam ℝ}
  (hi : Ev (1 ≤ a ∧ a ≤ b ∧ ∀ i, ∀ r ∈ I i, a ≤ r ∧ r ≤ b))

include hi

omit [DecidableEq H] [Fintype H] in
lemma ranges_wide (h : Large N) (hb : b ≪[C] N) :
    Ranges N (1 + log (b/a)) I where
  positive := by
    filter_upwards [hi] with _ ht i r hr
    exact_mod_cast zero_lt_one.trans_le (ht.1.trans (ht.2.2 i r hr).1)
  card i := by
    have hc : Ev (#(I i) ≤ ⌊b⌋₊) := by
      filter_upwards [hi] with _ ht
      have sub : I i ⊆ Ioc 0 ⌊b⌋₊ :=
        fun _ hr => mem_Ioc.mpr ⟨Nat.one_le_cast.mp (ht.1.trans (ht.2.2 _ _ hr).1),
          Nat.le_floor (ht.2.2 _ _ hr).2⟩
      simpa using card_le_card sub
    scale_lp [hc,hb]
  harmonic i := by
    apply price_via (1 + log (2*b/a)) (.of_le (always (sum_nonneg fun _ _ => by positivity))
      (hi.mono fun _ ht => KT.harmonic_interval (zero_lt_one.trans_le ht.1) ht.2.1 (ht.2.2 i)))
    scale_lp [(ev_and.mp hi).1,(ev_and.mp (ev_and.mp hi).2).1]
  scale := by
    rw [ev_and,ev_and] at hi
    have hg : b/a ≍[power N] 1 := by price [hi.1,hi.2.1,h,hb]
    scale_lp [log_price h hg, hi.1, hi.2.1,h]

variable [Nonempty ι] [GonLaws.{0}]

lemma Plan.wide_front (h : Plan N A G (1 + log (b/a)) I j p)
    (hu : Ev A.Joint) (hB : Box.Moderate C B) (hv : 1 ≪[C] B.vol)
    (hn : Ev (n ∈ fronts I j))
    (high : bill N (p n).M (A.k j) G ≪[C] (p n).total (I j) B) :
    (p n).total (I j) B ≪[F] (1 + log (b/a)) * (B.vol * (p n).M.dens) := by
  have he : Ev ((p n).row = A.k j) :=
    ((h.sound hn).and hu).mono fun _ ht => ht.1.row ht.2
  have hr : Regular N (p n).M (A.k j) :=
    ⟨h.large, ((h.sound hn).and he).mono fun _ ht => ht.2 ▸ ht.1.prim,
      (h.stable hn hB (.inl high)).1, fun _ => h.point_height hn⟩
  have hf : (p n).has (I j) B (A.k j) ≪[F] (1 + log (b/a)) * (B.vol * (p n).M.dens) := by
    refine (hr.interval (s := I j) hB hv (hi.mono fun _ ht =>
      ⟨zero_lt_one.trans_le ht.1, ht.2.1, ht.2.2 j⟩)).congr_left ?_
    filter_upwards [he] with _ he'
    simp only [Arm.has, Arm.lat, he']
  scale_lp [hf,high,h.loss (n := n) hB,h.toLaw.cuts]

end

/-- Upper bound for wider ranges, paying a power of the harmonic length. -/
lemma Law.wide [Nonempty H] [Nonempty ι] [GonLaws.{0}]
    (h : Law N A) (hu : Ev A.Joint) (hB : Box.Moderate C B) (hv : 1 ≪[C] B.vol)
    {a b : Fam ℝ} (hi : Ev (1 ≤ a ∧ a ≤ b ∧ ∀ i, ∀ r ∈ I i, a ≤ r ∧ r ≤ b))
    (hb : b ≪[C] N) :
    A.sum B I ≪[F] N ^ dH * (1 + log (b/a)) ^ dH * B.vol := by
  let j : H := Classical.ofNonempty
  obtain ⟨G,p,q⟩ := h.plan (ranges_wide hi h.large hb) j
  have hg : 1 ≪[C] (1 + log (b/a)) ^ dH := by
    simpa only [one_pow] using (q.scale.pow dH).2
  refine Price.trans (.of_eq ((q.sum_eq B hu).mono fun _ => Eq.symm)) ?_
  refine price_sum_dual h.cuts (by price [hg,hv,h.large])
    (fun n => (1 + log (b/a)) * (B.vol * (p n).M.dens))
    (fun n => bill N (p n).M (A.k j) G)
    ?_ ?_ ?_ (fun n => q.wide_front hi hu hB hv)
  · filter_upwards [hi,h.large.gt 0,q.pos] with _ ht hp hg' n _
    exact ⟨mul_nonneg (add_nonneg zero_le_one (log_nonneg
      ((one_le_div (zero_lt_one.trans_le ht.1)).mpr ht.2.1)))
        (mul_nonneg B.vol_nonneg (p n).M.dens_pos.le),
      bill_nn hp _ _ hg'⟩
  · simp only [← mul_sum]
    price [q.density_sum]
  · price [q.bill_sum,hg,hv]

/-! ## Asymptotic formula -/

structure Narrow (N : Fam ℝ) (I : Fam (H → Finset ℕ)) : Prop where
  sized : ∀ i, Ray.Sized (subpower (log N)) (I i) N
  interval : ∀ i, Ev (Ray.Interval (I i))

omit [DecidableEq H] in
lemma Narrow.ranges (hs : Narrow N I) (h : Large N) :
    Ranges N 1 I where
  positive := ev_forall_static.mpr fun i => (hs.sized i).all_pos
  card i := by price [(hs.sized i).card,h.gap_log]
  harmonic i := by
    apply price_sum_unit N⁻¹ (by price [(hs.sized i).card])
    intro r hr
    price [(hs.sized i).size r hr]
  scale := by price

lemma Plan.narrow_density (h : Plan N A G 1 I j p) (hs : Narrow N I)
    (hn : Ev (n ∈ fronts I j)) :
    (p n).M.dens ≍[F] N := by
  have point (i : H) :
      (n i : ℝ) * (if i = j then N else 1) ≍[F] N := by
    by_cases hi : i = j
    · subst i
      refine Comparable.of_eq ?_
      filter_upwards [hn] with _ ht
      simp [fronts_at ht]
    · simp only [hi, ↓reduceIte,mul_one]
      apply (hs.sized i).size
      filter_upwards [hn] with _ ht
      simpa [hi] using Fintype.mem_piFinset.mp ht i
  have prod := comparable_prod_pow (v := univ) (fun i _ => point i)
  simp only [prod_mul_distrib, Fintype.prod_ite_eq', card_univ] at prod
  refine Comparable.trans (.of_eq ((h.sound hn).mono fun _ ht => ht.density)) ?_
  price [prod,h.density,h.large] unfold [rate]

lemma Plan.narrow_point (h : Plan N A G 1 I j p) (hn : Ev (n ∈ fronts I j))
    (hz : Ev (zeros (p n).M (A.k j) G = ∅))
    {x : Fam (ι → ℝ)} (hx : Ev (x ∈ (p n).M.sub)) (hb : ‖x‖ ≪[C] 1) :
    ↑((p n).row x) ≪[power N] 1 ∧ (Ev (x ≠ 0) → Ev ((p n).row x ≠ 0)) := by
  have bound : Ev (‖x‖ ≤ G) := by price [hb,h.big,h.pos]
  have hh : Ev (((p n).row x).natAbs ≤ (A.k j x).natAbs ∧ (x ≠ 0 → (p n).row x ≠ 0)) := by
    filter_upwards [h.sound hn, hx,bound,hz,h.pos] with _ ht hm hb' he hp
    by_cases hx' : x = 0
    · simp [hx',ht.prim.lin.zero]
    have hne : A.k j x ≠ 0 := by
      intro hf
      have mem : x ∈ zeros (p n).M (A.k j) G :=
        mem_filter.mpr ⟨(mem_pts ..).mpr ⟨hx',(Box.mem_cube hp.le).mpr hb',hm⟩,hf⟩
      simp [he] at mem
    have hd := ht.dvd x hm
    exact ⟨Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.natAbs_dvd_natAbs.mpr hd),
      fun _ => ne_zero_of_dvd_ne_zero hne hd⟩
  rw [ev_and,ev_imp] at hh
  exact ⟨by scale_lp [hh.1,h.point_height hn hx hb], hh.2⟩

variable [Nontrivial ι] [GonLaws.{0}]

lemma Plan.narrow_front (h : Plan N A G 1 I j p) (hs : Narrow N I)
    (hB : Box.Moderate F B) (hn : Ev (n ∈ fronts I j))
    (high : bill N (p n).M (A.k j) G ≪[C] (p n).error (I j) B) :
    (p n).error (I j) B ≪≪[F] (p n).M.dens := by
  obtain ⟨hm,hc⟩ := h.stable hn (hB.mono h.toLaw.cuts) (.inr high)
  have hd := h.narrow_density hs hn
  have hz : Ev (#(zeros (p n).M (A.k j) G) = 0) := by
    scale_lp [(h.components n).2, hc, hd.mono h.toLaw.cuts]
  simp only [card_eq_zero] at hz
  have ray : Ray.Law N (p n).M (p n).row :=
    ⟨⟨h.large, (h.sound hn).mono fun _ ht => ht.prim, hm,
      fun _ hx hb => (h.narrow_point hn hz hx hb).1⟩,
      hd, fun _ hx hne hb => (h.narrow_point hn hz hx hb).2 hne⟩
  simp only [Arm.error, Arm.total, Arm.main, ← sum_sub_distrib]
  exact (ray.estimate hB (hs.sized j) (hs.interval j)).trans_price hd.2

lemma Plan.narrow (h : Plan N A G 1 I j p) (hs : Narrow N I)
    (hB : Box.Moderate F B) :
    (∑ n ∈ fronts I j, (p n).total (I j) B) - A.expected B I ≪≪[F] N ^ dH := by
  have key : ∑ n ∈ fronts I j, (p n).error (I j) B ≪≪[F] N ^ dH := by
    refine saving_sum_dual h.toLaw.cuts (by price [h.large]) (fun n => (p n).M.dens) _ ?_
      ?_ h.bill_sum (fun _ => h.narrow_front hs hB)
    · filter_upwards [h.large.gt 0,h.pos] with _ hp hg n _
      exact ⟨dens_pos _ |>.le, bill_nn hp _ _ hg⟩
    · simpa using h.density_sum
  simp only [Arm.error, sum_sub_distrib] at key
  exact key.congr_left ((h.expected_eq B).mono fun _ he => by rw [he])

variable [Nonempty H]

/-- The arithmetic array lower bound. -/
lemma Law.lower (h : Law N A) (hs : Narrow N I)
    (hB : Box.Moderate F B) :
    max 0 (A.expected B I - A.sum B I) ≪≪[F] N ^ dH := by
  obtain ⟨G,p,q⟩ := h.plan (hs.ranges h.large) Classical.ofNonempty
  scale_lp +full [q.narrow hs hB,q.sum_lower B]

/-- Arithmetic array replacement theorem. -/
lemma Law.replace (h : Law N A) (hu : Ev A.Joint)
    (hs : Narrow N I) (hB : Box.Moderate F B) :
    A.sum B I - A.expected B I ≪≪[F] N ^ dH := by
  obtain ⟨G,p,q⟩ := h.plan (hs.ranges h.large) Classical.ofNonempty
  scale_lp +full [q.narrow hs hB,q.sum_eq B hu]

end Tray
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
