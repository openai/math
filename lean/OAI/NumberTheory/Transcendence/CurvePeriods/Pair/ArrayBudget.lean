module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.RayRectangles

/-!
# The arithmetic array: prefix budgets

After fixing as many moduli as possible except one, the sum over the
last modulus should be a valid "ray" problem (single-modulus averaging).
To control exceptional prefixes we construct a coarse budget (at the
power scale), controlling short-vector pressure and failures of the
kernel gap, and simultaneously a fine budget (at the logarithmic scale),
paying for ray estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Lat Arith Ultra Real Finset Function
open scoped Classical

/-- Data for the array. -/
structure Tray (H ι : Type) [Fintype ι] where
  L : Lat ι
  k : H → Row ι

namespace Tray

variable {H ι : Type} [Fintype ι]

def Lin (A : Tray H ι) := ∀ i, A.L.Lin (A.k i)

def Joint (A : Tray H ι) := ∀ v : H → ℤ, ∃ x ∈ A.L.sub, ∀ i, A.k i x = v i

def Hit (A : Tray H ι) (n : H → ℕ) (x : ι → ℝ) :=
  ∀ i, (n i : ℤ) ∣ A.k i x

def hits (A : Tray H ι) (B : Box ι) (n : H → ℕ) :=
  {x ∈ A.L.pts B | A.Hit n x}

def count (A : Tray H ι) (B : Box ι) (n : H → ℕ) : ℝ :=
  #(A.hits B n)

/-! ## Cut construction -/

section

variable {A : Tray H ι} {n : H → ℕ} {M : Lat ι} {j : H}

private structure Partial (A : Tray H ι) (n : H → ℕ) (s : Finset H) (M : Lat ι) : Prop where
  sub : M.sub ≤ A.L.sub
  hit : ∀ x ∈ M.sub, ∀ i ∈ s, (n i : ℤ) ∣ A.k i x
  density : M.dens = A.L.dens / ∏ i ∈ s, (n i : ℝ)
  full : A.Joint → ∀ x ∈ A.L.sub, (∀ i ∈ s, (n i : ℤ) ∣ A.k i x) → x ∈ M.sub

private lemma Partial.primitive {s : Finset H} (h : Partial A n s M)
    (hl : A.Lin) (hj : A.Joint) (hfree : j ∈ s → n j = 1) : M.Primitive (A.k j) := by
  obtain ⟨x,hx,e⟩ := hj (fun i => if i = j then 1 else 0)
  refine ⟨(hl j).mono h.sub, x, h.full hj x hx (fun i hi => ?_), by simp [e]⟩
  by_cases he : i = j
  · subst i; simp [hfree hi]
  · simp [e, he]

private lemma exists_partial [Nonempty ι] [GonLaws.{0}] (hl : A.Lin)
    (hn : ∀ i, 0 < n i) (s : Finset H) : ∃ M, Partial A n s M := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A.L, le_rfl, by simp, by simp, fun _ _ hx _ => hx⟩
  | @insert j s hj ih =>
    obtain ⟨M,h⟩ := ih
    obtain ⟨k,hk,⟨a,ha⟩,he⟩ := exists_part ((hl j).mono h.sub)
    refine ⟨M.sieve k (n j), (sieve_le ..).trans h.sub, ?_, ?_, ?_⟩
    · intro x hx₀ i hi
      obtain ⟨hx,hd⟩ := (hk.lin.mem_sieve (hn j)).mp hx₀
      rcases mem_insert.mp hi with rfl | hi
      · rw [ha x hx]; exact dvd_mul_of_dvd_right hd _
      · exact h.hit _ hx _ hi
    · rw [hk.dens (hn j), h.density, prod_insert hj, div_mul_eq_div_div_swap]
    · intro hu x hx hd
      rw [hk.lin.mem_sieve (hn j), he (h.primitive hl hu (fun e => (hj e).elim))]
      exact ⟨h.full hu x hx (fun i hi => hd i (mem_insert_of_mem hi)), hd _ (mem_insert_self ..)⟩

structure Arm (ι : Type) [Fintype ι] where
  M : Lat ι
  row : Row ι

variable [Fintype H]

def rate (A : Tray H ι) (n : H → ℕ) := A.L.dens / ∏ i, (n i : ℝ)
def model (A : Tray H ι) (B : Box ι) (n : H → ℕ) := B.vol * A.rate n

/-- A lattice of known density contributing to the desired count. -/
lemma Lin.exists_cut [Nonempty ι] [GonLaws.{0}] (hl : A.Lin) (hn : ∀ i, 0 < n i) :
    ∃ M : Lat ι, M.dens = A.rate n ∧ M.sub ≤ A.L.sub ∧ ∀ x ∈ M.sub, A.Hit n x := by
  obtain ⟨M,h⟩ := exists_partial hl hn univ
  exact ⟨M,h.density,h.sub,fun x hx i => h.hit x hx i (mem_univ _)⟩

structure Sound (A : Tray H ι) (j : H) (n : H → ℕ) (t : Arm ι) : Prop where
  last : n j = 1
  sub : t.M.sub ≤ A.L.sub
  hit : ∀ x ∈ t.M.sub, A.Hit n x
  density : t.M.dens = A.rate n
  full : A.Joint → ∀ x ∈ A.L.sub, A.Hit n x → x ∈ t.M.sub
  prim : t.M.Primitive t.row
  dvd : ∀ x ∈ t.M.sub, t.row x ∣ A.k j x
  row : A.Joint → t.row = A.k j

lemma Lin.exists_arm [Nonempty ι] [GonLaws.{0}] (hl : A.Lin)
    (hn : ∀ i, 0 < n i) (hj : n j = 1) : ∃ t, A.Sound j n t := by
  obtain ⟨M,h⟩ := exists_partial hl hn univ
  obtain ⟨k,hk,⟨a,ha⟩,he⟩ := exists_part ((hl j).mono h.sub)
  refine ⟨⟨M,k⟩, hj, h.sub, fun x hx i => h.hit x hx i (mem_univ _), h.density,
    fun hu x hx hd => h.full hu x hx (fun i _ => hd i), hk, ?_,
    fun hu => he (h.primitive hl hu (fun _ => hj))⟩
  intro x hx
  rw [ha x hx]
  exact dvd_mul_left ..

end

/-! ## Asymptotic regime -/

variable [Fintype H]

def supp (A : Tray H ι) (x : ι → ℝ) : Finset H := {i | A.k i x ≠ 0}

lemma mem_supp (A : Tray H ι) (x : ι → ℝ) (i : H) :
    i ∈ A.supp x ↔ A.k i x ≠ 0 := by simp [supp]

def band (A : Tray H ι) (S : Finset H) (r : ℝ) :=
  {x ∈ A.L.pts (Box.cube r) | A.supp x = S}

variable {N G J : Fam ℝ} {A : Fam (Tray H ι)}

local notation "dH" => Fintype.card H
local notation "C" => subpower N
local notation "F" => subpower (log N)

/-- Conditions on the arithmetic array. -/
structure Law (N : Fam ℝ) (A : Fam (Tray H ι)) : Prop where
  large : Large N
  lin : Ev A.Lin
  density : A.L.dens ≍[subpower (log N)] N ^ dH
  mesh : A.L.mesh ≪≪[subpower N] 1
  height : ∀ x : Fam (ι → ℝ), Ev (x ∈ A.L.sub) → ‖x‖ ≪[power N] 1 →
    ∀ i : H, ↑(A.k i x) ≪[power N] 1
  sparse : ∀ S : Finset H, S ≠ univ →
    ∀ r : Fam ℝ, Gap r N → ↑(#(A.band S r)) ≪≪[subpower N] N ^ #S

structure Ready (N : Fam ℝ) (A : Fam (Tray H ι)) (G : Fam ℝ) : Prop extends Law N A where
  pos : Ev (0 < G)
  big : 1 ≪≪[subpower N] G
  upper : G ≪[subpower N] N
  thick : A.L.mesh ≪[subpower N] Ray.radius ι G
  bands : ∀ S : Finset H, S ≠ univ →
    ↑(#(A.band S G)) ≪[subpower N] N ^ #S / G

lemma Law.cuts (h : Law N A) : F ≤ C :=
  (subpower_le_power _).trans h.large.gap_log.le

lemma Law.ready [Nonempty ι] (h : Law N A) : ∃ G : Fam ℝ, Ready N A G := by
  let p : Fam (ℝ → Prop) := fun r => r ≤ N ∧ A.L.mesh ≤ Ray.radius ι r ∧
        ∀ S : Finset H, S ≠ univ → #(A.band S r) ≤ N ^ #S / r
  have claim : ∀ r : Fam ℝ, Gap r N → Ev (p r) := by
    unfold p
    intro r hr
    refine ev_and.mpr ⟨by price [hr], ev_and.mpr ⟨?_, ?_⟩⟩
    · price [hr, h.mesh] scale [show 0 < (Fintype.card ι : ℝ) from
        Nat.cast_pos.mpr Fintype.card_pos] unfold [Ray.radius]
    · refine ev_forall_static.mpr fun S => ev_imp.mpr fun hs => ?_
      price [hr, h.sparse S ((ev_const _).mp hs) r hr]
  obtain ⟨ε, he, hp⟩ := underspill_power h.large claim
  unfold p at hp
  rw [ev_and,ev_and,ev_forall_static] at hp
  exact ⟨N^ε, h, by price [h.large], by price [h.large] scale [he],
    by price [h.large,hp.1], by price [hp.2.1, always A.L.mesh_pos],
    fun S hs => by price [ev_imp.mp (hp.2.2 S) (always hs)]⟩

/-! ## Ranges and planning the prefix lattices -/

structure Ranges (N J : Fam ℝ) (I : Fam (H → Finset ℕ)) : Prop where
  positive : Ev (∀ i, ∀ r ∈ I i, 0 < r)
  card : ∀ i, ↑(#(I i)) ≪[subpower N] N
  harmonic : ∀ i, ∑ r ∈ I i, (r : ℝ)⁻¹ ≪[subpower (log N)] J
  scale : J ≍[subpower N] 1

variable [DecidableEq H] {I : Fam (H → Finset ℕ)} {j : H}
variable {p : Fam ((H → ℕ) → Arm ι)} {n : Fam (H → ℕ)}

def fronts (I : H → Finset ℕ) (j : H) := Fintype.piFinset (update I j {1})

lemma fronts_at {I : H → Finset ℕ} {n : H → ℕ} (hn : n ∈ fronts I j) :
    n j = 1 := by simpa using Fintype.mem_piFinset.mp hn j

structure Plan (N : Fam ℝ) (A : Fam (Tray H ι)) (G J : Fam ℝ) (I : Fam (H → Finset ℕ))
    (j : H) (p : Fam ((H → ℕ) → Arm ι)) : Prop
    extends Ready N A G, Ranges N J I where
  valid : Ev (∀ n ∈ fronts I j, A.Sound j n (p n))

lemma Plan.sound (h : Plan N A G J I j p) (hn : Ev (n ∈ fronts I j)) :
    Ev (A.Sound j n (p n)) := (h.valid.and hn).mono fun _ hi => hi.1 n hi.2

lemma Law.plan [Nonempty ι] [GonLaws.{0}] (h : Law N A)
    (hI : Ranges N J I) (j : H) :
    ∃ G : Fam ℝ, ∃ p : Fam ((H → ℕ) → Arm ι), Plan N A G J I j p := by
  obtain ⟨G,hr⟩ := h.ready
  have claim : Ev (∃ f : (H → ℕ) → Arm ι, ∀ n ∈ fronts I j, A.Sound j n (f n)) := by
    filter_upwards [h.lin, hI.positive] with _ hl hp
    have ex (n) (hn : n ∈ fronts I j) : ∃ t, A.Sound j n t := by
      refine hl.exists_arm (fun i => ?_) (fronts_at hn)
      by_cases hi : i = j
      · simp [hi, fronts_at hn]
      exact hp i _ (by simpa [hi] using Fintype.mem_piFinset.mp hn i)
    let : Nonempty (Arm ι) := ⟨A.L,A.k j⟩
    choose! f hf using ex
    exact ⟨f,hf⟩
  obtain ⟨p,hp⟩ := ev_exists.mp claim
  exact ⟨G,p,hr,hI,hp⟩

lemma price_prod_adjust {D : Cut} {f : Fam (H → ℝ)} {Z M : Fam ℝ} (j : H)
    (h : ∀ i, f i * (if i = j then Z else 1) ≪[D] M) :
    (∏ i, f i) * Z ≪[D] M ^ dH := by
  simpa only [prod_mul_distrib, Fintype.prod_ite_eq', card_univ] using price_prod_pow (v := univ) (fun i _ => h i)

lemma Ranges.fronts_card (h : Ranges N J I) (j : H) :
    ↑(#(fronts I j)) * N ≪[C] N ^ dH := by
  simp only [fronts, Fintype.card_piFinset, Nat.cast_prod]
  apply price_prod_adjust j
  intro i
  by_cases hi : i = j
  · simp [hi]; exact .refl _
  · simpa [hi] using h.card i

/-- Total density cost (with one factor J for the last modulus). -/
lemma Plan.density_sum (h : Plan N A G J I j p) :
    (∑ n ∈ fronts I j, (p n).M.dens) * J ≪[F] N ^ dH * J ^ dH := by
  have harm :
      (∏ i, ∑ r ∈ update I j {1} i, (r : ℝ)⁻¹) * J ≪[F] J ^ dH := by
    apply price_prod_adjust j
    intro i
    by_cases hi : i = j
    · simp [hi]; exact .refl _
    · simpa [hi] using h.harmonic i
  apply (h.density.1.mul harm).congr_left
  filter_upwards [h.valid] with _ hi
  rw [prod_univ_sum, ← mul_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro n hn
  rw [(hi n hn).density, prod_inv_distrib, rate, div_eq_mul_inv]

/-! ## Incidence estimates -/

lemma charge {α β : Type*} {s : Finset α} {t : Finset β}
    {Y : α → Finset β} {Z : β → Finset α}
    (h : ∀ i ∈ s, ∀ x ∈ Y i, x ∈ t ∧ i ∈ Z x) :
    ∑ i ∈ s, (#(Y i) : ℝ) ≤ ∑ x ∈ t, (#(Z x) : ℝ) := by
  calc
    _ ≤ ∑ i ∈ s, ∑ x ∈ t, if i ∈ Z x then 1 else (0:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      rw [sum_boole]
      exact_mod_cast card_le_card (show Y i ⊆ {x ∈ t | i ∈ Z x} from
        fun _ hx => mem_filter.mpr (h i hi _ hx))
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun x _ => ?_
      rw [sum_boole]
      exact_mod_cast card_le_card (show {i ∈ s | i ∈ Z x} ⊆ Z x from
        fun _ hi => (mem_filter.mp hi).2)

def options (s : Finset ℕ) (z : ℤ) := {r ∈ s | ((r:ℕ) : ℤ) ∣ z}

lemma options_card (s : Fam (Finset ℕ)) (z : Fam ℤ) :
    ↑(#(options s z)) ≪[base] ↑(#s) :=
  .of_le (always (Nat.cast_nonneg _)) (always (Nat.cast_le.mpr (card_le_card (filter_subset ..))))

lemma options_few (h : Large N) (s : Fam (Finset ℕ)) {z : Fam ℤ}
    (hz : ↑z ≪[power N] 1) (hne : Ev (z ≠ 0)) :
    ↑(#(options s z)) ≪[C] 1 := by
  refine price_via (KT.tau z.natAbs) (.of_le (always (Nat.cast_nonneg _)) ?_)
    (KT.tau_price h (by scale_lp [hz]))
  filter_upwards [hne] with _ hz'
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  exact Nat.mem_divisors.mpr ⟨Int.ofNat_dvd.mp (Int.dvd_natAbs.mpr (mem_filter.mp hn).2),
    Int.natAbs_ne_zero.mpr hz'⟩

def choices (A : Tray H ι) (I : H → Finset ℕ) (j : H) (x : ι → ℝ) :=
  Fintype.piFinset fun i => options (update I j {1} i) (A.k i x)

lemma Plan.choices (h : Plan N A G J I j p) (S : Finset H)
    {x : Fam (ι → ℝ)} (hx : Ev (x ∈ A.L.pts (Box.cube G))) (hs : Ev (A.supp x = S))
    {Z : Fam ℝ} (hz : Z ≪[C] N) (hc : Ev (A.k j x ≠ 0 → Z = 1)) :
    ↑(#(A.choices I j x)) * N ^ #S * Z ≪[C] N ^ dH := by
  simp only [Tray.choices, Fintype.card_piFinset, Nat.cast_prod]
  have identity [Step] : N ^ #S = ∏ i, if i ∈ S then N else 1 := by
    simp

  simp only [identity, ← prod_mul_distrib]
  apply price_prod_adjust j
  intro i
  have ne (hi : i ∈ S) : Ev (A.k i x ≠ 0) :=
    hs.mono fun _ he => (mem_supp ..).mp (by rwa [he])
  by_cases he : i = j
  · subst i
    have ho : ↑(#(options {1} (A.k j x))) ≪[base] 1 := by
      simpa using options_card {1} (A.k j x)
    by_cases hj : j ∈ S
    · simp [hj]
      price [ho, ev_imp.mp hc (ne hj)]
    · simp [hj]
      price [ho,hz]
  simp only [he, ↓reduceIte, update_of_ne he, mul_one]
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    simp only [mem_pts, ev_and] at hx
    have hh := h.height x hx.2.2
      ((Box.moderate_cube (by price [h.upper,h.large])).norm hx.2.1) i
    price [options_few h.large (I i) hh (ne hi)]
  · simpa only [hi, ↓reduceIte, mul_one] using (options_card (I i) (A.k i x)).of_base.trans (h.card i)

lemma Plan.incidence (h : Plan N A G J I j p)
    {Y : Fam ((H → ℕ) → Finset (ι → ℝ))} (X : Fam (Finset (ι → ℝ)))
    (hx : Ev (X ⊆ A.L.pts (Box.cube G)))
    (hy : Ev (∀ n ∈ fronts I j, ∀ x ∈ Y n, x ∈ X ∧ x ∈ (p n).M.sub))
    (full : ↑(#{x ∈ X | A.supp x = univ}) ≪[C] N ^ dH / G)
    {Z : Fam ℝ} (hz : Z ≪[C] N) (hnz : Ev (Z ≠ 0)) (hc : Ev (∀ x ∈ X, A.k j x ≠ 0 → Z = 1)) :
    ∑ n ∈ fronts I j, (#(Y n) : ℝ) ≪[C] N ^ dH / G / Z := by
  apply price_via (∑ x ∈ X, (#(A.choices I j x) : ℝ))
  · apply Price.of_le (always (sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
    filter_upwards [hy, h.valid] with _ hy' hp
    apply charge
    intro n hn x hxy
    obtain ⟨hx₁,hx₂⟩ := hy' n hn x hxy
    exact ⟨hx₁, Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp hn i, (hp n hn).hit x hx₂ i⟩⟩
  refine Price.trans (.of_eq (always (sum_fiberwise_of_maps_to
    (fun x _ => mem_univ (A.supp x)) _).symm)) ?_
  apply Price.sum
  intro S _
  have card : ↑(#{x ∈ X | A.supp x = S}) ≪[C] N ^ #S / G := by
    by_cases hs : S = univ
    · simpa only [hs, card_univ] using full
    refine Price.trans (.of_le (always (Nat.cast_nonneg _)) ?_) (h.bands S hs)
    filter_upwards [hx] with _ hsub
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx'
    simp only [band, mem_filter] at *
    exact ⟨hsub hx'.1,hx'.2⟩
  apply price_sum_unit (N ^ dH / N ^ #S / Z)
  · price [card,h.large]
  intro x hm
  simp only [mem_filter, ev_and] at hm
  have hx' : Ev (x ∈ A.L.pts (Box.cube G)) := (hx.and hm.1).mono fun _ hi => hi.1 hi.2
  have hb := h.choices S hx' hm.2 hz ((hc.and hm.1).mono fun _ hi => hi.1 _ hi.2)
  price [hb,h.large,hnz]

/-- Kernel points, nonzero. -/
def zeros (M : Lat ι) (k : Row ι) (G : ℝ) :=
  {x ∈ M.pts (Box.cube G) | k x = 0}

/-- Coarse-scale budget attached to a prefix lattice. -/
def bill (N : ℝ) (M : Lat ι) (k : Row ι) (G : ℝ) :=
  M.pressure (Ray.radius ι G) + #(zeros M k G) * N * G

lemma bill_nn {N G : ℝ} (h : 0 < N) (M : Lat ι) (k : Row ι) (hp : 0 < G) :
    0 ≤ bill N M k G := by
  unfold bill
  exact add_nonneg (M.pressure_pos (by unfold Ray.radius; positivity)).le (by positivity)

lemma Plan.zeros_sum (h : Plan N A G J I j p) :
    ∑ n ∈ fronts I j, (#(zeros (p n).M (A.k j) G) : ℝ) ≪[C] N ^ dH / G / N := by
  refine h.incidence (zeros A.L (A.k j) G) (always (fun hx => (mem_filter.mp hx).1))
    ?_ ?_ (.refl _) (by price [h.large]) ?_
  · filter_upwards [h.valid] with _ hv n hn x hx
    simp only [zeros, mem_filter, mem_pts] at hx ⊢
    exact ⟨⟨⟨hx.1.1, hx.1.2.1, (hv n hn).sub hx.1.2.2⟩, hx.2⟩, hx.1.2.2⟩
  · apply price_zero
    apply always
    intro
    rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro x hx he
    have hm : j ∈ A.supp x := by rw [he]; apply mem_univ
    exact ((mem_supp ..).mp hm) (mem_filter.mp hx).2
  · exact always fun _ hx hn => (hn (mem_filter.mp hx).2).elim

variable [Nonempty ι] [GonLaws.{0}]

lemma Plan.pressure_sum (h : Plan N A G J I j p) :
    ∑ n ∈ fronts I j, (p n).M.pressure (Ray.radius ι G) ≪[C] N ^ dH := by
  have hr := Ray.radius_pos ι h.pos
  let B : Fam (Box ι) := Box.cube (Ray.radius ι G)
  have short :
      ∑ n ∈ fronts I j, (p n).M.count B ≪[C] N ^ dH / G := by
    apply price_via (N ^ dH / G / 1) _ (by price)
    refine h.incidence (A.L.pts B) ?_ ?_ ?_ (by price [h.large]) (by price)
      (always fun _ _ _ => rfl)
    · have hg : Ev (Ray.radius ι G ≤ G) := by
        price [Ray.radius_small ι h.pos h.big, h.big, h.pos]
      filter_upwards [hr, hg] with _ hr' hg' x hx
      simp only [mem_pts, B, Box.mem_cube hr'.le, Box.mem_cube (hr'.le.trans hg')] at hx ⊢
      exact ⟨hx.1, hx.2.1.trans hg', hx.2.2⟩
    · filter_upwards [h.valid] with _ hv n hn x hx
      rw [mem_pts] at hx ⊢
      exact ⟨⟨hx.1,hx.2.1,(hv n hn).sub hx.2.2⟩,hx.2.2⟩
    · apply price_via (A.L.count B) (.of_le (always (Nat.cast_nonneg _)) (always
        (Nat.cast_le.mpr (card_le_card (filter_subset ..)))))
      refine (count_price _ _).trans ?_
      price [pressure_mesh A.L hr h.thick, h.density.mono h.toLaw.cuts,
        Ray.radius_pow ι h.pos,h.pos] unfold [pressure,B]
  have budget :
      (∑ n ∈ fronts I j, (p n).M.count B) * G + #(fronts I j) * G ≪[C] N ^ dH := by
    price [short,h.upper,h.toRanges.fronts_card j]
  refine budget.congr_left ?_
  filter_upwards [hr, Ray.radius_pow ι h.pos] with _ hr' he
  simp [pressure_eq _ hr'.le, he, B, sum_add_distrib, ← sum_mul]

lemma Plan.bill_sum (h : Plan N A G J I j p) :
    ∑ n ∈ fronts I j, bill N (p n).M (A.k j) G ≪[C] N ^ dH := by
  simp only [bill, sum_add_distrib, ← sum_mul]
  price [h.zeros_sum,h.pressure_sum]

end Tray

/-! ## Combining two budgets -/

namespace Ultra

variable {α : Type*} {s : Fam (Finset α)} {f : Fam (α → ℝ)}
  {D E : Cut} {X : Fam ℝ}

private lemma pool (nz : Ev (X ≠ 0))
    (a b : Fam (α → ℝ)) (nn : Ev (∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i))
    (ha : ∑ i ∈ s, a i ≪[D] X) (hb : ∑ i ∈ s, b i ≪[E] X) :
    ∃ g : Fam (α → ℝ), Ev (∀ i ∈ s, 0 ≤ g i) ∧ (∑ i ∈ s, g i ≪[D] X) ∧
      ∀ i : Fam α, Ev (i ∈ s) → a i ≪[D] g i ∧ b i ≪[E] g i := by
  let z : Fam ℝ := |X| / (|X| + |∑ i ∈ s, b i|)
  have hz : Ev (0 ≤ z) ∧ 1 ≪[E] z ∧ z * (∑ i ∈ s, b i) ≪[D] X := by
    scale_lp [nz,hb] unfold [z]
  refine ⟨fun i => a i + z*b i, ?_, by simpa only [sum_add_distrib, ← mul_sum] using ha.add hz.2.2,
    fun i hi => ?_⟩
  · filter_upwards [nn,hz.1] with _ hn hp i hi
    exact add_nonneg (hn i hi).1 (mul_nonneg hp (hn i hi).2)
  · have hn : Ev (0 ≤ a i ∧ 0 ≤ b i) := (nn.and hi).mono fun _ hi => hi.1 _ hi.2
    scale_lp [hn,hz]

lemma price_sum_dual (de : D ≤ E) (nz : Ev (X ≠ 0))
    (a b : Fam (α → ℝ)) (nn : Ev (∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i))
    (ha : ∑ i ∈ s, a i ≪[D] X) (hb : ∑ i ∈ s, b i ≪[E] X)
    (h : ∀ i : Fam α, Ev (i ∈ s) → b i ≪[E] f i → f i ≪[D] a i) :
    ∑ i ∈ s, f i ≪[D] X := by
  obtain ⟨g,hn,hg,hp⟩ := pool nz a b nn ha hb
  refine price_sum_via g hn hg (fun i hi => ?_)
  scale_lp [de,hp i hi,h i hi]

lemma saving_sum_dual (de : D ≤ E) (nz : Ev (X ≠ 0))
    (a b : Fam (α → ℝ)) (nn : Ev (∀ i ∈ s, 0 ≤ a i ∧ 0 ≤ b i))
    (ha : ∑ i ∈ s, a i ≪[D] X) (hb : ∑ i ∈ s, b i ≪[E] X)
    (h : ∀ i : Fam α, Ev (i ∈ s) → b i ≪[E] f i → f i ≪≪[D] a i) :
    ∑ i ∈ s, f i ≪≪[D] X := by
  obtain ⟨g,hn,hg,hp⟩ := pool nz a b nn ha hb
  refine saving_sum g hn nz hg (fun i hi _ => ?_)
  scale_lp [de,hp i hi,h i hi]

end Ultra
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
