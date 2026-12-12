module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.LatticeCounts
public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.KTLevel
import Mathlib.Algebra.Field.ZMod

/-!
# Divisibility cuts

Index, density, mesh, primitivity. Regular inputs, and the Hooley Δ bound
for a lattice sample.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Lat

open Fintype Arith Ultra
open scoped Classical Finset

abbrev Row (ι : Type) := (ι → ℝ) → ℤ

variable {ι : Type} [Fintype ι] {L : Lat ι} {k : Row ι} {n : ℕ} {x : ι → ℝ}

structure Primitive (L : Lat ι) (k : Row ι) : Prop where
  lin : L.Lin k
  one : ∃ x ∈ L.sub, k x = 1

lemma Primitive.onto (h : L.Primitive k) (a : ℤ) : ∃ x ∈ L.sub, k x = a := by
  obtain ⟨x,hx,hx'⟩ := h.one
  exact ⟨_, L.sub.smul_mem a hx, by rw [h.lin.mul a hx, hx', mul_one]⟩

private def cutSub (h : L.Lin k) (n : ℕ) : Submodule ℤ (ι → ℝ) where
  carrier := {x | x ∈ L.sub ∧ (n : ℤ) ∣ k x}
  zero_mem' := ⟨L.sub.zero_mem, h.zero ▸ dvd_zero _⟩
  add_mem' x y := ⟨L.sub.add_mem x.1 y.1, h x.1 y.1 ▸ dvd_add x.2 y.2⟩
  smul_mem' a _ x := ⟨L.sub.smul_mem _ x.1, h.mul a x.1 ▸ dvd_mul_of_dvd_right x.2 _⟩

private lemma cutSub_disc (h : L.Lin k) (n : ℕ) : DiscreteTopology (cutSub h n) := by
  have hd : IsDiscrete (L.sub : Set (ι → ℝ)) := isDiscrete_iff_discreteTopology.mpr L.disc
  exact isDiscrete_iff_discreteTopology.mp (hd.mono fun _ hx => hx.1)

private lemma cutSub_mul (h : L.Lin k) (n : ℕ) (hx : x ∈ L.sub) :
    (n : ℤ) • x ∈ cutSub h n :=
  ⟨L.sub.smul_mem _ hx, h.mul _ hx ▸ dvd_mul_right ..⟩

omit [Fintype ι] in
private lemma unsmul {U : Submodule ℝ (ι → ℝ)} (hn : 0 < n)
    (hx : (n : ℤ) • x ∈ U) : x ∈ U := by
  apply (U.smul_mem_iff (s := (n : ℝ)) (by positivity)).mp
  simpa only [Nat.cast_smul_eq_nsmul] using hx

private def cutLat (h : L.Lin k) (hn : 0 < n) : Lat ι where
  sub := cutSub h n
  disc := cutSub_disc h n
  span := by
    let := cutSub_disc h n
    constructor
    apply top_unique
    rw [← IsZLattice.span_top (K := ℝ) (L := L.sub)]
    exact Submodule.span_le.mpr fun _ hx =>
      unsmul hn (Submodule.subset_span (cutSub_mul h n hx))

/-- Cut by the divisibility n ∣ k, when k is additive and n positive. -/
@[no_expose]
def sieve (L : Lat ι) (k : Row ι) (n : ℕ) : Lat ι :=
  if h : L.Lin k ∧ 0 < n then cutLat h.1 h.2 else L

lemma Lin.mem_sieve (h : L.Lin k) (hn : 0 < n) :
    x ∈ (L.sieve k n).sub ↔ x ∈ L.sub ∧ (n : ℤ) ∣ k x := by
  rw [sieve, dite_eq_left (And.intro h hn)]
  rfl

lemma sieve_le (L : Lat ι) (k : Row ι) (n : ℕ) :
    (L.sieve k n).sub ≤ L.sub := by
  unfold sieve
  split
  · exact fun _ hx => hx.1
  · exact le_rfl

lemma Lin.pts_sieve (h : L.Lin k) (hn : 0 < n) (B : Box ι) :
    (L.sieve k n).pts B = {x ∈ L.pts B | (n : ℤ) ∣ k x} := by
  ext
  simp [h.mem_sieve hn, and_assoc]

lemma Lin.mul_sieve (h : L.Lin k) (hn : 0 < n) (hx : x ∈ L.sub) :
    (n : ℤ) • x ∈ (L.sieve k n).sub := by
  rw [sieve, dite_eq_left (And.intro h hn)]
  exact cutSub_mul h _ hx

lemma Lin.mesh_sieve [Nonempty ι] (h : L.Lin k) (hn : 0 < n) :
    (L.sieve k n).mesh ≤ n * L.mesh := by
  refine (discreteCost_lattice _).minimum_compare (discreteCost_lattice L.sub)
    (by simpa using last_lt ι) (lowSpan_le fun x hx hx' => unsmul hn ?_)
  refine mem_lowSpan (h.mul_sieve hn hx) ?_
  rw [norm_zsmul ℝ]
  simpa using! mul_le_mul_of_nonneg_left hx' (Nat.cast_nonneg (α := ℝ) n)

private lemma dens_of_surj (h : L.Lin k) (hn : 0 < n)
    (hs : ∀ a : ZMod n, ∃ x ∈ L.sub, (k x : ZMod n) = a) :
    (L.sieve k n).dens = L.dens / n := by
  have : NeZero n := ⟨hn.ne'⟩
  let f : L.sub →+ ZMod n := (Int.castAddHom _).comp h.hom
  have ht : f.range = ⊤ := by
    refine AddMonoidHom.range_eq_top.mpr fun a => ?_
    obtain ⟨x,hx,e⟩ := hs a
    exact ⟨⟨x,hx⟩, e⟩
  have hk : (L.sieve k n).sub.toAddSubgroup.addSubgroupOf L.sub.toAddSubgroup = f.ker := by
    ext ⟨x,hx⟩
    change x ∈ (L.sieve k n).sub ↔ (k x : ZMod n) = 0
    simp [h.mem_sieve hn, show x ∈ L.sub from hx, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hidx := ZLattice.covolume_div_covolume_eq_relIndex _ _ (sieve_le L k n)
  rw [AddSubgroup.relIndex, hk, AddSubgroup.index_ker, ht,
    AddSubgroup.card_top, Nat.card_eq_fintype_card, ZMod.card] at hidx
  unfold dens
  rw [← hidx]
  field_simp [ZLattice.covolume_ne_zero]

lemma Primitive.dens (h : L.Primitive k) (hn : 0 < n) :
    (L.sieve k n).dens = L.dens / n := by
  refine dens_of_surj h.lin hn fun a => ?_
  obtain ⟨m,rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨x,hx,rfl⟩ := h.onto m
  exact ⟨x,hx,rfl⟩

lemma Lin.dens_prime (h : L.Lin k) (hn : n.Prime) (hx : x ∈ L.sub)
    (hne : ¬(n : ℤ) ∣ k x) :
    (L.sieve k n).dens = L.dens / n := by
  have : Fact n.Prime := ⟨hn⟩
  refine dens_of_surj h hn.pos fun a => ?_
  have hne' : (k x : ZMod n) ≠ 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).not.mpr hne
  obtain ⟨m,hm⟩ := ZMod.intCast_surjective (a / (k x : ZMod n))
  exact ⟨_, L.sub.smul_mem m hx, by rw [h.mul _ hx, Int.cast_mul, hm, div_mul_cancel₀ _ hne']⟩

lemma Primitive.dens_distinct {k' : Row ι} {m : ℕ} (h : L.Primitive k)
    (h' : L.Lin k') (hn : n.Prime) (hm : m.Prime) (hne : n ≠ m) :
    ((L.sieve k' m).sieve k n).dens = (L.sieve k' m).dens / n := by
  obtain ⟨x,hx,hx'⟩ := h.one
  apply (h.lin.mono (sieve_le ..)).dens_prime hn (h'.mul_sieve hm.pos hx)
  rwa [h.lin.mul _ hx, hx', mul_one, Int.ofNat_dvd, Nat.prime_dvd_prime_iff_eq hn hm]

def divide (k : Row ι) (n : ℤ) : Row ι := fun x => k x / n

lemma primitive_divide (h : L.Lin k) {a : ℤ} (ha : a ≠ 0)
    (hd : ∀ x ∈ L.sub, a ∣ k x)
    (he : ∃ x ∈ L.sub, k x = a) :
    L.Primitive (divide k a) := by
  unfold divide
  constructor
  · intro x y hx hy
    simp only [h hx hy, Int.add_ediv_of_dvd_left (hd _ hx)]
  · obtain ⟨x,hx,rfl⟩ := he
    exact ⟨x,hx,Int.ediv_self ha⟩

lemma Primitive.sieve (h : L.Primitive k) (hn : 0 < n) :
    (L.sieve k n).Primitive (divide k n) := by
  apply primitive_divide (h.lin.mono (sieve_le ..)) (by positivity)
  · exact fun x hx => ((h.lin.mem_sieve hn).mp hx).2
  · obtain ⟨x,hx,e⟩ := h.onto n
    exact ⟨x,(h.lin.mem_sieve hn).mpr ⟨hx, dvd_of_eq e.symm⟩,e⟩

lemma Lin.divide_mul (h : L.Lin k) (hn : 0 < n) (hx : x ∈ (L.sieve k n).sub) :
    (n : ℤ) * divide k n x = k x :=
  Int.mul_ediv_cancel' ((h.mem_sieve hn).mp hx).2

lemma Lin.mem_triple {p q : ℕ} (h : L.Lin k) (hn : 0 < n)
    (hp : 0 < p) (hq : 0 < q) (hc : p.Coprime q) :
    x ∈ (L.sieve k (n * (p*q))).sub ↔
      x ∈ (L.sieve k n).sub ∧ (p : ℤ) ∣ divide k n x ∧ (q : ℤ) ∣ divide k n x := by
  rw [h.mem_sieve (by positivity), Nat.cast_mul, Nat.cast_mul]
  have hd (hx : x ∈ (L.sieve k n).sub) :
      (n : ℤ) * (p*q) ∣ k x ↔ (p : ℤ) * q ∣ divide k n x := by
    rw [← h.divide_mul hn hx, mul_dvd_mul_iff_left (by positivity)]
  constructor
  · rintro ⟨hx,hx'⟩
    have hh := (h.mem_sieve hn).mpr ⟨hx, dvd_of_mul_right_dvd hx'⟩
    have hh' := (hd hh).mp hx'
    exact ⟨hh, dvd_of_mul_right_dvd hh', dvd_of_mul_left_dvd hh'⟩
  · rintro ⟨hx,hp',hq'⟩
    exact ⟨sieve_le _ _ _ hx, (hd hx).mpr (hc.isCoprime.mul_dvd hp' hq')⟩

/-- Can always write the row as an integer multiple of a primitive one.
On an already primitive input the row can stay unchanged. -/
lemma exists_part [GonLaws.{0}] [Nonempty ι] (h : L.Lin k) :
    ∃ k', L.Primitive k' ∧ (∃ a : ℤ, ∀ x ∈ L.sub, k x = a * k' x) ∧
      (L.Primitive k → k' = k) := by
  by_cases hp : L.Primitive k
  · exact ⟨k,hp,⟨1, by simp⟩, fun _ => rfl⟩
  simp only [hp, false_implies, and_true]
  obtain ⟨⟨a,⟨⟨y,hy⟩,he⟩⟩, hg⟩ := IsAddCyclic.exists_generator (α := h.hom.range)
  have hd : ∀ x ∈ L.sub, a ∣ k x := by
    intro x hx
    obtain ⟨n,hn⟩ := hg ⟨k x, ⟨⟨x,hx⟩,rfl⟩⟩
    have e : n * a = k x := congrArg Subtype.val hn
    exact e ▸ dvd_mul_left ..
  by_cases ha : a = 0
  · rw [ha] at hd
    let i : ι := Classical.ofNonempty
    refine ⟨fun x => L.coord x i, ⟨?_, L.col i, col_mem .., ?_⟩, 0, ?_⟩
    · exact fun _ _ hx hy => congrFun (L.lin_coord hx hy) i
    · simp [coord_col]
    · simpa using hd
  · exact ⟨_,primitive_divide h ha hd ⟨y,hy,he⟩, a, fun x hx =>
      (Int.mul_ediv_cancel' (hd x hx)).symm⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Lat

/-! ## Regular samples and cutting along a ray -/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair

open Lat Ultra Arith Real
open scoped Classical Finset

variable {ι : Type} [Fintype ι] {C : Cut}

namespace Lat

def sample (L : Lat ι) (B : Box ι) (k : Row ι) :=
  {x ∈ L.pts B | k x ≠ 0}

section
variable {L : Lat ι} {B : Box ι} {k : Row ι} {n : ℕ}

lemma Lin.sample_sieve (h : L.Lin k) (hn : 0 < n) :
    (L.sieve k n).sample B k = {x ∈ L.sample B k | n ∣ (k x).natAbs} := by
  ext x
  simp only [Finset.mem_filter, ←Int.ofNat_dvd]
  simp [sample, h.mem_sieve hn, and_assoc, and_comm, and_left_comm]

private def zeros (L : Lat ι) (B : Box ι) (k : Row ι) :=
  {x ∈ L.pts B | k x = 0}

private lemma Lin.count_sieve (h : L.Lin k) (hn : 0 < n) :
    (L.sieve k n).count B =
      #(L.zeros B k) + (#((L.sieve k n).sample B k) : ℝ) := by
  have he : L.zeros B k = {x ∈ (L.sieve k n).pts B | k x = 0} := by
    ext x
    by_cases hx : k x = 0 <;> simp [zeros, h.mem_sieve hn, hx]
  rw [he, count, sample]
  exact_mod_cast (Finset.card_filter_add_card_filter_not (p := fun x => k x = 0)).symm

private lemma Lin.interval (h : L.Lin k) {a b : ℝ} {s : Finset ℕ} (ha : 0 < a) (hab : a ≤ b)
    (hs : ∀ n ∈ s, a ≤ n ∧ n ≤ b) :
    ∑ n ∈ s, (#((L.sieve k n).sample B k) : ℝ) ≤
      (1 + log (b/a)) * ∑ x ∈ L.sample B k, KT.delta (k x).natAbs := by
  calc
    _ = ∑ n ∈ s, ∑ x ∈ L.sample B k, if n ∣ (k x).natAbs then (1:ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro n hn
      rw [h.sample_sieve (by exact_mod_cast ha.trans_le (hs n hn).1), Finset.sum_boole]
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro x hx
      have hx' : k x ≠ 0 := (Finset.mem_filter.mp hx).2
      rw [Finset.sum_boole]
      apply KT.delta_interval (by simpa) ha hab
      intro n hn
      obtain ⟨hn₁,hn₂⟩ := Finset.mem_filter.mp hn
      exact ⟨hn₂, hs n hn₁⟩

lemma Lin.sieve_one (h : L.Lin k) : L.sieve k 1 = L := by
  ext
  simp [h.mem_sieve Nat.zero_lt_one]

end

variable {N : Fam ℝ} {L : Fam (Lat ι)} {k : Fam (Row ι)} {n : Fam ℕ}

lemma dens_sieve (h : Ev (L.Primitive k)) (hn : Ev (0 < n)) :
    Ev ((L.sieve k n).dens = L.dens / n) :=
  (h.and hn).mono fun _ hi => hi.1.dens hi.2

lemma mesh_sieve [Nonempty ι] (h : Ev (L.Lin k)) (hn : Ev (0 < n)) :
    (L.sieve k n).mesh ≪[base] ↑n * L.mesh :=
  .of_le (always (mesh_pos _).le) ((h.and hn).mono fun _ hi => hi.1.mesh_sieve hi.2)

/-- A regular lattice with one primitive row. -/
structure Regular (N : Fam ℝ) (L : Fam (Lat ι)) (k : Fam (Row ι)) : Prop where
  large : Large N
  prim : Ev (L.Primitive k)
  mesh : L.mesh ≪≪[subpower N] 1
  height : ∀ x : Fam (ι → ℝ), Ev (x ∈ L.sub) → ‖x‖ ≪[subpower N] 1 →
    ↑(k x) ≪[power N] 1

lemma Regular.lin (h : Regular N L k) : Ev (L.Lin k) := h.prim.mono fun _ => Primitive.lin

variable [Nonempty ι] [gon : GonLaws.{0}] {B : Fam (Box ι)}
include gon

private lemma Regular.zero_count (h : Regular N L k) (hB : Box.Moderate (subpower N) B) :
    ↑(#(L.zeros B k)) ≪≪[subpower N] L.dens := by
  let d : Fam ℕ := ⌈√(L.mesh⁻¹)⌉₊
  have hd : Ev (0 < d) ∧ 1 ≪≪[subpower N] ↑d ∧ ↑d * L.mesh ≪[subpower N] 1 := by
    scale_lp [h.mesh, always L.mesh_pos] unfold [d]
  have hm := (mesh_sieve h.lin hd.1).of_base.trans hd.2.2
  have hp := dense_count_price _ hB hm
  have le : Ev (#(L.zeros B k) ≤ (L.sieve k d).count B) := by
    filter_upwards [h.lin, hd.1] with _ hi hj
    rw [hi.count_sieve hj]
    exact le_add_of_nonneg_right (by positivity)
  price [le, hp, dens_sieve h.prim hd.1, hd.2.1, always L.dens_pos]

private lemma Regular.equi (h : Regular N L k) (hB : Box.Moderate (subpower N) B)
    (hn : Ev (0 < n)) (hn' : ↑n ≪[subpower N] 1) :
    ↑(#((L.sieve k n).sample B k)) - B.vol * L.dens / n ≪≪[subpower N] L.dens := by
  have hm := (mesh_sieve h.lin hn).of_base.trans_saving (hn'.mul_saving_bound h.mesh)
  have hd : (L.sieve k n).dens ≪[subpower N] L.dens := by
    scale_lp [hn, dens_sieve h.prim hn]
  have hp := (dense_count _ hB hm).trans_price hd
  refine (hp.sub (h.zero_count hB)).congr_left ?_
  filter_upwards [h.lin, dens_sieve h.prim hn, hn] with _ hi he hj
  rw [hi.count_sieve hj, he]
  ring

lemma Regular.equi_one (h : Regular N L k) (hB : Box.Moderate (subpower N) B) :
    ↑(#(L.sample B k)) - B.vol * L.dens ≪≪[subpower N] L.dens :=
  (h.equi hB (always Nat.zero_lt_one) (.const _)).congr_left <|
    h.lin.mono fun _ hi => by simp [hi.sieve_one]

lemma Regular.card_sample (h : Regular N L k) (hB : Box.Moderate (subpower N) B)
    (hv : 1 ≪[subpower N] B.vol) :
    ↑(#(L.sample B k)) ≍[base] B.vol * L.dens :=
  small_sub (by price [hv, h.equi_one hB])

lemma Regular.level (h : Regular N L k) (hB : Box.Moderate (subpower N) B)
    (hv : 1 ≪[subpower N] B.vol) :
    KT.Level N (L.sample B k) (fun x => (k x).natAbs) where
  large := h.large
  ne := always fun _ hx => Int.natAbs_ne_zero.mpr (Finset.mem_filter.mp hx).2
  poly x hx := by
    simp only [sample, Finset.mem_filter, mem_pts, ev_and] at hx
    scale_lp [h.height x hx.1.2.2 (hB.norm hx.1.2.1)]
  equi d hd hd' := by
    have hn : Ev (0 < d) := hd.mono fun _ => Nat.pos_of_ne_zero
    let c : Fam ℝ := #(L.sample B k)
    let M : Fam ℝ := B.vol * L.dens
    have hc : L.dens ≪[subpower N] c := by
      price [h.card_sample hB hv, hv] unfold [c]
    have nz : Ev (c ≠ 0) := by price [hc, always L.dens_pos]
    have e :
        ((#((L.sieve k d).sample B k) - M/d) - (c - M)/d)/c ≪≪[subpower N] 1 := by
      scale_lp [h.equi hB hn hd', h.equi_one hB, hc, hn] unfold [M, c]
    refine e.congr_left ?_
    filter_upwards [h.lin, hn, nz] with _ hi hj he
    rw [KT.freq_eq, hi.sample_sieve hj]
    dsimp only [c] at *
    field_simp
    ring

lemma Regular.interval (h : Regular N L k) (hB : Box.Moderate (subpower N) B)
    (hv : 1 ≪[subpower N] B.vol) {a b : Fam ℝ} {s : Fam (Finset ℕ)}
    (hs : Ev (0 < a ∧ a ≤ b ∧ ∀ n ∈ s, a ≤ n ∧ n ≤ b)) :
    ∑ n ∈ s, (#((L.sieve k n).sample B k) : ℝ) ≪[subpower (log N)]
      (1 + log (b/a)) * (B.vol * L.dens) :=
  Price.trans (.of_le (always (Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _))) ((h.lin.and hs).mono fun _ hi =>
    hi.1.interval hi.2.1 hi.2.2.1 hi.2.2.2)) <|
  Price.mul (.refl _) <|
    (h.level hB hv).sum_delta.trans (h.card_sample hB hv).1.of_base

end Lat

/-! ## Rays -/

namespace Ray

variable {N : Fam ℝ} {L : Fam (Lat ι)} {k : Fam (Row ι)} {s : Fam (Finset ℕ)}

/-- Inputs to the single-modulus averaging argument (the ray). -/
structure Law (N : Fam ℝ) (L : Fam (Lat ι)) (k : Fam (Row ι)) : Prop extends Regular N L k where
  density : L.dens ≍[subpower (log N)] N
  gap : ∀ x : Fam (ι → ℝ), Ev (x ∈ L.sub) → Ev (x ≠ 0) →
    ‖x‖ ≪[subpower N] 1 → Ev (k x ≠ 0)

/-- A finite set of integers of similar magnitude. -/
structure Sized (C : Cut) (s : Fam (Finset ℕ)) (M : Fam ℝ) : Prop where
  pos : Ev (0 < M)
  size : ∀ n : Fam ℕ, Ev (n ∈ s) → ↑n ≍[C] M

variable {M : Fam ℝ} {n : Fam ℕ}

lemma Sized.positive (h : Sized C s M) (hn : Ev (n ∈ s)) : Ev (0 < n) := by
  scale_lp [h.pos, h.size n hn]

lemma Sized.all_pos (h : Sized C s M) : Ev (∀ n ∈ s, 0 < n) :=
  ev_forall.mpr fun _ => ev_imp.mpr h.positive

lemma Sized.mono {D : Cut} (h : Sized C s M) (h' : C ≤ D) : Sized D s M :=
  ⟨h.pos, fun _ hn => (h.size _ hn).mono h'⟩

lemma Sized.subset {s' : Fam (Finset ℕ)} (h : Sized C s M) (h' : Ev (s' ⊆ s)) :
    Sized C s' M :=
  ⟨h.pos, fun _ hn => h.size _ ((h'.and hn).mono fun _ hi => hi.1 hi.2)⟩

lemma Sized.card (h : Sized C s M) : ↑(#s) ≪[C] M := by
  by_cases he : Ev (s = ∅)
  · exact price_zero (he.mono fun _ hi => by simp [hi])
  have hs : Ev (∃ n ∈ s, #s ≤ n) := by
    filter_upwards [ev_not.mpr he, h.all_pos] with _ hi hp
    have hs := Finset.nonempty_iff_ne_empty.mpr hi
    refine ⟨_, s.max'_mem hs, ?_⟩
    have sub : s ⊆ Finset.Ioc 0 (s.max' hs) :=
      fun _ hn => Finset.mem_Ioc.mpr ⟨hp _ hn, s.le_max' _ hn⟩
    simpa using Finset.card_le_card sub
  obtain ⟨n, hn⟩ := ev_exists.mp hs
  scale_lp [h.size n (ev_and.mp hn).1, (ev_and.mp hn).2]

lemma Law.dens (h : Law N L k) (hn : Ev (0 < n)) :
    (L.sieve k n).dens ≍[subpower (log N)] N / n := by
  price [dens_sieve h.prim hn, h.density]

lemma Law.sample (h : Law N L k) {B : Fam (Box ι)} (hB : Box.Moderate (subpower N) B) :
    Ev (∀ n : ℕ, (L.sieve k n).count B = (#((L.sieve k n).sample B k) : ℝ)) := by
  have hne : Ev (∀ x ∈ L.pts B, k x ≠ 0) := by
    apply ev_forall.mpr
    intro x
    apply ev_imp.mpr
    simp only [mem_pts, ev_and]
    rintro ⟨hx,hx',hx''⟩
    exact h.gap x hx'' hx (hB.norm hx')
  filter_upwards [hne] with _ hi n
  unfold count Lat.sample
  rw [Finset.filter_true_of_mem]
  intro x hx
  rw [mem_pts] at hx
  exact hi x ((mem_pts ..).mpr ⟨hx.1, hx.2.1, sieve_le _ _ _ hx.2.2⟩)

variable [Nonempty ι] [gon : GonLaws.{0}]
include gon

lemma Law.sum (h : Law N L k) {B : Fam (Box ι)} (hB : Box.Moderate (subpower N) B)
    (hv : 1 ≪[subpower N] B.vol) (hs : Sized (subpower (log N)) s M) :
    ∑ n ∈ s, (L.sieve k n).count B ≪[subpower (log N)] N * B.vol := by
  let a : Fam ℝ := M / log N
  let b : Fam ℝ := M * log N
  have hint : Ev (0 < a ∧ a ≤ b ∧ ∀ n ∈ s, a ≤ n ∧ n ≤ b) := by
    rw [ev_and, ev_and]
    refine ⟨?_, ?_, ev_forall.mpr fun n => ev_imp.mpr fun hn => ?_⟩
    · price [hs.pos, h.large.log] unfold [a]
    · price [hs.pos, h.large.log] unfold [a,b]
    · scale_lp [hs.pos, hs.size n hn, h.large.log] unfold [a,b]
  refine Price.trans (.of_eq ((h.sample hB).mono fun _ hi => Finset.sum_congr rfl
    fun n _ => hi n)) <| (h.toRegular.interval hB hv hint).trans ?_
  have hc : b/a ≍[power (log N)] 1 := by price [hs.pos, h.large.log] unfold [a,b]
  price [h.density, log_price h.large.log hc, h.large.log.gap_log]

omit gon

/-! ## Short-vector costs and trimming -/

/-- Side scale for a cube of volume comparable to 1/T. -/
def radius (ι : Type) [Fintype ι] (T : ℝ) := T ^ (-1 / (Fintype.card ι : ℝ))

variable (ι) {T : Fam ℝ}

omit [Nonempty ι] in
lemma radius_pos (hp : Ev (0 < T)) : Ev (0 < radius ι T) := by
  filter_upwards [hp] with _ hi; unfold radius; positivity

lemma radius_pow (hp : Ev (0 < T)) :
    Ev (radius ι T ^ Fintype.card ι = T⁻¹) := by
  filter_upwards [hp] with _ hi
  have h : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := ι)).ne'
  rw [radius, ← rpow_mul_natCast hi.le, div_mul_cancel₀ _ h, rpow_neg_one]

lemma radius_small (hp : Ev (0 < T)) (h : 1 ≪≪[C] T) : radius ι T ≪≪[C] 1 := by
  apply (saving_pow_iff (n := Fintype.card ι) Fintype.card_pos).mp
  price [radius_pow ι hp, h, always (one_pow (Fintype.card ι) (M := ℝ))]

lemma radius_vol (hp : Ev (0 < T)) :
    (Box.cube (ι := ι) (radius ι T)).vol ≍[base] T⁻¹ :=
  (Box.cube_vol ((radius_pos ι hp).mono fun _ => le_of_lt)).trans
    (.of_eq (radius_pow ι hp))

variable {ι}

def short (L : Lat ι) (T : ℝ) := L.count (Box.cube (radius ι T)) * T

omit [Nonempty ι] in
lemma short_nn (L : Lat ι) {T : ℝ} (h : 0 ≤ T) : 0 ≤ short L T :=
  mul_nonneg (count_nn ..) h

lemma pressure_short (L : Fam (Lat ι)) (hp : Ev (0 < T)) :
    Ev (L.pressure (radius ι T) = short L T + T) := by
  filter_upwards [radius_pow ι hp, radius_pos ι hp] with _ he hi
  rw [pressure_eq _ hi.le, he, short]
  simp

include gon

lemma trim_short (L : Fam (Lat ι)) (hd : L.dens ≪[C] 1)
    {B : Fam (Box ι)} (hB : Box.Moderate C B)
    (hp : Ev (0 < T)) (h : 1 ≪≪[C] T) :
    L.count B - min (L.count B) T ≪≪[C] 1 + short L T := by
  refine (trim L hB hd (radius_pos ι hp) (radius_small ι hp h) hp
    (by price [radius_pow ι hp])).congr_right ?_
  filter_upwards [radius_pow ι hp] with _ he
  simp [he, short]


lemma Law.sum_short (h : Law N L k) (hp : Large T) (ht : T ≪[subpower N] 1)
    (hs : Sized (subpower (log N)) s M) :
    ∑ n ∈ s, short (L.sieve k n) T ≪[subpower (log N)] N := by
  simp only [short, ← Finset.sum_mul]
  have hv := radius_vol ι (hp.gt 0)
  have ha := h.sum
    (Box.moderate_cube (radius_small ι (hp.gt 0)
      (show 1 ≪≪[base] T by price [hp])).price.of_base)
    (by price [hv, ht, hp]) hs
  price [ha, hv]

lemma Law.trim (h : Law N L k) {B : Fam (Box ι)} (hB : Box.Moderate (subpower (log N)) B)
    (hp : Large T) (hT : 1 ≪≪[subpower (log N)] T) (ht : T ≪[subpower N] 1)
    (hs : Sized (subpower (log N)) s N) :
    ∑ n ∈ s, ((L.sieve k n).count B - min ((L.sieve k n).count B) T)
      ≪≪[subpower (log N)] N := by
  apply saving_sum (fun n => 1 + short (L.sieve k n) T) _ (by price [h.large])
  · simpa [Finset.sum_add_distrib] using hs.card.add (h.sum_short hp ht hs)
  · intro n hn _
    exact trim_short _ (by price [h.dens (hs.positive hn), hs.size n hn]) hB (hp.gt 0) hT
  · exact (hp.ge 0).mono fun _ hi _ _ => add_nonneg zero_le_one (short_nn _ hi)

end Ray
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair
