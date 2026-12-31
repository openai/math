module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon.Lineup
public import OAI.NumberTheory.Langlands.BlochKato.Phi.Trays
import OAI.NumberTheory.Langlands.StepRegular
import OAI.NumberTheory.Langlands.BlochKato.Phi.AirBridge
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Pulse

/-!
# Finite seating by pitch
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price BlochKato.Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}

/-- The Hall seats are pitched translations of cells. -/
structure Hall where
  Cell : Type
  [finiteCell : Fintype Cell]
  Seat : Type
  [finiteSeat : Fintype Seat]
  cell : Seat → Cell
  h : Cell → ℝ
  x : Seat → ℝ

attribute [instance] Hall.finiteCell Hall.finiteSeat

namespace Hall

open Set

variable (H : Hall)

def band (s : H.Seat) := Ioc (H.x s - H.h (H.cell s)) (H.x s)

structure Good (P : Pulse) (T δ : ℝ) : Prop where
  pos (c) : 0 < H.h c
  small (c) : H.h c ≤ δ
  narrow (c) : H.h c ≤ T
  align {s s'} : H.cell s = H.cell s' → ∃ n : ℤ, H.x s' = H.x s + n * T
  cover {t} : P.a t ≠ 0 → ∃ s, t ∈ H.band s
  steady {t s} : t ∈ H.band s → P.a t = P.a (H.x s)
  unique {t s s'} : t ∈ H.band s → t ∈ H.band s' → s = s'
  separates {t s s'} {n : ℤ} :
    t ∈ H.band s → t + n * T ∈ H.band s' → H.cell s = H.cell s'

variable {H} {P : Pulse} {T δ : ℝ}

lemma Good.endpoint (G : H.Good P T δ) (s : H.Seat) : H.x s ∈ H.band s :=
  ⟨sub_lt_self _ (G.pos _), le_rfl⟩

lemma Good.injective (G : H.Good P T δ) : Function.Injective H.x :=
  fun s s' h => G.unique (G.endpoint s) (h.symm ▸ G.endpoint s')

private structure Tiling {α : Type} (f : ℝ → α) (d a b : ℝ)
    (C : Finset (ℝ × ℝ)) : Prop where
  ok (c) : c ∈ C → a ≤ c.1 ∧ c.1 < c.2 ∧ c.2 ≤ b ∧ c.2 - c.1 ≤ d ∧
    ∀ t ∈ Ioc c.1 c.2, f t = f c.2
  cover {t} : t ∈ Ioc a b → ∃ c ∈ C, t ∈ Ioc c.1 c.2
  uniq {t c c'} : c ∈ C → t ∈ Ioc c.1 c.2 → c' ∈ C → t ∈ Ioc c'.1 c'.2 → c = c'

private lemma tiles {α : Type} {f : ℝ → α} (hf : StepOn f (Ioc 0 T)) (ht : 0 < T)
    (hd : 0 < δ) : ∃ C, Tiling f δ 0 T C := by
  apply hf.chain_small ht hd (P := fun a b => ∃ C, Tiling f δ a b C)
  · intro l r _ h _ hr hf
    refine ⟨{(l, r)}, ⟨?_, ?_, ?_⟩⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc]
      exact ⟨le_rfl, h, le_rfl, hr, hf⟩
    · simp
    · exact fun hc _ hd _ => (Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm
  rintro l m r _ hl hr _ ⟨C, u⟩ ⟨D, v⟩
  refine ⟨C ∪ D, ⟨?_, ?_, ?_⟩⟩

  · intro c hc
    rcases Finset.mem_union.mp hc with h|h
    · obtain ⟨h1, h2, h3, h4⟩ := u.ok c h
      exact ⟨h1, h2, h3.trans hr.le, h4⟩
    · exact ⟨hl.le.trans (v.ok c h).1, (v.ok c h).2⟩
  · intro t ht
    rcases le_or_gt t m with h|h
    · obtain ⟨c, hc, e⟩ := u.cover ⟨ht.1, h⟩
      exact ⟨c, Finset.mem_union_left _ hc, e⟩
    · obtain ⟨c, hc, e⟩ := v.cover ⟨h, ht.2⟩
      exact ⟨c, Finset.mem_union_right _ hc, e⟩
  · intro t c d hc e hd e'
    rcases Finset.mem_union.mp hc with hc|hc <;>
      rcases Finset.mem_union.mp hd with hd|hd
    · exact u.uniq hc e hd e'
    · exact ((e.2.trans (u.ok c hc).2.2.1).not_gt
        ((v.ok d hd).1.trans_lt e'.1)).elim
    · exact ((e'.2.trans (u.ok d hd).2.2.1).not_gt
        ((v.ok c hc).1.trans_lt e.1)).elim
    · exact v.uniq hc e hd e'

lemma exists_hall (hP : P.Basic) (ht : 0 < T) (hd : 0 < δ) :
    ∃ H : Hall, H.Good P T δ := by
  let K := Finset.Icc (-1 : ℤ) ⌈P.D / T⌉
  have range t (h : P.a t ≠ 0) : toIocDiv ht 0 t ∈ K := by
    simp only [K, Finset.mem_Icc]
    obtain ⟨ht0, hD⟩ := hP.support h
    obtain ⟨h1, h2⟩ := sub_toIocDiv_zsmul_mem_Ioc ht 0 t
    rw [zsmul_eq_mul] at h1 h2
    constructor
    · have : (-1 : ℝ) ≤ toIocDiv ht 0 t := (le_of_mul_le_mul_right (by linarith) ht)
      exact_mod_cast this
    · have : (toIocDiv ht 0 t : ℝ) ≤ ⌈P.D / T⌉ :=
        le_trans ((le_div_iff₀ ht).mpr (by linarith)) (Int.le_ceil _)
      exact_mod_cast this
  let f (x : ℝ) (k : K) := P.a (x + k.val • T)
  obtain ⟨C, hC⟩ := tiles (f := f)
    (StepOn.pi (fun _ => hP.step.comp_add_const _ (mapsTo_univ ..))) ht hd
  let H : Hall :=
    ⟨C, C × K, Prod.fst, fun c => c.val.2 - c.val.1, fun s => s.1.val.2 + s.2.val • T⟩

  have ok (c : C) := hC.ok c.val c.property
  have mem {t} (s : C × K) : t ∈ H.band s ↔
      t - s.2.val • T ∈ Ioc s.1.val.1 s.1.val.2 := by
    simp only [band, H]
    rw [mem_Ioc, mem_Ioc, sub_le_iff_le_add, lt_sub_iff_add_lt]
    ring_nf
  have div {t} {s : C × K} (h : t ∈ H.band s) : toIocDiv ht 0 t = s.2.val := by
    obtain ⟨e, e'⟩ := (mem s).mp h
    rw [toIocDiv_eq_iff, zero_add]
    exact ⟨(ok s.1).1.trans_lt e, e'.trans (ok s.1).2.2.1⟩
  have mod {t} {s : C × K} (h : t ∈ H.band s) :
      toIocMod ht 0 t ∈ Ioc s.1.val.1 s.1.val.2 := by
    rw [← self_sub_toIocDiv_zsmul, div h]
    exact (mem s).mp h
  refine ⟨H, ⟨fun c => sub_pos.mpr (ok c).2.1, fun c => (ok c).2.2.2.1,
    fun c => (sub_le_self _ (ok c).1).trans (ok c).2.2.1, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rintro ⟨c, k⟩ ⟨d, j⟩ (e : c = d)
    subst d
    refine ⟨j.val - k.val, ?_⟩
    simp [H, zsmul_eq_mul]
    ring

  · intro t h
    have q := sub_toIocDiv_zsmul_mem_Ioc ht 0 t
    rw [zero_add] at q
    obtain ⟨c, hc, e⟩ := hC.cover q
    exact ⟨(⟨c, hc⟩, ⟨_, range t h⟩), (mem _).mpr e⟩
  · intro t (s : C × K) h
    have e := congrFun ((ok s.1).2.2.2.2 _ ((mem s).mp h)) s.2
    simpa only [f, sub_add_cancel] using e
  · intro t (s : C × K) (s' : C × K) h h'
    exact Prod.ext
      (Subtype.ext (hC.uniq s.1.property (mod h) s'.1.property (mod h')))
      (Subtype.ext ((div h).symm.trans (div h')))
  · intro t (s : C × K) (s' : C × K) n h h'
    have e := mod h'
    rw [← zsmul_eq_mul, toIocMod_add_zsmul] at e
    exact Subtype.ext (hC.uniq s.1.property (mod h) s'.1.property e)

end Hall
end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

/-!
# Folds as a pitch split
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon

open _root_.MeasureTheory ArithmeticIntersections Price BlochKato.Phi Probe Pressure
open scoped BigOperators NNReal

set_option autoImplicit false

variable {F : GField}
variable {K : GField} {D : Hub} {b : Glimmer D}

structure Audience (b : Glimmer D) (K : GField) where
  L : Lineup b K
  H : Hall

namespace Audience

open BlochKato

open scoped Classical
variable (W : Audience b K)

def volume (g : K.G) (s : W.H.Seat) : ℝ := b.m.a (W.H.x s) * W.L.u g

abbrev Ix := {i : K.G × W.H.Seat // 0 < W.volume i.1 i.2}

def g (i : W.Ix) := i.val.1
def seat (i : W.Ix) := i.val.2
def cell (i : W.Ix) := W.H.cell (W.seat i)
def A (i : W.Ix) := W.volume (W.g i) (W.seat i)

lemma pos (i : W.Ix) : 0 < W.A i := i.property

lemma occupied (i : W.Ix) : W.L.u (W.g i) ≠ 0 :=
  right_ne_zero_of_mul (W.pos i).ne'

abbrev Row (c) := {i : W.Ix // W.cell i = c}

def fold (c) : Fold b.J (W.Row c) :=
  ⟨W.H.h c, fun i => W.H.x (W.seat i), fun i => W.L.j (W.g i)⟩

def leg (i : W.Ix) (a : ℝ) : Profile K.G :=
  .colored (W.H.x (W.seat i) - W.H.h (W.cell i))
    (W.H.x (W.seat i)) {W.g i} a

def split : Phi.Split K :=
  ⟨W.Ix, W.g, fun i => W.leg i (W.A i)⟩

def On (i : W.Ix) (z : TimeGroup K.G) : Prop :=
  z.1.toAdd ∈ W.H.band (W.seat i) ∧ z.2 = W.g i

lemma leg_apply (i a z) : W.leg i a z = if W.On i z then max a 0 else 0 := by
  simp [leg, Profile.colored, Profile.coe_bar, Set.indicator, On, Hall.band, cell]

lemma leg_scale (i) (a : ℝ) : a.toNNReal • W.leg i (W.A i) = W.leg i (a * W.A i) := by
  ext z
  rw [Profile.smul_apply, leg_apply, leg_apply, Real.coe_toNNReal']
  split
  · rw [max_eq_left (W.pos i).le, max_mul_of_nonneg _ _ (W.pos i).le, zero_mul]
  · simp

lemma on_of_ne {i : W.Ix} {z} (hz : W.split.a i z ≠ 0) : W.On i z :=
  by_contra fun h => hz ((W.leg_apply ..).trans (ite_eq_right h))

structure Good (p : Nat.Primes) (δ : ℝ) : Prop where
  lineup : W.L.Good
  hall : W.H.Good b.m.toPulse (logPrime p) δ

namespace Good
variable {W} {p : Nat.Primes} {δ : ℝ} (G : W.Good p δ)
include G

lemma unique {i j z} (hi : W.On i z) (hj : W.On j z) : i = j :=
  Subtype.ext (Prod.ext (hi.2.symm.trans hj.2) (G.hall.unique hi.1 hj.1))

lemma point_sum (f : K.G → ℝ → ℝ) (hf : ∀ g, f g 0 = 0) (z : TimeGroup K.G) :
    (∑ i : W.Ix, if W.On i z then f (W.g i) (W.A i) else 0) =
      f z.2 (W.L.lane z.2 z) := by
  by_cases h : ∃ i, W.On i z
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), ite_eq_left hi,
      G.lineup.lane, ite_eq_left rfl, hi.2, G.hall.steady hi.1]
    · rfl
    · exact fun j _ ne => ite_eq_right (fun hj => ne (G.unique hj hi))
  push Not at h
  simp_rw [ite_eq_right (h _), Finset.sum_const_zero]
  have hz : W.L.lane z.2 z = 0 := by
    by_contra ne
    obtain ⟨s, hs⟩ := G.hall.cover (G.lineup.occupied ne).2.1
    have pos := lt_of_le_of_ne (Profile.nonneg_apply _ _) (Ne.symm ne)
    rw [G.lineup.lane, ite_eq_left rfl, G.hall.steady hs] at pos
    exact h ⟨(z.2, s), pos⟩ ⟨hs, rfl⟩
  rw [hz, hf]

lemma fold_label {c} (i : W.Row c) : (W.fold c).label K i = W.g i :=
  G.lineup.name (W.occupied i)

lemma fold_A {c} (i : W.Row c) : (W.fold c).A b.m i = W.A i :=
  congrArg _ (G.lineup.amp (W.occupied i))

lemma fold_leg {c} (i : W.Row c) (a) : (W.fold c).leg K i a = W.leg i a := by
  rw [Fold.leg, G.fold_label, leg, i.property]
  rfl

lemma fold_valid (c) : (W.fold c).Valid b.m K p where
  pos := G.hall.pos c
  amp i := (G.fold_A i).symm ▸ W.pos _
  align i j := G.hall.align (i.property.trans j.property.symm)
  inj i j hx hp := by
    refine Subtype.ext (Subtype.ext (Prod.ext ?_ (G.hall.injective hx)))
    change W.g _ = W.g _
    rw [← G.fold_label, ← G.fold_label]
    exact inv_inj.mpr hp
  cover i k hk := by
    have pos : 0 < W.volume (label K k) (W.seat i) := by
      rw [volume, G.lineup.read]
      exact mul_pos (lt_of_le_of_ne' (G.lineup.pulse.nonneg _)
        (left_ne_zero_of_mul (W.pos i).ne')) (abs_pos.mpr hk)
    let j : W.Row c := ⟨⟨⟨_, _⟩, pos⟩, i.property⟩
    exact ⟨j, rfl, inv_inj.mp (G.fold_label j).symm⟩

lemma split_good : W.split.Good W.L.lane where
  split u := by
    change ∑ i : W.Ix, u (W.g i) • W.leg i (W.A i) = _
    ext z
    simp_rw [Profile.sum_apply, Profile.smul_apply, leg_apply, max_eq_left (W.pos _).le,
      mul_ite, mul_zero]
    refine (G.point_sum (fun g a => u g * a) (fun _ => mul_zero _) z).trans ?_
    rw [Finset.sum_eq_single_of_mem z.2 (Finset.mem_univ _)]
    exact fun h _ ne => by rw [G.lineup.lane, ite_eq_right (Ne.symm ne), mul_zero]
  trackGood _ := Profile.Step.trackGood (Profile.step_bar _ _ .of_discrete _)
  label hz := (W.on_of_ne hz).2
  unique hz hz' := G.unique (W.on_of_ne hz) (W.on_of_ne hz')

lemma split_narrow : W.split.Narrow p := by
  intro i z z' hz hz'
  obtain ⟨_, hi⟩ := (W.on_of_ne hz).1
  obtain ⟨lo, _⟩ := (W.on_of_ne hz').1
  linarith [G.hall.narrow (W.H.cell (W.seat i))]

lemma separates : W.split.Separates p W.cell := by
  intro i j z z' hz hz' n hn
  exact G.hall.separates (W.on_of_ne hz).1 (n := n) (hn ▸ (W.on_of_ne hz').1)

open TimeGroup Multiplicative

lemma energy (q : K.G → ℝ) :
    ∑ i : W.Ix, W.A i ^ 2 * (W.leg i 1).moment * q (W.g i) =
      b.m.energy * 𝔼 g, W.L.u g ^ 2 * q g := by
  let f i z := W.A i ^ 2 *
    (Real.exp z.1.toAdd * W.leg i 1 z) * q (W.g i)
  have hi i : Integrable (f i) (kappa K.G) := by
    refine (Integrable.const_mul ?_ _).mul_const _
    have e := ((W.leg i 1).weight 1).integrable
    simpa [Profile.weight] using e
  have total (g : K.G) (x : ℝ) :
      (∑ i, f i (ofAdd x, g)) =
      (Real.exp x * b.m.a x ^ 2) * (W.L.u g ^ 2 * q g) := by
    simp only [f, leg_apply, max_eq_left zero_le_one, mul_ite, mul_one, mul_zero,
      ite_mul, zero_mul]
    refine (G.point_sum (fun g a => a ^ 2 * Real.exp x * q g)
      (fun _ => by ring) (ofAdd x, g)).trans ?_
    rw [G.lineup.lane, ite_eq_left rfl]
    simp
    ring
  simp_rw [Profile.moment, ← integral_const_mul, ← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ => hi i),
    integral_tracks (integrable_finsetSum _ (fun i _ => hi i))]
  simp_rw [total, integral_mul_const, ← b.m.energy_eq_a, ← Finset.mul_sum]
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ]
  ring

end Good
end Audience
end OAI.NumberTheory.Langlands.GaloisReciprocity.Ribbon
