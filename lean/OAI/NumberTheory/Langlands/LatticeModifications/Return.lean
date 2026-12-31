module

public import OAI.NumberTheory.Langlands.LatticeModifications.HarnessStandard
public import OAI.NumberTheory.Langlands.AG.SpaceBase
public import Mathlib.Order.Filter.AtTopBot.Finite

/-!
# Return after sufficiently divisible periods

At a marked point over the ground field, every desk returns to
integral relative position after sufficiently divisible periods.

-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter AG _root_.OAI.NumberTheory.Langlands.Witt

/-- Eventually on positive multiples of some positive natural number. -/
def atMultiple : Filter ℕ where
  sets := {s | ∃ d : ℕ, 0 < d ∧ ∀ n : ℕ, 0 < n → d ∣ n → n ∈ s}
  univ_sets := ⟨1, by decide, by simp⟩
  sets_of_superset := by
    rintro _ _ ⟨d, hd, h⟩ l
    exact ⟨d, hd, fun n hn e => l (h n hn e)⟩
  inter_sets := by
    rintro _ _ ⟨d, hd, h⟩ ⟨e, he, k⟩
    exact ⟨d*e, mul_pos hd he, fun n hn l =>
      ⟨h n hn (dvd_of_mul_right_dvd l), k n hn (dvd_of_mul_left_dvd l)⟩⟩

lemma eventually_atMultiple {P : ℕ → Prop} :
    (∀ᶠ n in atMultiple, P n) ↔ ∃ d : ℕ, 0 < d ∧ ∀ n, 0 < n → d ∣ n → P n := .rfl

instance : atMultiple.NeBot := by
  rw [neBot_iff, Ne, ← empty_mem_iff_bot]
  rintro ⟨d, hd, h⟩
  exact h d hd dvd_rfl

lemma eventually_multiple {d : ℕ} (hd : 0 < d) : ∀ᶠ n in atMultiple, d ∣ n :=
  ⟨d, hd, fun _ _ h => h⟩

lemma eventually_perm_one {E : Type} [Finite E] (σ : Equiv.Perm E) :
    ∀ᶠ n in atMultiple, σ ^ n = 1 :=
  (eventually_multiple (orderOf_pos σ)).mono fun _ h => orderOf_dvd_iff_pow_eq_one.mp h

lemma atMultiple_le : atMultiple ≤ atTop :=
  le_iInf fun n => le_principal_iff.mpr ⟨n+1, n.succ_pos, fun _ hn h =>
    Nat.le_of_lt (Nat.le_of_dvd hn h)⟩

namespace Gauge

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [ZeroCast A p] [PerfectRing A p]
  {n : ℕ} {E : Type} {σ : Equiv.Perm E}

def Coboundary (σ : Equiv.Perm E) (x : Gauge n E (Laurent p A)) : Prop :=
  ∃ y, x = y⁻¹ * back σ 1 y

lemma coboundary_one : Coboundary σ (1 : Gauge n E (Laurent p A)) :=
  ⟨1, by simp⟩

lemma Coboundary.contra {x : Gauge n E (Laurent p A)} (h : Coboundary σ x) :
    Coboundary σ (contra x) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨_, by rw [map_mul, map_inv]; rfl⟩

lemma coboundary_place (x z : Gauge n E (Laurent p A)) :
    Coboundary σ (z⁻¹ * x * back σ 1 z) ↔ Coboundary σ x := by
  constructor
  · rintro ⟨y, h⟩
    rw [← eq_mul_inv_iff_mul_eq, inv_mul_eq_iff_eq_mul] at h
    exact ⟨y*z⁻¹, by simp [h, mul_assoc]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y*z, by simp [mul_assoc]⟩

variable (per : ∀ x : A, ∃ i : ℕ, 0 < i ∧ x ^ (p ^ i) = x)
include per

private lemma eventually_pfrob (x : A) :
    ∀ᶠ (D : ℕ) in atMultiple, pfrobPow A p (-(D : ℤ)) x = x := by
  have pow (n : ℕ) : pfrobPow A p n x = x ^ (p ^ n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, pfrobPow_succ, ih, pow_succ, pow_mul]
      rfl
  obtain ⟨i, hi, h⟩ := per x
  filter_upwards [eventually_multiple hi] with D hD
  have h' : pfrobPow A p D x = x := by
    obtain ⟨d, rfl⟩ := hD
    induction d with
    | zero => simp
    | succ d ih => rw [mul_add, mul_one, Nat.cast_add, pfrobPow_add, RingHom.comp_apply, pow i, h, ih]
  calc
    _ = pfrobPow A p (-(D : ℤ)) (pfrobPow A p D x) := by rw [h']
    _ = x := by rw [← RingHom.comp_apply, ← pfrobPow_add]; simp

variable [Finite E]

lemma eventually_fil (x : Gauge n E (Laurent p A)) (a : ℤ) :
    ∀ᶠ (D : ℕ) in atMultiple, (matrix (back (σ^D) D x) - matrix x).Fil a := by
  refine eventually_all.mpr fun e => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  let u := matrix x e i j
  obtain ⟨b, hb⟩ := u.exists_fil
  have h : ∀ᶠ (D : ℕ) in atMultiple, ∀ k : Set.Ico b a,
      pfrobPow A p (-(D : ℤ)) (u.digit k) = u.digit k :=
    eventually_all.mpr fun _ => eventually_pfrob per _
  filter_upwards [eventually_perm_one σ, h] with D hD hd
  rw [hD]
  apply Laurent.fil_sub_iff.mpr
  intro k hk
  change (Laurent.map (pfrobPow A p _) u).digit k = _
  rw [Laurent.digit_map]
  by_cases h : b ≤ k
  · exact hd ⟨k, h, hk⟩
  · rw [hb _ (lt_of_not_ge h), map_zero]

lemma eventually_rel (x : Gauge n E (Laurent p A)) :
    ∀ᶠ (D : ℕ) in atMultiple, (x⁻¹ * back (σ^D) D x).Bounded 0 := by
  obtain ⟨a, ha⟩ := x.exists_bounded
  filter_upwards [eventually_fil (σ := σ) per x a] with D h
  generalize hy : back (σ^D) D x = y at *
  have hb : y.Bounded a := hy ▸ ha.back _ _
  constructor
  · have h := ha.2.mul h
    rw [neg_add_cancel, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at h
    simpa using h.add MatFamily.one_fil
  · have h := hb.2.mul h.symm
    rw [neg_add_cancel, mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at h
    simpa using h.add MatFamily.one_fil

end Gauge

lemma Cable.eventually_roll {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    {X : Space k} {G : GD X} {A : CommAlgCat.{0} k} [PerfectRing A p]
    {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E}
    {c : Cable p G n E σ 1} {x : X A}
    (per : ∀ t : A, ∃ i : ℕ, 0 < i ∧ t ^ (p ^ i) = t)
    (h : Gauge.Coboundary σ (c.T x)) :
    ∀ᶠ D in atMultiple, ((c.roll D).T x).Bounded 0 := by
  obtain ⟨y, hy⟩ := h
  have t (D) : (c.roll D).T x = y⁻¹ * Gauge.back (σ^D) D y := by
    induction D with
    | zero => rw [T_roll_zero, pow_zero, Gauge.back_zero, inv_mul_cancel]
    | succ D ih =>
      rw [T_roll_succ, hy, ih, map_mul, map_inv, mul_assoc, mul_inv_cancel_left,
        Gauge.back_back, pow_succ, Nat.add_comm]
  simp_rw [t]
  exact Gauge.eventually_rel per y

namespace Wall.Shape

variable {R : Roster} (S : Shape R) {A : R.Alg} [PerfectRing A R.p]

lemma markable_iff_coboundary (i) (x : S.atlas ⊤ A) :
    S.Markable x i ↔ Gauge.Coboundary R.σ ((S.originCable i).T x) := by
  rw [S.T_originCable]
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨R.ratF A g, Eq.symm (inv_mul_eq_iff_eq_mul.mpr ?_)⟩
    refine Eq.trans ?_ hg
    rw [Gauge.back, Ground.ratF, ← Gauge.shiftMap_comp_apply, ← Laurent.map_comp,
      ← pfrobPow_one, ← pfrobPow_add, Nat.cast_one, neg_add_cancel, pfrobPow_zero,
      Laurent.map_id, Equiv.self_trans_symm]
    rfl
  · rintro ⟨y, hy⟩
    refine ⟨Gauge.back R.σ 1 y, ?_⟩
    have e : R.ratF A (Gauge.back R.σ 1 y) = y := by
      rw [Ground.ratF, Gauge.back, ← Gauge.shiftMap_comp_apply, ← Laurent.map_comp,
        ← pfrobPow_one, ← pfrobPow_add, Nat.cast_one, add_neg_cancel, pfrobPow_zero,
        Laurent.map_id, Equiv.symm_trans_self]
      rfl
    rw [Mark, e, hy, mul_inv_cancel_left]

lemma vertex_coboundary (i v) (x : S.atlas ⊤ A) :
    Gauge.Coboundary R.σ ((S.vertexCable i v).T x) ↔ S.Markable x i := by
  erw [markable_iff_coboundary, vertexCable, Cable.T_place, Gauge.coboundary_place]

lemma aux_coboundary (i k) (x : S.atlas ⊤ A) :
    Gauge.Coboundary 1 ((S.auxCable i k).T x) := by
  rw [auxCable, Cable.T_place, Gauge.coboundary_place]
  exact Gauge.coboundary_one

variable {S}

lemma Markable.coboundary {x : S.atlas ⊤ A} {i} (h : S.Markable x i)
    {b} (d : (S.profile i).Desk b) (l) :
    Gauge.Coboundary ((S.profile i).wind R.σ b) (((S.harness i d).lane l).T x) := by
  cases b with
  | none =>
    cases l
    · exact (S.vertex_coboundary ..).mpr h
    · exact ((S.vertex_coboundary ..).mpr h).contra
  | some k =>
    cases d
    · exact Gauge.coboundary_one
    · exact (S.aux_coboundary ..).contra

variable (S) in
structure Returned (i) (D : ℕ) (x : S.atlas ⊤ A) : Prop where
  origin : (((S.originCable i).roll D).T x).Bounded 0
  vertex (v) : (((S.vertexCable i v).roll D).T x).Bounded 0
  aux (k) : (((S.auxCable i k).roll D).T x).Bounded 0
  voucher {b} (d : (S.profile i).Desk b) (l) : (S.voucher i D d x l).Bounded 0

lemma Returned.machine {i D} {x : S.atlas ⊤ A} (h : S.Returned i D x)
    (hσ : R.σ ^ D = 1) {b} (d : (S.profile i).Desk b) {n}
    (r : ((S.profile i).spec b).shelf (Fin n)) :
    ((S.machine i D hσ d r).T x).Bounded 0 := by
  rw [T_machine, Shelf.bounded_pack _ le_rfl]
  exact h.voucher d

lemma Markable.returning {x : S.atlas ⊤ (baseAlg R.k)} {i} (h : S.Markable x i) :
    ∀ᶠ D in atMultiple, S.Returned i D x := by
  have ho := Cable.eventually_roll R.periodic ((S.markable_iff_coboundary ..).mp h)
  have hv : ∀ᶠ D in atMultiple, ∀ v, (((S.vertexCable i v).roll D).T x).Bounded 0 :=
    eventually_all.mpr fun v => Cable.eventually_roll R.periodic ((S.vertex_coboundary ..).mpr h)
  have ha : ∀ᶠ D in atMultiple, ∀ k, (((S.auxCable i k).roll D).T x).Bounded 0 :=
    eventually_all.mpr fun k => Cable.eventually_roll R.periodic (S.aux_coboundary ..)
  have hd : ∀ᶠ D in atMultiple, ∀ b (d : (S.profile i).Desk b) l, (S.voucher i D d x l).Bounded 0 := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun d => eventually_all.mpr fun l => ?_
    simp_rw [← T_harness]
    exact Cable.eventually_roll R.periodic (h.coboundary d l)
  filter_upwards [ho, hv, ha, hd] with _ o v a d
  exact ⟨o, v, a, d _⟩

end Wall.Shape

end OAI.NumberTheory.Langlands.LatticeModifications
