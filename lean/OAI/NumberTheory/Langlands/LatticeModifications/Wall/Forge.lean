module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Till.Etch
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Grid
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Tip
import Mathlib.Tactic.Linarith

/-!
# Chunk prices on walls / I. Coupon discounts

Paper 4, pressure saturation (shifted-chunk variant).
Abstract pricing grid plus certificate of currency resolution
and guarding near minima. We certify the minimum price of each chunk,
and arbitrary coupons against a collection of chambers on a
(labeled) gate. For a coupon a common subset of chunks is kept;
the other chunks aren't allowed ties at any chamber in the collection.
The pedestal may be any admissible price for the leftover horizon.
The coupon apex can be any admissible price below the raw kept price;
obviously we can't expect to charge all the rows in general.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open Insertion

structure Forge (Z J C : Type*) where
  grid : Z → Grid J C

namespace Forge

variable {Z J C : Type*} (F : Forge Z J C)

def cost (j : J) (c : C) (z : Z) : ℝ := (F.grid z).cost j c

structure Coupon (F : Forge Z J C) where
  collect : Finset (J → Finset C)
  keep : Finset J
  κ : ℝ
  pedestal : Z → ℝ
  gate : Z → ℝ
  apex : Z → ℝ

variable [Fintype C] [Nonempty C]

def bid (j : J) (z : Z) : ℝ := (F.grid z).bid j

def zone (τ : ℝ) (j : J) (c : C) : Set Z :=
  {z | c ∈ (F.grid z).close τ j}

variable {R : Roster} {S : Shape R}


/-- Every cost is etched when close. Use τ=0 even for non-shifted variants. -/
structure Good (D : Till S Z) (L : J → D.Horizon) (τ : ℝ) : Prop where
  nonneg : 0 ≤ τ
  etch (j c) : D.Etch (L j) (F.cost j c) (F.zone τ j c)

variable {F} {D : Till S Z} {L : J → D.Horizon} {τ : ℝ}

lemma Good.bid (a : F.Good D L τ) (h : D.Good) (j : J) :
    D.Gold (L j) (F.bid j) := by
  have b : F.bid j = Finset.univ.inf' Finset.univ_nonempty (F.cost j) := by
    ext z
    rw [Finset.inf'_apply]
    rfl
  refine Till.gold_cover (s := Finset.univ) (v := F.cost j) h ?_
    (fun c _ z => (F.grid z).bid_le ..) ?_ ?_
  · rw [b]
    exact h.paid_inf' _ fun c _ => (a.etch j c).paid
  · intro c _
    exact (a.etch j c).valid.mono fun z e =>
      (F.grid z).close_mono a.nonneg j (Grid.active.mpr (Eq.symm e))
  · intro z
    obtain ⟨c,hc⟩ := (F.grid z).best j
    exact ⟨c,Finset.mem_univ _,hc.symm⟩

namespace Coupon

def raw (c : F.Coupon) : Z → ℝ :=
  c.pedestal + ∑ j ∈ c.keep, F.bid j


lemma raw_gold (c : F.Coupon) (a : F.Good D L τ) (h : D.Good)
    {M} (hp : D.Gold (M - ∑ j ∈ c.keep, L j) c.pedestal) :
    D.Gold M c.raw := by
  simpa only [sub_add_cancel, raw, Till.Gold] using hp.add (Till.gold_sum (s := c.keep) fun j _ => a.bid h j)

variable [Fintype J] (c : F.Coupon)

def challenger (A : J → Finset C) (t : ℝ) (z : Z) : ℝ :=
  c.raw z + (F.grid z).penalty A - t

def bracket (t : ℝ) (A : J → Finset C) : Z → ℝ :=
  c.apex ⊓ c.challenger A t

def ballot (t : ℝ) : Z → ℝ :=
  if ne : c.collect.Nonempty then c.collect.inf' ne (c.bracket t) else c.apex

def offer (t : ℝ) (z : Z) : ℝ :=
  if 0 < c.gate z then c.ballot t z else c.apex z

/-- Three vertices, as price functions. -/
def tip : Tip (Z → ℝ) := ⟨c.apex, c.offer c.κ, c.offer (2*c.κ)⟩

def site (z : Z) : Tip ℝ := c.tip.map (· z)

def Eligible (z : Z) : Prop :=
  (F.grid z).close 0 ∈ c.collect ∧ c.apex z = c.raw z ∧ 0 < c.gate z


structure Fair : Prop where
  nonneg : 0 ≤ c.κ
  cap : c.apex ≤ c.raw
  no_ties {A} : A ∈ c.collect → tied A ⊆ c.keep

/-- Admissibility ingredients. -/
structure Budget (D : Till S Z) (L : J → D.Horizon) (M : D.Horizon) : Prop
    extends c.Fair where
  cash : Till.Cash c.κ
  ped : D.Gold (M - ∑ j ∈ c.keep, L j) c.pedestal
  apex : D.Gold M c.apex
  toll : D.Paid c.gate
  gate : 0 ≤ c.gate
  room {A z} : A ∈ c.collect → c.challenger A (2*c.κ) z < c.apex z →
    0 < c.gate z → 2*c.κ ≤ c.gate z

/-- The tied costs must also be admissible on the zone where the
challenger is relevant. Automatic for small coupons. -/
structure Good (D : Till S Z) (L : J → D.Horizon) (M : D.Horizon) : Prop
    extends c.Budget D L M where
  allowance {A} : A ∈ c.collect → ∀ j ∈ tied A, ∀ u ∈ A j,
    D.Valid (L j) (F.cost j u) {z | c.challenger A (2*c.κ) z < c.apex z}

lemma ballot_le (t : ℝ) : c.ballot t ≤ c.apex := by
  unfold ballot
  split
  · next ne =>
    obtain ⟨A,hA⟩ := ne
    exact (Finset.inf'_le _ hA).trans inf_le_left
  · exact le_rfl

lemma offer_le (t : ℝ) : c.offer t ≤ c.apex :=
  fun z => by rw [offer]; split; exact c.ballot_le _ _; exact le_rfl

variable {c} {z : Z} {t : ℝ} {A : J → Finset C}

lemma offer_competes (hA : A ∈ c.collect) (g : 0 < c.gate z) (t) :
    c.offer t z ≤ c.challenger A t z := by
  rw [offer,ite_eq_left g,ballot,dite_eq_left (show c.collect.Nonempty from ⟨_,hA⟩)]
  exact ((Finset.inf'_le _ hA).trans inf_le_right : _ ≤ c.challenger A t) z

lemma ballot_lt (h : c.ballot t z < c.apex z) :
    ∃ A ∈ c.collect, c.ballot t z = c.challenger A t z := by
  by_cases ne : c.collect.Nonempty
  · rw [ballot,dite_eq_left ne,Finset.inf'_apply] at h ⊢
    obtain ⟨A,hA,e⟩ := Finset.exists_mem_eq_inf' ne (fun A => c.bracket t A z)
    refine ⟨A,hA,e.trans (min_eq_right ?_)⟩
    rw [e] at h
    exact ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le
  · simp [ballot,ne] at h

lemma offer_lt (h : c.offer t z < c.apex z) :
    0 < c.gate z ∧ ∃ A ∈ c.collect, c.offer t z = c.challenger A t z := by
  rw [offer] at h
  split at h
  · next g =>
    refine ⟨g,?_⟩
    simp only [offer,ite_eq_left g]
    exact ballot_lt h
  · exact (lt_irrefl _ h).elim

lemma Eligible.hit (h : c.Eligible z) :
    c.κ ≤ c.apex z - c.tip.shallow z := by
  have a := offer_competes h.1 h.2.2 c.κ
  rw [challenger,Grid.penalty_zero,add_zero] at a
  rw [h.2.1]
  exact le_sub_comm.mp a

namespace Fair

variable (h : c.Fair)
include h

lemma ballot_high (z) (ht : 0 ≤ t) : c.apex z - c.ballot t z ≤ t := by
  rcases (c.ballot_le t z).eq_or_lt with e|e
  · rwa [e,sub_self]
  obtain ⟨A,_,e⟩ := ballot_lt e
  rw [e,challenger]
  linarith only [h.cap z,(F.grid z).penalty_nonneg A]

lemma offer_high (z) (ht : 0 ≤ t) : c.apex z - c.offer t z ≤ t := by
  rw [offer]; split
  · exact h.ballot_high _ ht
  · rwa [sub_self]

lemma site (z) : (c.site z).Good c.κ where
  shallow_le := c.offer_le _ z
  deep_le := c.offer_le _ z
  shallow_high := h.offer_high z h.nonneg
  deep_high := h.offer_high z (mul_nonneg (by norm_num) h.nonneg)
  safety he := by
    change c.offer c.κ z < c.apex z at he
    change _ ≤ c.apex z - c.offer (2*c.κ) z
    obtain ⟨g,A,hA,e⟩ := offer_lt he
    have a := offer_competes hA g (2*c.κ)
    rw [e,challenger] at he
    rw [challenger] at a
    linarith only [a,he]

lemma deficit {A} (hA : c.challenger A t z < c.apex z) :
    (F.grid z).penalty A < t := by
  rw [challenger] at hA
  linarith only [hA,h.cap z]

lemma active (ha : ¬ (c.site z).Flat) :
    0 < c.gate z ∧ ∃ A ∈ c.collect, (F.grid z).penalty A < 2*c.κ := by
  rcases (c.offer_le c.κ z).lt_or_eq with lt|e
  · obtain ⟨g,A,hA,e⟩ := offer_lt lt
    rw [e] at lt
    exact ⟨g,A,hA,(h.deficit lt).trans_le (by linarith only [h.nonneg])⟩
  rcases (c.offer_le (2*c.κ) z).lt_or_eq with lt|e'
  · obtain ⟨g,A,hA,e⟩ := offer_lt lt
    rw [e] at lt
    exact ⟨g,A,hA,h.deficit lt⟩
  · exact (ha ⟨e.symm,e'.symm⟩).elim

end Fair

/-- Average cost. -/
def mean (F : Forge Z J C) (A : J → Finset C) (j : J) : Z → ℝ :=
  ((A j).card : ℝ)⁻¹ • ∑ u ∈ A j, F.cost j u

omit [Fintype C] [Nonempty C] in
private lemma mean_valid {P} {j} (hj : j ∈ tied A)
    (h : ∀ u ∈ A j, D.Valid (L j) (F.cost j u) P) :
    D.Valid (L j) (mean F A j) P := by
  have pos : (0:ℝ) < (A j).card :=
    Nat.cast_pos.mpr (zero_lt_one.trans ((mem_tied j).mp hj))
  have a := (Till.valid_sum h).smul (Till.Cash.nat (A j).card).inv
    (inv_nonneg.mpr pos.le)
  rw [Finset.sum_const,← Nat.cast_smul_eq_nsmul ℝ,inv_smul_smul₀ pos.ne'] at a
  exact a

private lemma penalty (A : J → Finset C) (z : Z) :
    (F.grid z).penalty A + ∑ j ∈ tied A, F.bid j z =
    ∑ j ∈ tied A, mean F A j z := by
  rw [Grid.penalty,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  have pos : (0:ℝ) < (A j).card :=
    Nat.cast_pos.mpr (zero_lt_one.trans ((mem_tied j).mp hj))
  rw [Finset.sum_sub_distrib, Finset.sum_const,nsmul_eq_mul,sub_div,mul_div_cancel_left₀ _ pos.ne']
  rw [mean,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,← div_eq_inv_mul]
  rw [bid, sub_add_cancel]; rfl

namespace Good

variable {M : D.Horizon} (g : c.Good D L M) (a : F.Good D L τ) (h : D.Good)
include g a h

lemma valid_challenger (hA : A ∈ c.collect) (ct : Till.Cash t) :
    D.Valid M (c.challenger A t) {z | c.challenger A (2*c.κ) z < c.apex z} := by
  classical
  let P : Set Z := {z | c.challenger A (2*c.κ) z < c.apex z}
  have y := g.ped.mono (Set.subset_univ P)
  have y := y.add (Till.valid_sum (s := c.keep \ tied A) fun j _ =>
    (a.bid h j).mono (Set.subset_univ P))
  have y := (y.add (Till.valid_sum fun j hj =>
    mean_valid hj (g.allowance hA j hj))).add (h.valid_const ct.neg)
  rw [add_zero,add_assoc,Finset.sum_sdiff (g.no_ties hA),sub_add_cancel] at y
  suffices c.challenger A t =
      c.pedestal + (∑ j ∈ c.keep \ tied A, F.bid j) + (∑ j ∈ tied A, mean F A j) +
      (fun _ => -t) by
    rwa [this]
  funext z
  rw [challenger, raw, ← Finset.sum_sdiff (g.no_ties hA)]
  simp only [Pi.add_apply, Finset.sum_apply, ← penalty]
  abel

lemma gold_bracket (hA : A ∈ c.collect) (ct : Till.Cash t) (le : t ≤ 2*c.κ) :
    D.Gold M (c.bracket t A) :=
  g.apex.inf_guarded (g.valid_challenger a h hA ct) h fun _ _ lt =>
    (sub_le_sub_left le _).trans_lt lt

lemma gold_ballot (ct : Till.Cash t) (le : t ≤ 2*c.κ) :
    D.Gold M (c.ballot t) := by
  rw [ballot]
  split
  · exact h.gold_inf' _ fun _ hA => g.gold_bracket a h hA ct le
  · exact g.apex

lemma gold_offer (ct : Till.Cash t) (lo : 0 ≤ t) (le : t ≤ 2*c.κ) :
    D.Gold M (c.offer t) := by
  refine g.apex.select (g.gold_ballot a h ct le) h (c.ballot_le _) g.toll g.gate
    (fun z gz => ?_) (fun _ => rfl)
  rcases (c.ballot_le t z).eq_or_lt with e|lt
  · rw [e,sub_self]
    exact g.gate _
  obtain ⟨A,hA,e⟩ := ballot_lt lt
  rw [e] at lt
  exact (g.toFair.ballot_high z lo).trans
    (le.trans (g.room hA ((sub_le_sub_left le _).trans_lt lt) gz))

lemma shallow : D.Gold M c.tip.shallow :=
  g.gold_offer a h g.cash g.nonneg (by linarith only [g.nonneg])

lemma deep : D.Gold M c.tip.deep :=
  g.gold_offer a h ((show Till.Cash 2 from ⟨2, by norm_num⟩).mul g.cash)
    (mul_nonneg (by norm_num) g.nonneg) le_rfl

end Good

variable {M : D.Horizon}

lemma Budget.good (g : c.Budget D L M) (a : F.Good D L τ)
    (small : ∀ A ∈ c.collect, ∀ j ∈ tied A, 2*c.κ*(A j).card ≤ τ) :
    c.Good D L M where
  toBudget := g
  allowance {A} hA j hj u hu :=
    (a.etch j u).valid.mono fun z hz => by
      have lt := g.toFair.deficit hz
      have e : (F.grid z).cost j u - (F.grid z).bid j ≤ τ :=
        (Grid.penalty_close hj hu).trans ((mul_le_mul_of_nonneg_right lt.le
          (Nat.cast_nonneg _)).trans (small A hA j hj))
      exact Grid.mem_close.mpr (by rw [add_comm]; exact sub_le_iff_le_add.mp e)

end Coupon
end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
