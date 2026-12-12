module

public import OAI.NumberTheory.Transcendence.Tensor.Layout.Restrictions
public import Mathlib.Basic.Real.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import OAI.NumberTheory.Transcendence.Tensor.Price.Sums

/-! # Rectangular sectors

K5 concentration tests general row systems with *variable wire counts* at
each site (avoiding the baseline synchronization of §K5.1). For the bridge
one needs room control at the **joint** dimension scale.

Certificate: a site-product density, with mass ≥ 1/d on the supported port
indices. This file gives the power trick used to turn such a room certificate
into rectangular regions (sector projectors) of small enough dimension.

Sectors can record all local histogram data at once. They depend only on
the layout, not the certificate or score. See also the global word type
calculation of `OAI.NumberTheory.Transcendence.Tensor.Price.Sums`, which we use here to count.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Classical

variable {S X : Type} (L : Layout S X) (n : ℕ)

/-- Certify space for a set of port indices. Usually this is the set of columns
used by a row test. On test powers, sectors meeting the product of these sets
admit compression to the corresponding power of d. -/
def Room [Fintype X] (d : ℝ) (u : X → Prop) : Prop :=
  ∃ p : X → ℝ, L.Pure p ∧ (∀ x, 0 ≤ p x) ∧ (∑ x, p x) = 1 ∧
    ∀ x, u x → 1 ≤ d * p x

def relation : Setoid (Fin n → X) where
  r x y := ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i))
  iseqv := by
    constructor
    · exact fun x a => ⟨.refl _, fun _ => L.refl _ _⟩
    · intro x y h a
      obtain ⟨σ, hσ⟩ := h a
      exact ⟨σ.symm, fun i => L.symm (by simpa using hσ (σ.symm i))⟩
    · intro x y z h k a
      obtain ⟨σ, hσ⟩ := h a
      obtain ⟨τ, hτ⟩ := k a
      exact ⟨σ.trans τ, fun i => L.trans (hσ i) (hτ _)⟩

/-- Histograms at each site. -/
def Sector := Quotient (relation L n)

instance [Finite X] : Fintype (Sector L n) :=
  letI : Finite (Sector L n) := by unfold Sector; infer_instance
  .ofFinite _

instance [Nonempty X] : Nonempty (Sector L n) := by
  unfold Sector
  exact ⟨Quotient.mk _ (fun _ => Classical.arbitrary _)⟩

variable {n}

def sector (x : Fin n → X) : Sector L n := Quotient.mk _ x

theorem sector_eq_iff {x y : Fin n → X} : sector L x = sector L y ↔
    ∀ a, ∃ σ : Equiv.Perm (Fin n), ∀ i, L.rel a (x i) (y (σ i)) :=
  ⟨Quotient.exact, @Quotient.sound _ (relation L n) x y⟩

variable {L}

def Sector.rep (s : Sector L n) : Fin n → X := Quotient.out s

@[simp] theorem Sector.sector_rep (s : Sector L n) : sector L s.rep = s :=
  Quotient.out_eq s

variable (L n) in
theorem card_sector [Fintype X] :
    Fintype.card (Sector L n) ≤ (n+1) ^ Fintype.card X := by
  rw [← Fintype.card_fin (n+1), ← Fintype.card_fun]
  apply Fintype.card_le_of_injective (fun s => wordType s.rep)
  intro s t h
  obtain ⟨σ, hσ⟩ := perm_of_wordType_eq h
  rw [← s.sector_rep, ← t.sector_rep]
  exact (sector_eq_iff L).mpr (fun _ => ⟨σ, fun i => by rw [hσ]⟩)

theorem sector_tpow_eq {x y : Fin n → X} {K : Type} [CommMonoid K]
    {p : X → K} (hp : L.Pure p) (h : sector L x = sector L y) :
    tpow p n x = tpow p n y := by
  obtain ⟨s,c,f,hf,hp⟩ := hp
  simp only [tpow_apply, hp, Finset.prod_mul_distrib]
  rw [Finset.prod_comm (f := fun i a => f a (x i)), Finset.prod_comm (f := fun i a => f a (y i))]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp h a
  apply Fintype.prod_equiv σ
  exact fun i => hf a _ _ (hσ i)

theorem sector_score_eq {x y : Fin n → X} {K : Type} [AddCommMonoid K]
    {score : X → K} {a : S} (hp : L.At a score) (h : sector L x = sector L y) :
    ∑ i, score (x i) = ∑ i, score (y i) := by
  obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp h a
  apply Fintype.sum_equiv σ
  exact fun i => hp _ _ (hσ i)

namespace Sector

variable (s : Sector L n)

/-- Port indices in the sector. -/
abbrev Seat := {x // sector L x = s}

instance : Nonempty s.Seat := ⟨⟨_, s.sector_rep⟩⟩

/-- Sector layout restricted to its rectangle. -/
def net : Layout S s.Seat where
  rel a x y := (L.pow n).rel a x.val y.val
  equivalence a := ((L.pow n).equivalence a).comap _
  separate h := Subtype.ext ((L.pow n).separate h)
  glue x f := by
    obtain ⟨y,hy⟩ := (L.pow n).glue x.val (fun a => (f a).val)
    refine ⟨⟨y, ?_⟩, hy⟩
    apply Eq.trans _ x.property
    rw [sector_eq_iff]
    intro a
    obtain ⟨σ,hσ⟩ := (sector_eq_iff L).mp ((f a).property.trans x.property.symm) a
    exact ⟨σ, fun i => L.trans (hy a i) (hσ i)⟩

theorem local_val : s.net.Local (L.pow n) Subtype.val := fun _ _ _ => id

theorem pure_mask [Finite X] (K : Type) [CommSemiring K] [DecidableEq (Sector L n)] :
    (L.pow n).Pure (fun x => if sector L x = s then (1 : K) else 0) := by
  let := Fintype.ofFinite s.Seat
  let G := L.pow n
  have h := (Layout.pure_eq (K := K) (G.local_fst s.net)
    (s.local_val.comp (G.local_snd s.net))).contract
  refine h.congr fun x => ?_
  dsimp only [Function.comp]
  split_ifs with hx
  · rw [Fintype.sum_eq_single (⟨x,hx⟩ : s.Seat)]
    · exact ite_eq_left rfl
    · intro y hy
      exact ite_eq_right fun e => hy (Subtype.ext e.symm)
  · exact Finset.sum_eq_zero fun y _ =>
      ite_eq_right fun (e : x = y.val) => hx ((congrArg (sector L) e).trans y.property)

end Sector

/-- A sector meeting the allowed columns admits dimension control. This is
a site-local version of the Kraft/type class calculation of
`OAI.NumberTheory.Transcendence.Tensor.Price.Sums`. -/
theorem Room.card_seat [Fintype X] {d : ℝ} {u : X → Prop}
    (h : Room L d u) (hd : 0 ≤ d) {s : Sector L n} (y : s.Seat)
    (hy : ∀ i, u (y.val i)) :
    (Nat.card s.Seat : ℝ) ≤ d ^ n := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  have nn (x : Fin n → X) : 0 ≤ d ^ n * tpow p n x :=
    mul_nonneg (pow_nonneg hd _) (Finset.prod_nonneg fun _ _ => h0 _)
  calc
    _ = ∑ _ : s.Seat, (1:ℝ) := by simp [Nat.card_eq_fintype_card]
    _ ≤ ∑ x : s.Seat, d ^ n * tpow p n x.val := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [sector_tpow_eq hp (x.property.trans y.property.symm)]
      simpa [Finset.prod_mul_distrib, tpow_apply] using
        Finset.one_le_prod₀ (s := Finset.univ) (fun i _ => hm (y.val i) (hy i))
    _ ≤ ∑ x : Fin n → X, d ^ n * tpow p n x := by
      let f x := d ^ n * tpow p n x
      simpa [f] using (Finset.sum_le_sum_of_subset_of_nonneg (f := f)
        (Finset.subset_univ (Finset.univ.map (Function.Embedding.subtype
          (fun x => sector L x = s))))
        (fun x _ _ => nn x))
    _ = _ := by
      rw [← Finset.mul_sum]
      unfold tpow tpi
      rw [← Fintype.prod_sum (fun _ : Fin n => p)]
      simp [h1]

namespace Room

variable {Y : Type} [Fintype X] [Fintype Y] {M : Layout S Y} {u : X → Prop} {d : ℝ}

theorem mono {v : X → Prop} {e : ℝ} (h : Room L d u)
    (he : d ≤ e) (hv : ∀ x, v x → u x) : Room L e v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  exact ⟨p,hp,h0,h1, fun x hx => (hm x (hv x hx)).trans
    (mul_le_mul_of_nonneg_right he (h0 _))⟩

theorem full [Nonempty X] (L : Layout S X) (u : X → Prop) :
    Room L (Fintype.card X) u := by
  have : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  exact ⟨_, L.pure_const (Fintype.card X : ℝ)⁻¹,
    fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), by simp [this], fun _ _ =>
      (mul_inv_cancel₀ this).ge⟩

private theorem via {w : Y → Prop} (p : X → ℝ) (hp : L.Pure p) (h0 : ∀ x, 0 ≤ p x)
    (h1 : (∑ x, p x) = 1) {f : X → Y} (hf : L.Local M f)
    (hm : ∀ y, w y → 1 ≤ d * ∑ x, if f x = y then p x else 0) :
    Room M d w := by
  refine ⟨fun y => ∑ x, if f x = y then p x else 0, ?_, ?_, ?_, hm⟩
  · have r := Layout.res_kernel p (Layout.pure_eq (hf.comp (L.local_fst M)) (L.local_snd M))
    exact (hp.res r).congr fun y => by simp
  · exact fun y => Finset.sum_nonneg fun _ _ => ite_nonneg (h0 _) le_rfl
  · rw [Finset.sum_comm]
    simpa using h1

theorem push {v : Y → Prop} {f : X → Y} (h : Room L d u) (hd : 0 ≤ d)
    (hf : L.Local M f)
    (hv : ∀ y, v y → ∃ x, u x ∧ f x = y) : Room M d v := by
  obtain ⟨p,hp,h0,h1,hm⟩ := h
  apply via p hp h0 h1 hf
  intro y hy
  obtain ⟨x,hx,hxy⟩ := hv y hy
  apply (hm x hx).trans
  refine mul_le_mul_of_nonneg_left ?_ hd
  exact le_trans (ite_eq_left hxy).ge
    (Finset.single_le_sum (f := fun x => if f x = y then p x else 0)
      (fun _ _ => ite_nonneg (h0 _) le_rfl) (Finset.mem_univ x))

/-- Merge two certificates at cost two per site.

Sample both port indices independently, then at each site choose by a private
coin between them, to produce an output port index. Each marginal is dominated
up to this cost (by choosing all the coins one way). The output law is pure
because the samplings and the selector are site-wise independent. -/
theorem merge (A : Finset S) (hA : L.supp ⊆ A) (hd : 0 ≤ d)
    {v : X → Prop} (hu : Room L d u) (hv : Room L d v) :
    Room L (d * 2 ^ A.card) (fun x => u x ∨ v x) := by
  let U := (A → Bool)
  let coin : Layout S U := Layout.shared (fun a : ↥A => a.val) Bool
  let input := coin.prod (L.prod L)
  obtain ⟨choose,hchoose⟩ := Classical.axiomOfChoice fun r : U × X × X =>
    L.glue r.2.1 (fun a => if hm : a ∈ A then
      if r.1 ⟨a, hm⟩ then r.2.1 else r.2.2 else r.2.1)
  have hl : input.Local L choose := by
    intro a r s hrs
    apply L.trans (hchoose r a)
    refine L.trans ?_ (L.symm (hchoose s a))
    split
    · rw [hrs.1 ⟨a, ‹_›⟩ rfl]
      split
      · exact hrs.2.1
      exact hrs.2.2
    exact hrs.2.1
  have const (x y : X) (b : Bool) :
      choose ((fun _ => b), x,y) = if b then x else y := by
    apply L.separate
    intro a
    by_cases hm : a ∈ A
    · simpa [hm] using hchoose ((fun _ => b),x,y) a
    exact L.rel_of_notMem (fun ha => hm (hA ha)) _ _
  obtain ⟨p,hp,hp0,hp1,hpm⟩ := hu
  obtain ⟨q,hq,hq0,hq1,hqm⟩ := hv
  have nne : 0 < (2:ℝ)^A.card := pow_pos (by norm_num) _
  have mass (x y : X) : 0 ≤ ((2:ℝ)^A.card)⁻¹ * (p x * q y) :=
    mul_nonneg (inv_nonneg.mpr nne.le) (mul_nonneg (hp0 _) (hq0 _))
  apply via _ ((coin.pure_const (((2:ℝ)^A.card)⁻¹)).tmul (hp.tmul hq))
    (fun _ => mass _ _) _ hl
  · intro z hz
    simp only [Fintype.sum_prod_type, tmul_apply]
    obtain ⟨b,hb⟩ : ∃ b : Bool, if b then u z else v z := by
      cases hz with
      | inl h => exact ⟨true, h⟩
      | inr h => exact ⟨false, h⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        ite_nonneg (mass _ _) le_rfl) (Finset.mem_univ (fun _ => b)))
      (mul_nonneg hd nne.le))
    simp_rw [const]
    cases b
    · simpa [← Finset.mul_sum, ← Finset.sum_mul, hp1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hqm z (by simpa using hb)
    · rw [Finset.sum_comm]
      simpa [← Finset.mul_sum, ← Finset.sum_mul, hq1, mul_assoc,
        mul_inv_cancel_left₀ nne.ne'] using hpm z (by simpa using hb)
  · simp [Fintype.sum_prod_type, U, ← Finset.mul_sum, hq1, hp1, nne.ne']

end Room

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
