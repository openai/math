module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Venue
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Projection

/-!
# Billing the unpowered year
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open CategoryTheory.Langlands

open Filter Set
open scoped Topology


open Crystal
universe u
variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}
  {P : Depot J} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}]
  {ι : Type} [Fintype ι] {K : Set (ι → ℝ)} {F : Type} [Preorder F] [Zero F]

open Diagonal Snapshot

private lemma bundle_bill {ν : Type} [Fintype ν]
    (A : Aerial C) (t : ν → ℝ)
    (p : ν → A.Pic v) (raw : ν → ∀ i, Sb (A.bus v i))
    (h : ∀ r, (A.sound v).Shows (raw r) (p r)) :
    (A.sound v).Shows (fun i =>
      (bill _ (fun r => v.width i * t r)).push (Sb.prodPi fun r => raw r i))
      (Finset.univ.sup fun r => lower (t r) (p r)) := by
  classical
  let cut r i := (tau (v.width i * t r) _).push (raw r i)
  have sum (s : Finset ν) :
      (A.sound v).Shows (fun i => s.sup (fun r => cut r i))
        (s.sup fun r => lower (t r) (p r)) := by
    induction s using Finset.induction with
    | empty => simp only [Finset.sup_empty]; exact (A.sound v).shows_bot
    | insert a _ _ ih =>
      simp only [Finset.sup_insert]
      exact ((h a).lower (t a)).sup ih
  refine (sum _).congr (.of_forall fun i => ?_)
  exact eq_of_forall_ge_iff fun _ => by simp [bill_push, cut]

namespace Venue
variable {X Y Z : Estate C V P v K F}

variable (o : Venue K) {D : Rectangles P v X.air}

lemma paints_receipts (h : X.Matches o.z D)
    (T : P.Table) {t} (ht : 0 < t) (B) :
    (X.air.mix V v).Paints (X := fun _ => X.air.bus v)
      (fun j => receipts D T j t B)
      (push ((X.air.outer V).shutter (v.outer V))
        ((T.outer I).bill (v.outer V) (X.air.outer V)) ((o.reel X).showAt t (B+T.cash))) := by
  rw [showAt o X ht]
  let p j r := X.pages j r 0 (t • o.z) (B+T.cash)
  choose raw hr using fun j r => (X.air.sound v).sub_surjective (p j r).val
  have hraw := X.binds _ (o.ray ht) 0 (B+T.cash) raw (.of_forall hr)
  have hout := hraw.push ((T.outer I).check (v.outer V) (X.air.outer V))
  let raw' j i :=
    (bill _ (fun r => v.width i * (T.cash - T.fee j r))).push (Sb.prodPi fun r => raw j r i)
  unfold Sound.Mix.Paints
  refine Eq.trans ?_ (((X.air.mix V v).blend_sub (X := fun _ => X.air.bus v) raw').trans hout.val)
  refine (X.air.mix V v).blend_congr ?_
  filter_upwards [h, X.tidy] with j hj htidy
  symm
  refine (bundle_bill X.air (fun r => T.cash - T.fee j r) (p j) (raw j) (hr j)).val.trans ?_
  refine congrArg _ (Finset.sup_congr rfl fun r _ => ?_)
  rw [hj r t ht]
  exact ((htidy r).outline 0 |>.lowerD (o.ray ht) _ (sub_nonneg.mpr (T.le j r))).trans
    (congrArg _ (by ring))

private lemma paints_le {x y : J → X.air.Pic v} {a b}
    (hx : (X.air.mix V v).Paints (X := fun _ => X.air.bus v) x a)
    (hy : (X.air.mix V v).Paints (X := fun _ => X.air.bus v) y b)
    (h : Tendsto (fun j => gap (x j) (y j)) V.f (𝓝 0)) : a ≤ b :=
  gap_eq_zero.mp (tendsto_nhds_unique ((hx.gap hy).congr fun _ => div_one _) h)

lemma settlement [(V.prod U).CI] (h : X.Matches o.z D)
    {T hi H} (hex : Exposure D T hi H) :
    Settlement D id (o.flag X) T hi H := by
  let f := (T.outer I).bill (v.outer V) (X.air.outer V)
  have h' : ∃ᶠ t in 𝓝[>] (0:ℝ),
      push _ f ((o.reel X).showAt t (H+T.cash)) ≤ hi.cover :=
    (hex.2.and_eventually self_mem_nhdsWithin).mono fun _ ht =>
      paints_le (o.paints_receipts h T ht.2 H) hi.paints ht.1
  have hw := add_pos_of_pos_of_nonneg hex.1 T.nonneg
  refine ⟨hex.1, fun p => (o.reel X).pay _ hw h' (flange_nonneg _ p), ?_⟩
  intro dust q hd p hp
  erw [sup_comm _ dust.cover, sup_comm _ (lower H _), ← sup_assoc]
  refine ((o.reel X).recover f hw
    (fun x t => Sound.push_lower _ _ t x) h' hex.1.le hd.1 ?_).trans
    (sup_le_sup le_rfl (mono_push _ ((o.flag X).mono_cut hp le_rfl)))
  intro p hp
  refine ((hd.2 p hp).and_eventually self_mem_nhdsWithin).mono fun t ht => ?_
  rw [add_right_comm H]
  exact paints_le hi.paints (dust.paints.sup (o.paints_receipts h T ht.2 _)) ht.1

end Venue

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]


lemma depot_closed [U.CI] (P' : Depot I) {A B E : Aerial C} (s : Aerial.Sends A B E) :
    (P'.split v s).Closed := by
  intro x y z h
  apply (A.sound v).test_closed
  intro ε he
  obtain ⟨a, b, c, h₁, h₂, h₃, h₄⟩ := h (ε/2) (half_pos he)
  refine ⟨a.val, b.val, c.val, h₁, ?_, ?_, ?_⟩
  all_goals
    rw [← Snapshot.ofReal_gap, ENNReal.ofReal_lt_ofReal_iff he]
    exact lt_of_le_of_lt (by assumption) (half_lt_self he)

variable {X Y Z : Estate C V P v K F}


lemma Estate.Couple.sees {s} (h : X.Couple Y Z s)
    {z} (hz : z ∈ wing K) (u w) :
    ((P.outer I).split (v.outer V) (s.outer V)).Sees
      (X.chart 0 z u) (Y.chart 0 z w) (Z.chart 0 z (u+w)) := by
  let x j r := (X.pages j r 0 z u).val
  let y j r := (Y.pages j r 0 z w).val
  let c j r := (Z.pages j r 0 z (u+w)).val
  choose! a b d ha hb hd ht using fun j r (hr : (s.split v).Test (x j r) (y j r) (c j r)) =>
    Sound.test_lift _ _ _ _ hr
  have hx := X.binds z hz 0 u a (h.mono fun j h r => ha j r (h r z hz u w))
  have hy := Y.binds z hz 0 w b (h.mono fun j h r => hb j r (h r z hz u w))
  have hc := Z.binds z hz 0 (u+w) d (h.mono fun j h r => hd j r (h r z hz u w))
  erw [SnapSplit.Sees, ← hx.val, ← hy.val, ← hc.val]
  apply Sound.test_sub
  apply (V.eventually_prod).mpr
  exact h.mono fun j h => .of_forall fun i => (Diagonal.arrow_rel ..).mpr fun r =>
    ht j r (h r z hz u w) i

lemma Venue.pair [(V.prod U).CI] (o : Venue K) {s} (h : X.Couple Y Z s) :
    ((P.outer I).split (v.outer V) (s.outer V)).Jets (o.flag X) (o.flag Y) (o.flag Z) := by
  refine reels_pair (depot_closed _ _) (x := o.reel X) (y := o.reel Y) (z := o.reel Z) ?_
  intro t ht u w
  rw [o.showAt X ht, o.showAt Y ht, o.showAt Z ht]
  exact h.sees (o.ray ht) u w

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
