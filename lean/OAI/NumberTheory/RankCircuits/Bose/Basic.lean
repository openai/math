module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic
public import OAI.NumberTheory.RankCircuits.Bose.Mask
public import OAI.NumberTheory.RankCircuits.PriceGeometry.Basic

/-! # Basic estimates of the scalar model -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Bose

open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S A B C K : Type} {W : Finset S → ℝ}
  [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)

open Chip
open Device
open Polynomial

lemma price_one : (Device.pure (1:K)).price P = 0 := by
  unfold Device.price

  change P.sector (.subsingle S Unit) (fun _ => 0) (fun _ => 1) = 0
  rw [Price.sector_const_eq,P.val_one]
  simp

lemma model_empty (r : Pair S) : model P r ∅ = 0 := by
  rw [← price_one P]
  refine Same.price (((bundle_empty P (X : K[X])).row r).trans ?_)
  refine Le.antisymm ?_ ?_
  · refine here_le_mul ?_ (here_pure r.site _) (fun _ => ())
      (fun p => (1:K[X]).coeff p.2) ?_ ?_
    · exact ⟨fun _ _ _ => ⟨fun h e => Prod.ext rfl (h.2 e),
        fun h => ⟨trivial,fun e => congrArg Prod.snd (h e)⟩⟩⟩
    · simp
    · rintro ⟨_,n⟩
      cases n <;> simp [coeff_one]
  · exact le_of (fun _ => ((),0)) (Layout.local_const _ _ _) (by simp) (by simp)

lemma model_nonneg (r : Pair S) (F : Finset (Pair S)) : 0 ≤ model P r F := by
  rw [← model_empty P r]
  exact model_mono P r (Finset.empty_subset _)

/-- Geometric wire value. -/
def hingeCost (d c : ℝ) := d * -Real.log (1 - Real.exp (-c/d))

lemma model_wire (r p : Pair S) (h : p.score < r.score ∨ p = r) :
    model P r {p} = hingeCost (P.d p.site r.site) (r.score-p.score) := by
  rcases h with h|rfl
  · let T := (tap p.site p.score (X:K[X])).row r
    refine ((bundle_singleton P (X:K[X]) p).row r).price.trans ?_
    change T.price P = _
    refine Eq.trans ?_ (P.sector_wire_geometric p.site r.site (sub_pos.mpr h))
    have e : T.val = wire ℕ K := by funext ⟨d,e⟩; simp [T,wire,coeff_X_pow,eq_comm]
    unfold price
    rw [e]
    have hw : T.loc.IsScore (fun u => -(r.score-p.score)*u.1) :=
      Layout.At.isScore (s:=p.site) (fun _ _ h => by rw [h.1 rfl])
    refine P.sector_score_congr T.isScore hw ?_
    rintro ⟨d,e⟩ hne
    have de : d=e := by simpa [wire] using hne
    simp [T,de]; ring
  · rw [← Finset.insert_empty,model_insert,model_empty,P.d_self]
    simp [hingeCost]

private lemma model_reader (r : Pair S) (H F : Finset (Pair S)) :
    bill P (extend (rowRead (flat LinearMap.id) r) (bundle H (X:K[X]))) (bundle F X) =
      model P r (H∪F) := by
  rw [← bill_prod, ← (bundle_union ..).test, ← bill_row,bill_flat]
  rfl

lemma model_increment (r q : Pair S) (F G H : Finset (Pair S)) :
    model P r (H∪G) + model P q F ≤
      model P r (H∪insert q F) + model P q (F∪G) := by
  rw [← model_reader, ← model_reader P r]
  exact universal ..

lemma model_subadd (r : Pair S) (F G : Finset (Pair S)) :
    model P r (F∪G) ≤ model P r F + model P r G := by
  simpa [model_empty,model_insert] using model_increment P r r ∅ G F

lemma model_via (r q : Pair S) (H : Finset (Pair S)) (hq : q ∈ H) (G) :
    model P r (H∪G) ≤ model P r H + model P q G := by
  simpa [model_empty,hq] using model_increment P r q ∅ G H

lemma model_attach_many (r : Pair S) (H : Finset (Pair S))
    {I : Type} (s : Finset I) (p q : I → Pair S)
    (hq : ∀ i ∈ s, q i ∈ insert r H) :
    model P r (H ∪ s.image p) ≤ model P r H + ∑ i ∈ s, model P (q i) {p i} := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have qi : q i ∈ insert r (H ∪ s.image p) := by
      simpa [Finset.insert_union] using
        (Finset.mem_union_left (s.image p) (hq i (by simp)))
    have via := model_via P r (q i) _ qi {p i}
    rw [Finset.insert_union,model_insert,model_insert] at via
    rw [Finset.union_assoc,Finset.union_singleton] at via
    rw [Finset.image_insert,Finset.sum_insert hi,
      add_comm (model P (q i) _),← add_assoc]
    exact via.trans (add_le_add (ih fun _ h => hq _ (by simp [h])) le_rfl)

lemma ereal_coe_sum {I : Type*} (s : Finset I) (f : I → ℝ) :
    (↑(∑ i ∈ s, f i) : EReal) = ∑ i ∈ s, (f i:EReal) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,EReal.coe_add,ih]

lemma model_bound (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    model P r F ≤ (↑(∑ p ∈ F, hingeCost (P.d p.site r.site) (r.score-p.score)) : EReal) := by
  have hm := model_attach_many P r ∅ F id (fun _ => r) (by simp)
  rw [Finset.empty_union, Finset.image_id, model_empty,zero_add] at hm
  rw [ereal_coe_sum]
  exact hm.trans (Finset.sum_le_sum fun p hp => (model_wire P r p (h p hp)).le)

lemma model_real (r : Pair S) (F : Finset (Pair S))
    (h : ∀ p ∈ F, p.score < r.score ∨ p = r) :
    ((model P r F).toReal : EReal) = model P r F :=
  EReal.coe_toReal ((model_bound P _ _ h).trans_lt (EReal.coe_lt_top _)).ne
    (ne_bot_of_le_ne_bot (by simp : (0:EReal) ≠ ⊥) (model_nonneg ..))

def adjust (b : ℝ) (p : Pair S) : Pair S := ⟨p.site,p.score+b⟩

lemma model_adjust (r : Pair S) (F : Finset (Pair S)) (b : ℝ) :
    model P (adjust b r) (F.image (adjust b)) = model P r F := by
  let D (a : ℝ) := (Device.pi fun p : F =>
      tap p.val.site (p.val.score+a) (X:K[X])).row (adjust a r)
  have h : Same P (modelDevice K (adjust b r) (F.image (adjust b))) (D b) := by
    apply Same.row
    exact bundle_index P _ _ (fun p : F => adjust b p.val) (fun q => by simp)
  unfold model
  rw [h.price]
  let M := modelDevice K r F
  refine P.sector_score_congr (T:=M.val) (D b).isScore M.isScore ?_
  rintro ⟨f,e⟩ hn
  have fe : ∑ p, f p = e := by
    change (modelDevice K r F).val (f,e) ≠ 0 at hn
    rw [model_val] at hn
    split at hn <;> simp_all
  change (∑ p : F, (p.val.score+b)*f p) + -((r.score+b)*e) =
    (∑ p : F, p.val.score*f p) + -(r.score*e)
  simp_rw [add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum, fe]
  ring
