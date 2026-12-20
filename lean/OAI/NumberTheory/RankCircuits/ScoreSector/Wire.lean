module

public import OAI.NumberTheory.RankCircuits.ScoreSector.Sum

/-! ## Sector price of a wire -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.RankCircuits.ScoreSector
variable {S S' I K X Y : Type} {W : Finset S → ℝ} {L : Layout S X} {M : Layout S Y}
  {w w' : X → ℝ} {T : X → K}

open Filter

namespace OAI.NumberTheory.RankCircuits.ScoreSector

lemma soft_le_of_types [Fintype X] {d : ℝ} (hd : 0 ≤ d) (w : X → ℝ) {z : EReal}
    (h : ∀ (n : ℕ), 0 < n → ∀ (c : X → Fin (n+1)) (x : Fin n → X), wordType x = c →
      ↑(((∑ i, w (x i)) + d * Real.log (Nat.card {y : Fin n → X // wordType y = c})) / n) ≤ z) :
    embedBot (soft d (fun x => ↑(w x))) ≤ z := by
  cases he : soft d (fun x => ↑(w x)) with
  | bot => exact bot_le
  | coe r =>
    rw [embedBot_coe]
    by_contra! hn
    obtain ⟨p, hp, hpr⟩ := EReal.exists_between_coe_real hn
    obtain ⟨q, hq, hqp⟩ := EReal.exists_between_coe_real hp
    obtain ⟨n, hn, hcost⟩ := ((eventually_gt_atTop 0).and
      (eventually_log_types X hd (sub_pos.mpr (EReal.coe_lt_coe_iff.mp hqp)))).exists
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
    have hi : (n:ℝ) * r ≤ (n:ℝ)*q + d * Real.log (Nat.card (X → Fin (n+1))) := by
      rw [← WithBot.coe_le_coe, ← nsmul_eq_mul, WithBot.coe_nsmul, ← he,
        nsmul_soft, soft_fiberwise _ wordType, WithBot.coe_add,
        Nat.card_eq_fintype_card]

      refine soft_le_add_log_card hd fun c => ?_
      let m := Fintype.card {y : Fin n → X // wordType y = c}
      rw [← sub_add_cancel ((n:ℝ)*q) (d * Real.log m), WithBot.coe_add]
      refine soft_le_add_log_card hd fun x => ?_
      have hx := EReal.coe_le_coe_iff.mp ((h n hn c x x.property).trans hq.le)
      rw [div_le_iff₀ hn', mul_comm q, Nat.card_eq_fintype_card] at hx
      rw [← WithBot.coe_sum, WithBot.coe_le_coe, le_sub_iff_add_le]
      exact hx
    have hc := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.mp hpr) hn'
    linarith

end OAI.NumberTheory.RankCircuits.ScoreSector

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price
variable [Field K] {v : AbsoluteValue K ℝ} (P : Price W v)
  [DecidableEq S] (a b : S)

open Trial

private abbrev wireTrial (a b : S) [Finite X] {n : ℕ} [NeZero n] (c : X → Fin (n+1)) :
    Trial (Layout.wire a b X) where
  I := Fin n
  A := {x // wordType x = c} × {x // wordType x = c}
  M := Layout.wire a b _
  word p i := (p.1.val i, p.2.val i)
  loc i _ _ _ h :=
    ⟨fun e => congrArg (fun x => x.val i) (h.1 e), fun e => congrArg (fun x => x.val i) (h.2 e)⟩

lemma sector_wire [Fintype X] (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      embedBot (soft (W {a,b}) (fun x => ↑(w x))) := by
  have hs : ({a,b} : Finset S).Nonempty := by simp
  apply le_antisymm
  · have hw : (Layout.wire a b X).IsScore (fun p => w p.1) :=
      (Layout.isScore_atom a w).pull (Layout.local_fst _ _)
    rw [show wire X K = ∑ x, fun p => if p = (x,x) then 1 else 0 by
      funext ⟨x,y⟩; simp [wire, ite_and, eq_comm]]
    refine P.sector_sum_le_soft hs ?_ hw (fun x => ?_)
    · exact (Layout.supp_prod _ _).trans (Set.union_subset
        ((Layout.supp_atom _ _).trans (by simp))
        ((Layout.supp_atom _ _).trans (by simp)))
    · rw [P.sector_delta hw, embedBot_coe]
  · refine soft_le_of_types (P.width_nonneg _ hs) _ fun n hn c x hx => ?_
    have : NeZero n := ⟨hn.ne'⟩
    let A := {y : Fin n → X // wordType y = c}
    let z : A := ⟨x,hx⟩
    have : Nonempty A := ⟨z⟩
    let t := wireTrial a b c
    have ht : t.Flat (fun p => w p.1) := fun u v => by
      obtain ⟨σ,hσ⟩ := perm_of_wordType_eq (u.1.property.trans v.1.property.symm)
      exact Fintype.sum_equiv σ _ _ fun i => congrArg w (hσ i).symm

    have he : t.read (wire X K) = wire A K := by
      funext ⟨u,v⟩
      change (∏ i, wire X K (u.val i,v.val i)) = _
      by_cases e : u = v
      · subst v
        simp [wire]
      obtain ⟨i,hi⟩ := Function.ne_iff.mp (fun h => e (Subtype.ext h))
      simp only [wire, ite_eq_right e]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
    have hz : t.read (wire X K) (z,z) ≠ 0 := by rw [he]; simp [wire]
    have hp : P.real t.M (t.read (wire X K)) = W {a,b} * Real.log (Nat.card A) := by
      rw [← WithBot.coe_eq_coe, ← P.val_eq_real _ (fun e => hz (congrFun e _)), he]
      exact P.val_wire a b A
    have hl := P.payoff_le_sector ht hz
    rw [payoff, hp, add_comm, show t.len = n from Fintype.card_fin n] at hl
    exact hl

lemma sector_wire_iSup (w : X → ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) =
      ⨆ s : Finset X, embedBot (soft (W {a,b}) (fun x : s => ↑(w x))) := by
  let f (s : Finset X) (p : ↥s × ↥s) : X × X := (p.1, p.2)
  have hf (s : Finset X) : (Layout.wire a b s).Local (Layout.wire a b X) (f s) :=
    fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e), fun e => congrArg Subtype.val (h.2 e)⟩
  have he (s : Finset X) : (fun p => wire X K (f s p)) = wire s K := by
    funext p; simp [wire, f]
  apply le_antisymm
  · refine P.sector_le_of_cofinal fun t ht _ => ?_
    let s := ((ht.image Prod.fst).union (ht.image Prod.snd)).toFinset
    refine ⟨_, _, _, hf s, ?_, le_iSup_of_le s ?_⟩
    · intro p hp
      exact ⟨(⟨p.1, Set.Finite.mem_toFinset _ |>.mpr (.inl ⟨p,hp,rfl⟩)⟩,
        ⟨p.2, Set.Finite.mem_toFinset _ |>.mpr (.inr ⟨p,hp,rfl⟩)⟩), rfl⟩
    · rw [he]
      exact (P.sector_wire a b (fun x : s => w x)).le

  · refine iSup_le fun s => ?_
    rw [← P.sector_wire a b (fun x : s => w x), ← he]
    exact P.sector_pull_le (fun p => w p.1) _ (hf s)

lemma sector_wire_zero (w : X → ℝ) (hd : W {a,b} = 0) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ⨆ x, (w x : EReal) := by
  apply le_antisymm
  · rw [sector_wire_iSup, hd]
    refine iSup_le fun s => ?_
    by_contra! h
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real h
    apply hy'.not_ge
    rw [← embedBot_coe, embedBot_le, soft_zero]
    exact Finset.sup_le fun x _ =>
      WithBot.coe_le_coe.mpr (EReal.coe_le_coe_iff.mp ((le_iSup (fun x => (w x : EReal)) x).trans hy.le))
  · refine iSup_le fun x => ?_
    simpa [wire] using P.entry_le_sector (Layout.wire a b X) (fun p => w p.1)
      (T := wire X K) (x := (x,x)) (by simp [wire])

lemma sector_wire_le_iff (w : X → ℝ) (hd : 0 < W {a,b}) (y : ℝ) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) ≤ y ↔
      ∀ s : Finset X, ∑ x ∈ s, Real.exp (w x / W {a,b}) ≤ Real.exp (y / W {a,b}) := by
  rw [sector_wire_iSup, iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [← embedBot_coe, embedBot_le, ← scaleBot_le_scaleBot (inv_pos.mpr hd),
    ← expBot_le_expBot, expBot_soft hd.ne']
  simp only [scaleBot_coe, expBot_coe, div_eq_inv_mul]
  rw [Finset.sum_coe_sort s (fun x => Real.exp ((W {a,b})⁻¹ * w x))]

lemma sector_wire_log (hd : 0 < W {a,b}) {r : ℝ} (hr : 0 < r)
    (h : HasSum (fun x => Real.exp (w x / W {a,b})) r) :
    P.sector (Layout.wire a b X) (fun p => w p.1) (wire X K) = ↑(W {a,b} * Real.log r) := by
  apply le_antisymm
  · rw [P.sector_wire_le_iff a b _ hd, mul_div_cancel_left₀ _ hd.ne', Real.exp_log hr]
    exact fun s => sum_le_hasSum s (fun _ _ => (Real.exp_pos _).le) h
  · by_contra! hn
    obtain ⟨y, hy, hy'⟩ := EReal.exists_between_coe_real hn
    have hub := (P.sector_wire_le_iff a b w hd y).mp hy.le
    have hir := le_of_tendsto h (Eventually.of_forall hub)
    rw [← Real.log_le_iff_le_exp hr, le_div_iff₀ hd, mul_comm] at hir
    exact hy'.not_ge (EReal.coe_le_coe_iff.mpr hir)

lemma sector_wire_geometric {c : ℝ} (hc : 0 < c) :
    P.sector (Layout.wire a b ℕ) (fun p => -c * p.1) (wire ℕ K) =
      ↑(W {a,b} * -Real.log (1 - Real.exp (-c / W {a,b}))) := by
  rcases (P.width_nonneg {a,b} (by simp)).eq_or_lt with he | hd
  · rw [P.sector_wire_zero a b (fun x : ℕ => -c * x) he.symm, ← he, zero_mul]
    apply le_antisymm
    · exact iSup_le fun x => EReal.coe_le_coe_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (Nat.cast_nonneg _))

    · exact le_iSup_of_le 0 (by simp)
  · have he : Real.exp (-c / W {a,b}) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos hc) hd)
    rw [← Real.log_inv]
    refine P.sector_wire_log a b (w := fun x : ℕ => -c * x) hd
      (inv_pos.mpr (sub_pos.mpr he)) ?_
    refine (hasSum_geometric_of_lt_one (Real.exp_pos _).le he).congr_fun fun x => ?_
    rw [← Real.exp_nat_mul, mul_comm (-c), ← mul_div_assoc]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price

-- Credit: part of the sector_wire upper bound proof (diagonal decomposition,
-- layout support) adapts val_wire_soft (seed OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Sum) for scored prices.
