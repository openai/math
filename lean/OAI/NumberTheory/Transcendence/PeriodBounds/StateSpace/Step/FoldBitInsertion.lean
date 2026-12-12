module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BitInsertion
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.FoldAmbient

/-!
# Elementary folding identities
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace BitInsertionIdentities

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open StateBlocks Blocks Arena

section
omit [A.FlagInterpolation]

def changeKeys {κ : Type} (k : ℕ) (e : ι ≃ κ) : box ι k ≃ box κ k :=
  Equiv.arrowCongr e (Equiv.refl (Word (.radius k)))

omit [A.Fold] in
lemma change_hold {κ : Type} [Finite κ] (e : ι ≃ κ) {x : AmbientSpace A t ι} {f} (h : Holds f x) :
    Holds (fun k => run (changeKeys k e) (f k)) (x.reindex e) := by
  refine (Tensor.holds_reindex e h).congr (.of_forall fun k => ?_)
  exact congrArg (fun e => run e (f k)) (Equiv.symm_bijective.injective (Equiv.ext fun _ => rfl))

def rows (κ ι : Type) (k : ℕ) : box (κ × ι) k ≃ (κ → box ι k) :=
  (radial k).rows.toEquiv

def cut (ι : Type) (k : ℕ) : box (Bool × ι) k ≃ box ι k × box ι k :=
  (rows _ _ k).trans (Equiv.boolArrowEquivProd _)

omit [Finite ι] in
lemma fn_eq (j n k) (x : A (box (StateBlocks n × ι) k)) :
    fn j n k x = A.foldMany j n (run (rows _ _ k) x) := rfl

lemma insertBit_hold (j : ℕ) {x : AmbientSpace A t (Bool × ι)} {f} (h : Holds f x) :
    Holds (fun k => refold j (run (cut ι k) (f k))) (insertBit j x) := by
  refine (holds_fold j 1 (change_hold _ h)).congr (.of_forall fun k => ?_)
  rw [fn_eq, foldMany_succ, foldMany_zero, ← refold_run]
  simp only [← run_seq]
  exact congrArg (fun e => refold j (run e (f k))) (Equiv.ext fun p => rfl)

lemma fold_zero (j : ℕ) (x : AmbientSpace A t (StateBlocks 0 × ι)) :
    x.fold j 0 = x.reindex vacant := by
  refine Holds.unique ?_ (change_hold vacant (holds_rep x))
  refine (holds_fold _ _ (holds_rep x)).congr (.of_forall fun k => ?_)
  rw [fn_eq, foldMany_zero, ← run_seq]
  rfl

lemma fold_peel (j n : ℕ) (x : AmbientSpace A t (StateBlocks (n+1) × ι)) :
    x.fold j (n+1) = fold j n (insertBit j (x.reindex (wirePeel (peel n)))) := by
  refine Holds.unique ?_ (holds_fold j n (insertBit_hold j (change_hold _ (holds_rep x))))
  refine (holds_fold _ _ (holds_rep x)).congr (.of_forall fun k => ?_)
  rw [fn_eq, fn_eq, foldMany_succ, ← refold_run]
  simp only [← run_seq]
  exact congrArg (fun e => A.foldMany j n (refold j (run e (x.rep k)))) (Equiv.ext fun _ => rfl)

lemma insertBit_reindex {κ : Type} [Finite κ] (j : ℕ) (e : ι ≃ κ) (x : AmbientSpace A t (Bool × ι)) :
    (insertBit j x).reindex e = insertBit j (x.reindex ((Equiv.refl Bool).prodCongr e)) := by
  refine Holds.unique ?_ (insertBit_hold _ (change_hold _ (holds_rep x)))
  refine (change_hold _ (insertBit_hold _ (holds_rep x))).congr (.of_forall fun k => ?_)
  rw [← refold_run, ← run_seq, ← run_seq]
  exact congrArg (fun e => refold j (run e (x.rep k))) (Equiv.ext fun _ => rfl)

lemma insertBit_insertBit {i j : ℕ} (h : i ≤ j) (x : AmbientSpace A t (Bool × Bool × ι)) :
    insertBit i (insertBit j x) = insertBit (j+1) (insertBit i (x.reindex exchange)) := by
  refine Holds.unique ?_ (insertBit_hold _ (insertBit_hold _ (change_hold _ (holds_rep x))))
  refine (insertBit_hold _ (insertBit_hold _ (holds_rep x))).congr (.of_forall fun k => ?_)
  rw [← refold_run, ← refold_run (j := i), refold_refold h]
  simp only [← run_seq]
  exact congrArg (fun e => refold (j+1) (refold i (run e (x.rep k)))) (Equiv.ext fun _ => rfl)

omit [A.Fold]

lemma reindex_id (x : AmbientSpace A t ι) : x.reindex (Equiv.refl _) = x := by
  refine Holds.unique ?_ (holds_rep x)
  exact (change_hold (.refl _) (holds_rep x)).congr
    (.of_forall fun _ => run_id _)

lemma reindex_comp
      {κ ν : Type} [Finite κ] [Finite ν] (e : ι ≃ κ) (d : κ ≃ ν) (x : AmbientSpace A t ι) :
    (x.reindex e).reindex d = x.reindex (e.trans d) := by
  refine Holds.unique ?_ (change_hold (e.trans d) (holds_rep x))
  exact (change_hold d (change_hold e (holds_rep x))).congr
    (.of_forall fun _ => (run_seq ..).symm)

open BundleLabels
section
variable {κ : Type} [Finite κ]

lemma pile_rep (x : AmbientSpace A t ι) :
    Holds (fun k => (radial k).pile (fun _ : κ => x.rep k)) (pile (fun _ => x)) :=
  holds_pile fun _ => holds_rep x
end

lemma blockPow_zero (x : AmbientSpace A t ι) : (blockPow 0 x).reindex vacant = x := by
  refine Holds.unique ?_ (holds_rep x)
  refine (change_hold vacant (pile_rep x)).congr (.of_forall fun k => ?_)
  apply label_injective
  erw [label_run, DigitBand.label_pile, Fintype.prod_unique]
  rfl

lemma blockPow_succ (n : ℕ) (x : AmbientSpace A t ι) :
    (blockPow (n+1) x).reindex (wirePeel (peel n)) = dups (blockPow n x) := by
  refine Holds.unique ?_ (change_hold twin (Tensor.holds_tensor (pile_rep x) (pile_rep x)))
  refine (change_hold _ (pile_rep x)).congr (.of_forall fun k => ?_)
  apply label_injective
  erw [label_run, DigitBand.label_pile, label_run, DigitBand.stitch, label_run, label_pack]
  erw [DigitBand.label_pile (radial k), DigitBand.label_pile (radial k),
    ← (peel n).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  have eq (ω) (b : Bool) (u : StateBlocks n) (j : ι) :
      (changeKeys k (wirePeel (peel n))).symm (id ω) ((peel n).symm (b,u),j) = ω (b,u,j) := by
    have p := (peel n).apply_symm_apply (b,u)
    let f : Bool × StateBlocks n → Word (Region.radius k) := fun v => ω (v.1,v.2,j)
    exact congrArg f p
  simp only [eq]
  rfl

lemma dups_one (x : AmbientSpace A t ι) :
    (dups x).reindex (single.prodCongr (.refl _)) = blockPow 1 x := by
  rw [dups, reindex_comp]
  refine Holds.unique ?_ (pile_rep x)
  refine (change_hold _ (Tensor.holds_tensor (holds_rep x) (holds_rep x))).congr
    (.of_forall fun k => ?_)
  apply label_injective
  erw [label_run, DigitBand.stitch, label_run, label_pack, DigitBand.label_pile,
    ← single.prod_comp, Fintype.prod_bool, mul_comm]
  rfl

lemma reindex_symm {κ : Type} [Finite κ] (e : ι ≃ κ) (x : AmbientSpace A t ι) :
    (x.reindex e).reindex e.symm = x := by
  rw [reindex_comp, Equiv.self_trans_symm, reindex_id]

end

variable [AmbientFacts]

lemma lives_blockPow (n) {x : AmbientSpace A t ι} (hx : x.Lives) : (blockPow n x).Lives := by
  induction n with
  | zero =>
    rw [← reindex_symm vacant (blockPow 0 x), blockPow_zero]
    exact reindex_lives _ hx
  | succ n ih =>
    rw [← reindex_symm (wirePeel (peel n)) (blockPow (n+1) x), blockPow_succ]
    exact reindex_lives _ (reindex_lives _ (tensor_lives ih ih))

lemma dist_weave (n : ℕ) (p : Fin n → ℕ) (x y : AmbientSpace A t (StateBlocks n × ι)) :
    dist (weave n p x) (weave n p y) = dist x y / √2 ^ n := by
  induction n with
  | zero => rw [weave, weave, (isometry_reindex _).dist_eq, pow_zero, div_one]
  | succ n ih =>
    rw [weave, weave, ih, insertBit, insertBit, Blocks.dist_fold, (isometry_reindex _).dist_eq,
      (isometry_reindex _).dist_eq, div_div, pow_one, pow_succ']

variable [FoldBaseFacts]

omit [AmbientFacts] in
lemma late_insertBit {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun j => insertBit j (dups x)) atTop (𝓝 x) := by
  simp only [insertBit, dups_one]
  exact AmbientSpace.tendsto_fold 1 hx

lemma late (n : ℕ) {x : AmbientSpace A t ι} (h : x ∈ ambient A t ι) :
    Tendsto (fun pos => weave n pos (blockPow n x)) atTop (𝓝 x) := by
  induction n with
  | zero =>
    simp only [weave, blockPow_zero]
    exact tendsto_const_nhds
  | succ n ih =>
    have t : Tendsto (Fin.init : (Fin (n+1) → ℕ) → (Fin n → ℕ)) atTop atTop := by
      refine tendsto_atTop.mpr fun p => ?_
      filter_upwards [eventually_ge_atTop (Fin.snoc p 0)] with q h i
      simpa using! h i.castSucc
    have t' : Tendsto (fun p : Fin (n+1) → ℕ => p (Fin.last n)) atTop atTop := by
      refine tendsto_atTop.mpr fun k => ?_
      filter_upwards [eventually_ge_atTop (fun _ : Fin (n+1) => k)] with q h
      exact h _
    refine (ih.comp t).congr_dist ?_
    simp only [Function.comp_apply, weave, blockPow_succ, dist_weave]
    simpa using ((tendsto_const_nhds (x := blockPow n x)).dist
      ((late_insertBit (lives_blockPow n h)).comp t')).div_const (√2 ^ n)

end BitInsertionIdentities

theorem BitInsertionLaws.of_prerequisites [AmbientFacts] [FoldBaseFacts] : BitInsertionLaws where
  fold_zero j x := BitInsertionIdentities.fold_zero j x
  fold_peel j n x := BitInsertionIdentities.fold_peel j n x
  insertBit_reindex j e x := BitInsertionIdentities.insertBit_reindex j e x
  insertBit_insertBit h x := BitInsertionIdentities.insertBit_insertBit h x
  blockPow_zero x := BitInsertionIdentities.blockPow_zero x
  blockPow_succ n x := BitInsertionIdentities.blockPow_succ n x
  reindex_id x := BitInsertionIdentities.reindex_id x
  reindex_comp e d x := BitInsertionIdentities.reindex_comp e d x
  late := BitInsertionIdentities.late

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
