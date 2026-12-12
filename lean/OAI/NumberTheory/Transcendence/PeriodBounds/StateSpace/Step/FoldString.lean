module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Fold

/-!
# Refolding a block

Includes copies identities adapted from CuspComparison.Stack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

namespace StateBlocks
variable {X : Type}

lemma card (n : ℕ) : Nat.card (StateBlocks n) = 2 ^ n := by
  simp [StateBlocks, Nat.card_eq_fintype_card]

lemma sqrt_card (n : ℕ) : √(Nat.card (StateBlocks n)) = √2 ^ n := by
  refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
  rw [card, pow_right_comm, Real.sq_sqrt (by norm_num)]
  simp

def pairAdd [AddCommGroup X] (n : ℕ) :
    (StateBlocks (n+1) → X) ≃+ ((StateBlocks n → X) × (StateBlocks n → X)) :=
  { peelPair n with map_add' := fun _ _ => rfl }

def zeroAdd [AddCommGroup X] : (StateBlocks 0 → X) ≃+ X :=
  { peelZero with map_add' := fun _ _ => rfl }

end StateBlocks

open StateBlocks

namespace Arena

variable [Digit] {X Y : Type} {A : Arena}

lemma pose_apply (e : X ≃ Y) (a : A X) : A.pose e a = run e a := rfl

variable [A.Fold] (j n : ℕ)

lemma foldMany_zero (x : A (StateBlocks 0 → X)) :
    A.foldMany j 0 x = run peelZero x := by rw [foldMany]; rfl

lemma foldMany_succ (x : A (StateBlocks (n+1) → X)) :
    A.foldMany j (n+1) x = A.foldMany j n (refold j (run (peelPair n) x)) := by
  rw [foldMany]; rfl

lemma dist_foldMany (x y : A (StateBlocks n → X)) :
    dist (A.foldMany j n x) (A.foldMany j n y) = dist x y / √2 ^ n := by
  induction n with
  | zero => simp [foldMany_zero]
  | succ n ih => rw [foldMany_succ, foldMany_succ, ih, dist_refold, dist_run, div_div,
      pow_succ']

lemma wMap_foldMany : WMap (A.foldMany (X := X) j n) := by
  induction n with
  | zero => rw [foldMany]; exact PreservesInterpolation.wMap_run _
  | succ n ih =>
    rw [foldMany]
    exact ih.comp ((wMap_refold _).comp (PreservesInterpolation.wMap_run _))

lemma length_foldMany (x : A (StateBlocks n → X)) :
    A.length (A.foldMany j n x) = A.length x / 2 ^ n := by
  induction n with
  | zero => simp [foldMany_zero]
  | succ n ih =>
    rw [foldMany_succ, ih, length_refold, length_run, div_div, pow_succ']

lemma foldMany_anchor [Alphabet X] (s : ℝ) :
    A.foldMany j n (A.anchor _ s) = A.anchor X s := by
  induction n with
  | zero => rw [foldMany_zero, run_anchor]
  | succ n ih => rw [foldMany_succ, run_anchor, refold_anchor, ih]

omit [A.Fold] in
lemma fold_caps_run [Facts] [AddCommGroup X] [AddCommGroup Y]
    (e : X ≃+ Y) (x : A X) (l u : ℝ) : Caps l u (run e.toEquiv x) ↔ Caps l u x := by
  refine ⟨fun h => ?_, fun h => h.run _⟩
  rw [← run_inv e.toEquiv x]
  exact h.run e.symm

lemma caps_refold [AddCommGroup X] (x : A (X × X)) (l u : ℝ) :
    Caps l u (refold j x) ↔ Caps l u x :=
  ⟨fun h => ⟨h.1, (lower_refold ..).mp h.2, (upper_refold ..).mp h.3⟩,
   fun h => ⟨h.1, (lower_refold ..).mpr h.2, (upper_refold ..).mpr h.3⟩⟩

lemma caps_foldMany [Facts] [AddCommGroup X] (x : A (StateBlocks n → X)) (l u : ℝ) :
    Caps l u (A.foldMany j n x) ↔ Caps l u x := by
  induction n with
  | zero => rw [foldMany_zero]; exact fold_caps_run zeroAdd x l u
  | succ n ih =>
    rw [foldMany_succ, ih, caps_refold]; exact fold_caps_run (pairAdd n) x l u

def repeated (n : ℕ) (e : X ≃ Y) : (StateBlocks n → X) ≃ (StateBlocks n → Y) :=
  Equiv.piCongrRight fun _ => e

lemma foldMany_run (e : X ≃ Y) (x : A (StateBlocks n → X)) :
    A.foldMany j n (run (repeated n e) x) = run e (A.foldMany j n x) := by
  induction n with
  | zero =>
    rw [foldMany_zero, foldMany_zero, ← run_seq, ← run_seq]; rfl
  | succ n ih =>
    rw [foldMany_succ, foldMany_succ, ← ih, ← refold_run, ← run_seq, ← run_seq]
    refine congrArg (fun d => A.foldMany j n (refold j (run d x))) ?_
    exact Equiv.ext fun _ => rfl

def zipCopies (n : ℕ) :
    ((StateBlocks n → X) × (StateBlocks n → Y)) ≃ (StateBlocks n → X × Y) :=
  (Equiv.arrowProdEquivProdArrow (StateBlocks n) _ _).symm

lemma foldMany_pack (x : A (StateBlocks n → X)) (y : A (StateBlocks n → Y)) :
    A.foldMany j n (run (zipCopies n) (x ⊠ y)) = A.foldMany j n x ⊠ A.foldMany j n y := by
  induction n with
  | zero =>
    rw [foldMany_zero, foldMany_zero, foldMany_zero, ← run_seq, ← run_par]; rfl
  | succ n ih =>
    rw [foldMany_succ, foldMany_succ, foldMany_succ, ← ih, ← refold_pack, ← refold_run,
      ← run_par]
    simp only [← run_seq]
    refine congrArg (fun e => A.foldMany j n (refold j (run e (x ⊠ y)))) ?_
    exact Equiv.ext fun _ => rfl

def clones (n : ℕ) (x : A X) : A (StateBlocks n → X) := packPi fun _ => x

open BundleLabels

omit [A.Fold] in
lemma peelZero_clones (x : A X) :
    run peelZero (clones 0 x) = x := by
  apply label_injective
  rw [label_run, clones, label_packPi, Fintype.prod_unique]; rfl

omit [A.Fold] in
lemma peelPair_clones (x : A X) :
    run (peelPair n) (clones (n+1) x) = clones n x ⊠ clones n x := by
  suffices clones (n+1) x = run (peelPair n).symm (clones n x ⊠ clones n x) by
    rw [this]
    exact run_inv (X := A.S) (peelPair n).symm (clones n x ⊠ clones n x)
  apply label_injective
  unfold clones
  rw [label_run, label_pack, label_packPi, label_packPi, label_packPi,
    ← (peel n).symm.prod_comp, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm]
  rfl

lemma tendsto_foldMany_clones (x : A X) :
    Tendsto (fun j => A.foldMany j n (clones n x)) atTop (𝓝 x) := by
  induction n with
  | zero => simpa only [foldMany_zero, peelZero_clones] using tendsto_const_nhds
  | succ n ih =>
    refine ih.congr_dist ?_
    simp only [foldMany_succ, peelPair_clones, dist_foldMany]
    simpa using! ((tendsto_const_nhds (x := clones n x)).dist (tendsto_refold (clones n x))).div_const (√2 ^ n)

end Arena
end OAI.NumberTheory.Transcendence.PeriodBounds
