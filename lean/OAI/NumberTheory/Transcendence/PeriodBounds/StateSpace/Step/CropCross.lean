module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

namespace StateCross

variable {B X Y L H M N J K : Type}

/-- Crossed binary splits.

    X       M  N
    Y       J  K
            L  H
-/
def Cross (p : B ≃ X × Y) (q : B ≃ L × H)
    (x : X ≃ M × N) (y : Y ≃ J × K) (l : L ≃ M × J) (h : H ≃ N × K) : Prop :=
  ∀ m n j k, p.symm (x.symm (m,n), y.symm (j,k)) =
    q.symm (l.symm (m,j), h.symm (n,k))

variable {p : B ≃ X × Y} {q : B ≃ L × H}
    {x : X ≃ M × N} {y : Y ≃ J × K} {l : L ≃ M × J} {h : H ≃ N × K}

lemma Cross.symm (e : Cross p q x y l h) : Cross q p l h x y :=
  fun _ _ _ _ => (e _ _ _ _).symm

lemma Cross.comm (e : Cross p q x y l h) (a : M × J) (b : N × K) :
    q (p.symm ((zipChart x y).symm (a,b))) = (l.symm a, h.symm b) :=
  q.eq_symm_apply.mp (e ..)

variable [Digit] {A : Arena}
open BundleLabels

lemma Cross.pack (e : Cross p q x y l h) (m : A M) (n : A N) (j : A J) (k : A K) :
    run p.symm (run x.symm (m ⊠ n) ⊠ run y.symm (j ⊠ k)) =
    run q.symm (run l.symm (m ⊠ j) ⊠ run h.symm (n ⊠ k)) := by
  let a (b : B) := (x (p b).1, y (p b).2)
  have H (b : B) :
      (l (q b).1, h (q b).2) =
        (((a b).1.1, (a b).2.1), ((a b).1.2, (a b).2.2)) := by
    have h := e (a b).1.1 (a b).1.2 (a b).2.1 (a b).2.2
    simp only [a, Prod.mk.eta, Equiv.symm_apply_apply] at h
    rw [q.eq_symm_apply.mp h]
    simp [a]
  apply label_injective
  simp only [label_run, label_pack, Equiv.symm_symm, id_eq]
  rw [mul_mul_mul_comm]
  have H₁ (b) := congrArg Prod.fst (H b)
  have H₂ (b) := congrArg Prod.snd (H b)
  dsimp only at H₁ H₂
  simp only [H₁, H₂, a]

variable [Arena.Facts]

lemma Cross.gradeQ (e : Cross p q x y l h) (a : A X) (b : A Y) :
    Arena.gradeQ q (run p.symm (a ⊠ b)) =
      run l.symm (Arena.gradeQ x a ⊠ Arena.gradeQ y b) := by
  rw [Arena.gradeQ_run _ _ _ _ _ e.comm, Arena.gradeQ_zip]

lemma Cross.gradeK (e : Cross p q x y l h) (a : A X) (b : A Y) :
    Arena.gradeK q (run p.symm (a ⊠ b)) =
      run h.symm (Arena.gradeK x a ⊠ Arena.gradeK y b) := by
  rw [Arena.gradeK_run _ _ _ _ _ e.comm, Arena.gradeK_zip]

end StateCross

namespace StateCross

variable {X Y Z T : Type*}
  [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y]
  [MetricSpace Z] [WSpace Z] [MetricSpace T] [WSpace T]
  {f : X → Y → Z}

lemma wMap_left (h : WMap₂ f) (x : X) : WMap (f x) where
  continuous := h.continuous.comp (continuous_const.prodMk continuous_id)
  map u v H := by simpa using h.map (.const _ x) u v H

lemma wMap_right (h : WMap₂ f) (y : Y) : WMap (fun x => f x y) where
  continuous := h.continuous.comp (continuous_id.prodMk continuous_const)
  map u v H := by simpa using h.map u (.const _ y) v H

lemma wMap_post (h : WMap₂ f) {g : Z → T} (k : WMap g) :
    WMap₂ (fun x y => g (f x y)) where
  continuous := k.continuous.comp h.continuous
  map u v w H := by
    let z : C(Circle, Z) := ⟨_, h.continuous.comp (u.continuous.prodMk v.continuous)⟩
    rw [h.map u v z (fun _ => rfl)]
    exact k.map z w H

end StateCross

namespace DigitBand
variable {ι : Type} [Digit] {A : Arena}
variable {B X Y L H M N J K : DigitBand ι}

lemma crossed (p : B.Parts X Y) (q : B.Parts L H)
    (x : X.Parts M N) (y : Y.Parts J K) (l : L.Parts M J) (h : H.Parts N K) :
    StateCross.Cross p.split q.split x.split y.split l.split h.split := by
  intro m n j k
  apply Labels.xy_injective
  simp only [Parts.join_xy]
  rw [add_add_add_comm]

namespace Parts

variable (p : B.Parts X Y)

lemma length_splice (x : A (Labels X)) (y : A (Labels Y)) :
    A.length (p.splice x y) = A.length x + A.length y := by simp [splice]

include p in
lemma width_eq [Finite ι] : width (Labels B) = width (Labels X) + width (Labels Y) := by
  rw [width_congr p.split, width_prod]

lemma splice_anchor [Finite ι] (t : ℝ) :
    p.splice (A.anchor _ t) (A.anchor _ t) = A.anchor _ t := by
  rw [splice, ← A.anchor_prod, A.run_anchor]

lemma wMap_splice : WMap₂ (p.splice (A := A)) :=
  StateCross.wMap_post PreservesInterpolation.wMap_pack (PreservesInterpolation.wMap_run _)

lemma isometry_left (x : A (Labels X)) :
    Isometry (p.splice x) :=
  Isometry.of_dist_eq fun _ _ => by simp [splice]

lemma isometry_right (y : A (Labels Y)) :
    Isometry (fun x => p.splice x y) :=
  Isometry.of_dist_eq fun _ _ => by simp [splice]

lemma dist_splice (x x' : A (Labels X)) (y y' : A (Labels Y)) :
    dist (p.splice x y) (p.splice x' y') ≤ dist x x' + dist y y' :=
  (dist_triangle _ (p.splice x' y) _).trans (by simp [splice])

lemma q_splice [Arena.Facts] (x : A (Labels X)) (y : A (Labels Y)) :
    Arena.gradeQ p.split (p.splice x y) = x :=
  Arena.gradeQ_pack ..

lemma k_splice [Arena.Facts] (x : A (Labels X)) (y : A (Labels Y)) :
    Arena.gradeK p.split (p.splice x y) = y :=
  Arena.gradeK_pack ..

lemma splice_cut (c : ι → ℤ)
    (x : A (Labels (X.low c))) (x' : A (Labels (X.high c)))
    (y : A (Labels (Y.low c))) (y' : A (Labels (Y.high c))) :
    p.splice ((X.cut c).splice x x') ((Y.cut c).splice y y') =
      (B.cut c).splice ((p.low c).splice x y) ((p.high c).splice x' y') :=
  (crossed p (B.cut c) (X.cut c) (Y.cut c) (p.low c) (p.high c)).pack ..

lemma splice_steps [Finite ι] (t : Therm) (c : ι → ℤ) :
    p.splice (X.steps A t c) (Y.steps A t c) = B.steps A t c := by
  rw [steps, steps, splice_cut, splice_anchor, splice_anchor, steps]

end Parts

/-! Empty ribbons. -/

def Vacant (B : DigitBand ι) : Prop := ∀ i, (B i).len = 0

lemma Vacant.labels (h : Vacant B) : Subsingleton (Labels B) := by
  have (i : ι) := Word.tiny (h i)
  infer_instance

lemma Vacant.states (h : Vacant B) : Subsingleton (A (Labels B)) := by
  have := h.labels
  infer_instance

omit [Digit] in
lemma Parts.vacant_left (p : B.Parts X B) : Vacant X := by
  intro i; have := (p i).1; omega

omit [Digit] in
lemma Parts.vacant_right (p : B.Parts B Y) : Vacant Y := by
  intro i; have := (p i).1; omega

open BundleLabels

lemma Vacant.label_state (h : Vacant B) {Ω : Type} (f : Ω → Labels B)
    (x : A (Labels B)) : label f x = 1 := by
  have := h.labels
  let : Unique (Labels B) := uniqueOfSubsingleton 0
  let e : Unit ≃ Labels B := Equiv.ofUnique ..
  rw [(h.states).allEq x (run e (vac (X := A))), label_run]
  rfl

lemma Parts.splice_left (p : B.Parts B Y) (x : A (Labels B)) (y : A (Labels Y)) :
    p.splice x y = x := by
  have := p.vacant_right.labels
  apply label_injective
  rw [splice, label_run, label_pack, p.vacant_right.label_state, mul_one]
  refine congrArg (label · x) (funext fun b => ?_)
  apply Labels.xy_injective
  simpa [Subsingleton.elim (p.split b).2 0, show (0 : Labels Y).xy = 0 by ext; simp]
    using p.split_xy b

lemma Parts.splice_right (p : B.Parts X B) (x : A (Labels X)) (y : A (Labels B)) :
    p.splice x y = y := by
  have := p.vacant_left.labels
  apply label_injective
  rw [splice, label_run, label_pack, p.vacant_left.label_state, one_mul]
  refine congrArg (label · y) (funext fun b => ?_)
  apply Labels.xy_injective
  simpa [Subsingleton.elim (p.split b).1 0, show (0 : Labels X).xy = 0 by ext; simp]
    using p.split_xy b

variable [Finite ι]

lemma steps_cold (t : Therm) {c : ι → ℤ} (h : Vacant (B.high c)) :
    B.steps A t c = A.anchor _ t.l := by
  rw [steps, h.states.allEq (A.anchor _ t.u) (A.anchor _ t.l), Parts.splice_anchor]

lemma steps_hot (t : Therm) {c : ι → ℤ} (h : Vacant (B.low c)) :
    B.steps A t c = A.anchor _ t.u := by
  rw [steps, h.states.allEq (A.anchor _ t.l) (A.anchor _ t.u), Parts.splice_anchor]

omit [Digit] [Finite ι]
variable {c d : ι → ℤ}

lemma high_full (h : Vacant (B.low c)) : B.high c = B :=
  funext fun i => Region.ext ((Region.len_zero _).mp (h i)).symm rfl

lemma low_full (h : Vacant (B.high c)) : B.low c = B :=
  funext fun i => Region.ext rfl ((Region.len_zero _).mp (h i))

lemma vacant_low (h : c ≤ B.lo) : Vacant (B.low c) := by
  intro i
  rw [Region.len_zero]
  exact (max_eq_left ((min_le_right ..).trans (h i))).symm

lemma vacant_high (h : B.hi ≤ c) : Vacant (B.high c) := by
  intro i
  rw [Region.len_zero]
  simp [min_eq_left (show (B i).hi ≤ c i from h i), (B i).le]

lemma vacant_cuts (h : c ≤ d) (B : DigitBand ι) :
    Vacant ((B.high d).low c) ∧ Vacant ((B.low c).high d) := by
  constructor <;> intro i <;> have : c i ≤ d i := h i
  · simp only [Region.len_zero, low_apply, high_apply, Region.low_lo, Region.low_hi,
      Region.high_lo, Region.high_hi]
    omega
  · simp only [Region.len_zero, high_apply, low_apply, Region.high_lo, Region.high_hi,
      Region.low_lo, Region.low_hi]
    omega

lemma finish_eq {C : DigitBand ι} (h : C ≤ B) :
    C = (B.high C.lo).low C.hi ∧ B.high C.hi = (B.high C.lo).high C.hi := by
  constructor <;> funext i <;>
    rcases h i with ⟨l,u⟩ <;> have := (C i).le
  · ext <;> simp only [low_apply, high_apply, lo, hi] <;> simp <;> omega
  · exact Region.ext (by simp only [high_apply, lo, hi]; simp; omega) rfl

lemma le_tail {C : DigitBand ι} (h : C ≤ B) : C ≤ B.high C.lo := by
  intro i
  exact ⟨max_le (h i).1 (min_le_right ..), (h i).2⟩

end DigitBand

end OAI.NumberTheory.Transcendence.PeriodBounds
