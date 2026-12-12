module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.AmplifiedSubspace
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Charge
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Literal

/-!
# Stage spools from literal sums

Adapts `TensorArrays.Literal` to two scales and exact-cost coloring.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch Circuit ShiftedLattice Filter TensorArrays

variable {ι : Type} [OperatorBounds] {F : Pod ι}
variable {A X : Safe F.C.mood}

omit [OperatorBounds] in
private lemma lit_colors {X Y : Frame ι} {d e : Bulk ι}
    {p : ∀ i, Tablet (X i)} {q : ∀ i, Tablet (Y i)}
    (tp : TensorArrays.Tray F.C.mood d X p) (tq : TensorArrays.Tray F.C.mood e Y q)
    {M : Mats Y X}
    (h : ∀ i, (p i).Colored (q i) (M i) F.C.fire 1) :
    tp.scroll.Lit tq.scroll M := by
  refine ⟨_, fuel_mild tp.scroll.rad tq.scroll.rad
    ((tq.clay.number.mul tp.clay.number).of_le
      (fun _ => Nat.mul_le_mul (le_max_right ..) (le_max_right ..))),
    .of_forall (fun i => ?_)⟩
  obtain ⟨E,e,f⟩ := (h i).realize (p i).clay.std (q i).clay.std
  exact ⟨_,e.low (F.C.t_pos i),f⟩

omit [OperatorBounds] in
public lemma lace_colors
    {p : ∀ i, A i → Tablet (X i)} {q : ∀ i, Tablet ((A ◇ X) i)}
    (tp : ∀ j : Index A.toReg, TensorArrays.Tray F.C.mood X.bulk X (fun i => p i (j i)))
    (tq : TensorArrays.Tray F.C.mood (A ◇ X).bulk (A ◇ X).toFrame q)
    (pinning : ∀ i k, (p i k).Colored (q i) (pin _ k) F.C.fire 1)
    (reading : ∀ i k, (q i).Colored (p i k) (eye _ k) F.C.fire 1) :
    Laced (W := F.W) A X
      (fun j => (tp j).scroll.arch F.s F.p) (tq.scroll.arch F.s F.p) where
  curtain := ⟨fun i k => (p i k).pp, fun _ _ => rfl⟩
  fromEye j := lit_colors (F := F) (M := fun i => eye _ (j i)) tq (tp j)
    (fun i => reading i (j i))
  viaPin j := lit_colors (F := F) (M := fun i => pin _ (j i)) (tp j) tq
    (fun i => pinning i (j i))

/-- Existence of the expected direct sum; hypothesis on columns:
uniformly bounded distances to O (alternatively, membership of
array in component). -/
public lemma stage_of_colors
    {p : ∀ i, A i → Tablet (X i)} {q : ∀ i, Tablet ((A ◇ X) i)}
    (tp : ∀ j : Index A.toReg, TensorArrays.Tray F.C.mood X.bulk X (fun i => p i (j i)))
    (tq : TensorArrays.Tray F.C.mood (A ◇ X).bulk (A ◇ X).toFrame q)
    (hp : ∀ i k, (p i k).clay.Thin) (hq : ∀ i, (q i).clay.Thin)
    (pinning : ∀ i k, (p i k).Colored (q i) (pin _ k) F.C.fire 1)
    (reading : ∀ i k, (q i).Colored (p i k) (eye _ k) F.C.fire 1)
    {x : Index A.toReg → Hall F.C X}
    (hx : ∀ j, (tp j).lat F.C = (x j).val)
    (hM : (∃ M, ∀ j, dist (hallO _ _) (x j) ≤ M) ∨
      ∃ y : Hall F.C (A ◇ X), tq.lat F.C = y.val)
    (hc : Cheap F.W.toPace A) :
    ∃ y : Hall F.C (A ◇ X), tq.lat F.C = y.val ∧ StageSpool A x y := by
  let u : Index A.toReg → Sample F.W X :=
    fun j => (tp j).scroll.arch F.s F.p
  let v : Sample F.W (A ◇ X).toReg := tq.scroll.arch F.s F.p
  have k : Laced (W := F.W) A X u v := lace_colors tp tq pinning reading
  let col j := (x j).toCell
  have hu (j) : (u j).lat = (col j).val := hx j
  suffices ex : ∃ y : Hall F.C (A ◇ X), tq.lat F.C = y.val by
    obtain ⟨y,h⟩ := ex
    exact ⟨y,h,_,_,k,
      fun j => ⟨ClosureTheory.arch_rep ((tp j).good fun i => hp i _) _ _,hu j⟩,
      ClosureTheory.arch_rep (tq.good hq) _ _,h⟩
  refine hM.elim (fun ⟨M,hM⟩ => ?_) id
  have hm (j) : dist (cellO _ _) (col j) ≤ M := by
    unfold col
    rw [← Zone.toCell_hallO (s := F.s) (p := F.p) (A := X), Zone.dist_toCell]
    exact hM j
  let y : Hall F.C (A ◇ X) :=
    ⟨⟨tq.lat F.C, array_member (x := col) k hc hu hm⟩, subset_closure ((tq.good hq).lat F.C)⟩
  exact ⟨y,rfl⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
