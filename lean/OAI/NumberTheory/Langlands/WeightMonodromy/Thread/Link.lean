module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Send
public import OAI.NumberTheory.Langlands.Tensor.Price.WeakFork
import OAI.NumberTheory.Langlands.Tensor.Tariff.Charge

/-! # Endpoint witness across a matrix -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

open Matrix Kronecker Classical

variable {K I J L P : Type} [Field K] [Fintype I]

/-- A witness on one end. -/
def Link (p : Price Space K) (s : Finset Space) (x : Sheet Space (I → K)) (M : Matrix J I K)
    (y : Sheet Space (J → K)) (fee : ℝ) : Prop :=
  p.Weak s (send M x) y fee

namespace Link

variable {p : Price Space K} {s : Finset Space} {x : Sheet Space (I → K)}
    {y : Sheet Space (J → K)} {M : Matrix J I K} {c d : ℝ}

theorem exact_of (e : send M x = y) : Link p s x M y 0 := by
  subst y; exact Price.Weak.refl _

theorem weak (h : Link p s x M y c) : p.Weak s (send M x) y c := h

theorem mono (h : Link p s x M y c) (e : c ≤ d) : Link p s x M y d := h.weak.mono e

theorem shift (h : Link p s x M y c) (t : ℝ) : Link p s (x.shift t) M (y.shift t) c := by
  rw [Link,send_shift]; exact h.weak.shift t

theorem one [DecidableEq I] {y : Sheet Space (I → K)} (h : p.Weak s x y c) :
    Link p s x 1 y c := by rwa [Link,send_one]

theorem tensor_left [Fintype L] [DecidableEq L] (h : Link p s x M y c)
    {z : Sheet Space (L → K)} (hz : z.support ⊆ s) :
    Link p s (outer x z) (M ⊗ₖ 1) (outer y z) c := by
  rw [Link,send_outer,send_one]
  exact h.weak.zip hz (fun w => {
    toFun := (vprod · w)
    map_add' := by intros; funext; exact add_mul ..
    map_smul' := by intros; funext; exact mul_assoc ..
  })

theorem tensor_right [Fintype L] [DecidableEq L] (h : Link p s x M y c)
    {z : Sheet Space (L → K)} (hz : z.support ⊆ s) :
    Link p s (outer z x) (1 ⊗ₖ M) (outer z y) c := by
  rw [Link,send_outer,send_one,outer,Sheet.zipWith_comm,outer,Sheet.zipWith_comm z]
  exact h.weak.zip hz (fun v => {
    toFun := vprod v
    map_add' := by intros; funext; exact mul_add ..
    map_smul' := by intros; funext; exact mul_left_comm ..
  })

theorem sum_left [Fintype L] [DecidableEq L] (h : Link p s x M y c) (hs : s.Nonempty)
    {z : Sheet Space (L → K)} (hz : z.support ⊆ s) :
    Link p s (forkSum s x z) (.fromBlocks M 0 0 1) (forkSum s y z) c := by
  rw [Link,send_forkSum,send_one]
  exact (h.weak.map {
    toFun v := Sum.elim v 0
    map_add' := by intros; funext i; cases i <;> simp
    map_smul' := by intros; funext i; cases i <;> simp
  }).fork hs (by simpa)

theorem sum_right [Fintype L] [DecidableEq L] (h : Link p s x M y c) (hs : s.Nonempty)
    (hx : x.support ⊆ s) (hy : y.support ⊆ s)
    {z : Sheet Space (L → K)} (hz : z.support ⊆ s) :
    Link p s (forkSum s z x) (.fromBlocks 1 0 0 M) (forkSum s z y) c := by
  rw [Link,send_forkSum,send_one,forkSum,forkSum]
  have t : (z.map fun v => Sum.elim v (0 : J → K)).support ⊆ s := by simpa
  rw [Sheet.fork_comm hs t (by simpa [support_send] using hx),Sheet.fork_comm hs t (by simpa)]
  exact (h.weak.map {
    toFun v := Sum.elim (0 : L → K) v
    map_add' := by intros; funext i; cases i <;> simp
    map_smul' := by intros; funext i; cases i <;> simp
  }).fork hs t

variable [Fintype J]

theorem cost (h : Link p s x M y c) (r : ℝ) (z : Sheet Space (J → K)) :
    p.cost (connect r (send M x) z) ≤ p.cost (connect r y z) + c :=
  h.weak.read _ fun v => {
    toFun := (dotProduct · v)
    map_add' := by simp
    map_smul' := by simp
  }

section

variable [SheetAPI] {τ} (hp : p.Law τ) (hz : τ.side = 0)
include hp hz

theorem origin (hs : (0 : Space) ∈ s) (hM : ∀ j i, τ.abs (M j i) ≤ 1) :
    Link p s (label 0 id) M (label 0 id) 0 := by
  rw [Link,send,label,Sheet.map_mk,label]
  refine hp.weak_single hz hs _ _ Mᵀ (fun i j => hM _ _) ?_
  intro i
  funext j
  simp [mulVec,dotProduct,Finset.sum_apply,eq_comm]

variable (hs : s.Nonempty) (hx : x.support ⊆ s) (hy : y.support ⊆ s)
include hs hx

theorem diag :
    Link p s x (splitCol K I) (forkSum s x x) 0 := by
  rw [Link,send]
  have e : (splitCol K I).mulVec = fun v => Sum.elim v (0 : I → K) + Sum.elim (0 : I → K) v := by
    funext v
    rw [splitCol,add_mulVec]
    funext j; cases j <;> simp [mulVec,dotProduct,wire_apply]
  rw [e]
  exact hp.weak_fork_add hz hs hx _ _

theorem codiag :
    Link p s (forkSum s x x) (splitCol K I)ᵀ x (p.width τ s * Real.log 2) := by
  rw [Link,send,forkSum,Sheet.map_fork,Sheet.map_map,Sheet.map_map]
  simp only [splitCol,transpose_add,add_mulVec,mulVec_wire_T]
  change p.Weak s (.fork s (x.map fun v => v+0) (x.map fun v => 0+v)) _ _
  simpa only [add_zero, zero_add, show (fun v : I → K => v) = id from rfl, Sheet.map_id] using
    hp.weak_fork_copy hz hs hx

include hy

omit [Fintype J] in
theorem inl :
    Link p s x (wire K Sum.inl) (forkSum s x y) 0 := by
  rw [Link,send_inl]
  exact hp.weak_fork hz hs (by simpa) (by simpa)

omit [Fintype I] in
theorem inr :
    Link p s y (wire K Sum.inr) (forkSum s x y) 0 := by
  rw [Link,send_inr,forkSum, Sheet.fork_comm hs (by simpa) (by simpa)]
  exact hp.weak_fork hz hs (by simpa) (by simpa)

omit hz in
theorem fst :
    Link p s (forkSum s x y) (wire K Sum.inl)ᵀ x 0 := by
  rw [Link,send,forkSum,Sheet.map_fork,Sheet.map_map,Sheet.map_map]
  simp only [mulVec_wire_T]
  change p.Weak s (.fork s (x.map id) (y.map fun _ => 0)) x 0
  rw [Sheet.map_id]
  exact (hp.weak_fork_zero hs hx (by simpa) (by simp)).2

omit hz in
theorem snd :
    Link p s (forkSum s x y) (wire K Sum.inr)ᵀ y 0 := by
  rw [Link,send,forkSum,Sheet.map_fork,Sheet.map_map,Sheet.map_map]
  simp only [mulVec_wire_T]
  change p.Weak s (.fork s (x.map fun _ => 0) (y.map id)) y 0
  rw [Sheet.map_id, Sheet.fork_comm hs (by simpa) hy]
  exact (hp.weak_fork_zero hs hy (by simpa) (by simp)).2

end
end Link

namespace Thermal

variable (T : Thermal K)

theorem integral_over (i : Index) (w : T.Sample i) {X Y : Wires} (f : Mor X Y) (y x) :
    (T.τ i w).abs (f.wireOver K i.n y x) ≤ 1 := by
  rw [Tariff.abs_eq_abv,Mor.wireOver,Matrix.map_apply,Int.coe_castRingHom]
  have na := (T.τ i w).isNonarchimedean (T.side i w)
  have : IsNonarchimedean (T.τ i w).abv := by
    intro x y; simpa only [Tariff.abs_eq_abv] using na x y
  apply this.apply_intCast_le_one <;> simp

end Thermal
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
