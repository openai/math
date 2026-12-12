module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.TaggedSum
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowAlignment
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowBlocks
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

/-!
# Semantics of small generators
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace Gen

/-- Fits in the span of a tight resource. -/
def Shade (g : Gen X) (a d : ℝ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y) (M : Matrix Y g.portLayout.port ℂ) (h : Surj M),
    (Gen.mk g.portLayout M h).Thread a ∧ Fintype.card Y ≤ d ∧ ContainsRows M g.mat

lemma Thread.shade [Fintype X] {g : Gen X} (t : g.Thread a) : g.Shade a (Fintype.card X) :=
  ⟨X,inferInstance,g.mat,g.surj,t,le_rfl,ContainsRows.refl _⟩

lemma Thread.spun_sigma [Fintype I] [Nonempty I] {X : I → Type}
    [∀ i, Fintype (X i)] (g : ∀ i, Gen (X i)) (t : ∀ i, (g i).Thread a)
    (r : ℝ) (hr : ∀ i, (g i).portLayout.rad ≤ r) :
    (Gen.sigma g).Thread (a + 4*r * Real.log (Fintype.card I)) := by
  have k : (Gen.sigma g).portLayout.rad ≤ r := PortLayout.rad_sigma_le _ hr
  have n := (Gen.sigma g).portLayout.rad_nonneg.trans k
  refine Thread.sigma_of_width g t (by positivity) (fun s h hh =>
    ((Gen.sigma g).portLayout.sceneWidth s h _).mono ?_)
  rw [abs_of_pos hh]
  exact add_le_add (le_far ..) (by linarith)

lemma Small.shade {g : Gen X} {d : ℝ} (h : g.Small a d) : g.Shade a d := by
  induction h with
  | mono _ e f ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t.mono e,c.trans f,q⟩
  | wire y X =>
    rw [wire_pulse]; exact (thread_pulse _).shade
  | pulse => exact (thread_pulse _).shade
  | @void X _ g =>
    let : Fintype X := Fintype.ofIsEmpty
    simpa using (thread_empty g).shade
  | push _ A _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.mul A⟩
  | rows _ f _ ih =>
    obtain ⟨Y,_,M,hm,t,c,q⟩ := ih
    exact ⟨Y,inferInstance,M,hm,t,c,q.rows f⟩
  | prod h k i j =>
    obtain ⟨X,_,M,hm,t,c,q⟩ := i
    obtain ⟨Y,_,N,hn,u,d,p⟩ := j
    refine ⟨X × Y,inferInstance,M ⊗ₖ N,hm.kron hn,t.prod u,?_,q.kron p t.fresh u.fresh⟩
    rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul c d (by positivity) h.size_nonneg
  | @sigma I _ _ X g _ _ _ r hr ih =>
    choose Y f M hm t c q using ih
    let k := fun i => Gen.mk (g i).portLayout (M i) (hm i)
    refine ⟨Sigma Y,inferInstance,(Gen.sigma k).mat,(Gen.sigma k).surj,
      Thread.spun_sigma k t r hr,?_,
      ContainsRows.stack M hm (fun i => (g i).mat) (fun i => (g i).surj) q⟩
    rw [Fintype.card_sigma,Nat.cast_sum]
    exact Finset.sum_le_sum fun i _ => c i

open Spectrum

/-- Selected orthonormal rows on a tight resource. -/
lemma Shade.expand [Fintype X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (k : OrthonormalRows g.mat) :
    ∃ (Z : Type) (_ : Fintype Z) (l : Gen (X ⊕ Z)),
      l.Thread a ∧ Fintype.card (X ⊕ Z) ≤ d ∧ front l = g := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  obtain ⟨Z,_,U,hu,e,_,r⟩ := q.align t.fresh k
  exact ⟨Z,inferInstance,_,t.push hu e, by rwa [e],
    (Gen.mk.injEq ..).mpr ⟨rfl,heq_of_eq r⟩⟩

lemma Shade.stave [Fintype X] [DecidableEq X] {g : Gen X} {d : ℝ}
    (h : g.Shade a d) (s : LogSVD g.mat) :
    (Gen.mk g.portLayout s.right (fresh_iff.mpr s.right_mul).surj).Shade a d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  exact ⟨Y,inferInstance,M,hm,t,c,q.stave s⟩

/-- Align the K row-span and expand X, getting a tight resource. -/
lemma Shade.lift {K : Type} [Fintype K] {g : Gen (K ⊕ X)} {d : ℝ}
    (h : g.Shade a d) :
    ∃ c : Lift g, c.big.Thread a ∧ Fintype.card (K ⊕ c.Z) ≤ d := by
  obtain ⟨Y,_,M,hm,t,c,q⟩ := h
  let s := LogSVD.choose _ (front g).surj
  have k : ContainsRows M (front g).mat := q.rows Sum.inl
  obtain ⟨Z,_,U,hu,e,u,r⟩ := (k.stave s).align t.fresh (fresh_iff.mpr s.right_mul)
  let f : Lift g := {
    Z := Z
    full := U*M
    surj := hu.surj.mul hm
    sub := fun v hv => q v (u v hv)
    rot := s.left * keys s.pitch
    bij := stave_bij s
    top := fun v => by
      change _ *ᵥ ((U*M).submatrix Sum.inl id *ᵥ v) = (front g).mat *ᵥ v
      rw [r,mulVec_mulVec,← s.eq_mul] }
  exact ⟨f,t.push hu e,(show (Fintype.card (K ⊕ Z):ℝ) ≤ d by rwa [e])⟩
