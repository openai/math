module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactJourney
public import OAI.NumberTheory.Transcendence.Groups.RSys.Rect

/-!
# Traveling periods

Period compatibility implies monodromy compatibility and differential compatibility.
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open Curves RH Groups

variable {B : L.Base} {l m n : Type}

namespace RH.HasD

lemma rect [Fintype m] [Fintype n] {X X' : Route B → Matrix l m ℂ}
    {Y Y' : Route B → Matrix m n ℂ} (h : HasD X X') (k : HasD Y Y') :
    HasD (fun r => X r * Y r) (fun r => X' r * Y r + X r * Y' r) := by
  refine matrix.mpr fun i j r => ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum (A := fun a z => X (r.near z) i a * Y (r.near z) a j)
    (fun a _ => ?_)
  have d := (matrix.mp h i a r).mul (matrix.mp k a j r)
  rwa [Route.near_self] at d

lemma constantMx [Fintype n] (C : Matrix m n ℂ) :
    HasD (B := B) (fun _ => C) (fun _ => 0) :=
  matrix.mpr fun _ _ _ => hasDerivAt_const _ _

lemma replace {E : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
    [ContinuousSMul ℂ E]
    {X X' Y Y' : Route B → E} (h : HasD X X')
    (e : ∀ r, X r = Y r) (e' : ∀ r, X' r = Y' r) : HasD Y Y' := by
  rwa [← funext e, ← funext e']

lemma rect_left [Fintype m] [Fintype n] {Y Y' : Route B → Matrix m n ℂ}
    (k : HasD Y Y') (C : Matrix l m ℂ) :
    HasD (fun r => C * Y r) (fun r => C * Y' r) :=
  ((constantMx C).rect k).replace (fun _ => rfl)
    (fun _ => by rw [Matrix.zero_mul, zero_add])

lemma rect_right [Fintype m] [Fintype n] {X X' : Route B → Matrix l m ℂ}
    (h : HasD X X') (C : Matrix m n ℂ) :
    HasD (fun r => X r * C) (fun r => X' r * C) :=
  (h.rect (constantMx C)).replace (fun _ => rfl)
    (fun _ => by rw [Matrix.mul_zero, add_zero])

end RH.HasD

namespace Trellis

variable [DecidableEq l] [Fintype l] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]
  {I : Journey B l} {J : Journey B m} {K : Journey B n}
  {N : Potential B m} {M : Potential B n}

namespace Journey

theorem Travels.loopRep (h : J.Travels) : J.LoopRep := by
  let r := Route.base (B := B)
  have i := Matrix.map_injective (m := m) (n := m)
    (FaithfulSMul.algebraMap_injective ℤ ℂ)
  have hr : J.mon (.refl _) = 1 := by
    apply i
    dsimp only
    apply mat_cancel_left (minj_gl (J.P r))
    rw [← h, Matrix.map_one _ (map_zero _) (map_one _),
      Matrix.mul_one, pre, Path.Homotopic.Quotient.refl_trans]
  have ht (p q : B.Loop) : J.mon (p.trans q) = J.mon q * J.mon p := by
    apply i
    dsimp only
    apply mat_cancel_left (minj_gl (J.P r))
    rw [← h, Matrix.map_mul, ← Matrix.mul_assoc, ← h, ← h]
    rw [pre, Path.Homotopic.Quotient.trans_assoc]
    rfl
  refine ⟨fun p => ⟨⟨_, J.mon p.symm, ?_, ?_⟩, rfl⟩, hr, ht⟩
  all_goals rw [← ht]; simp [hr]

theorem Runs.hasD (h : J.Runs N) :
    HasD (fun r => (J.P r).val) (fun r => -(N r * (J.P r).val)) := h

theorem Runs.inv (h : J.Runs N) :
    HasD (fun r => (J.P r)⁻¹.val) (fun r => (J.P r)⁻¹.val * N r) := by
  intro r
  have k := deriv_GL_inv_of_ode (fun w => J.P (r.near w))
    (a := r.z) (M := N r) (by rw [r.near_self]; exact h r)
  rwa [r.near_self] at k

end Journey

namespace Strand

def comp (f : Strand B m n) (g : Strand B l m) : Strand B l n :=
  ⟨f.b * g.b, f.d * g.d⟩

variable {f : Strand B m n}

theorem Connects.comp {g : Strand B l m} (hf : f.Connects J K)
    (hg : g.Connects I J) : (f.comp g).Connects I K := by
  intro r
  simp only [Strand.comp, Matrix.map_mul]
  rw [← Matrix.mul_assoc, hf, Matrix.mul_assoc, hg, Matrix.mul_assoc]

theorem Connects.mon (hf : f.Connects J K) (hJ : J.Travels) (hK : K.Travels) (p) :
    K.mon p * f.b = f.b * J.mon p := by
  let r := Route.base (B := B)
  apply Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)
  dsimp only
  apply mat_cancel_left (minj_gl (K.P r))
  rw [Matrix.map_mul, Matrix.map_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← hK, hf, hf, Matrix.mul_assoc, ← hJ]
  rfl

theorem Connects.horizontal (hf : f.Connects J K) (hJ : J.Runs N) (hK : K.Runs M) :
    Horizontal N M f.d := by
  refine ((hK.hasD.rect_right (f.b.map (algebraMap ℤ ℂ))).rect hJ.inv).replace
    (fun r => gl_mul_inv_eq.mpr (hf r)) (fun r => ?_)
  rw [Matrix.neg_mul, Matrix.mul_assoc, hf, Matrix.neg_mul,
    Matrix.mul_assoc, gl_mul_inv_cancel_right,
    Matrix.mul_assoc, gl_mul_inv_cancel_left, neg_add_eq_sub]

end Strand

omit [DecidableEq m] [DecidableEq n] in
theorem Horizontal.hasD {T : Matrix n m B.line.R} (h : Horizontal N M T) :
    HasD (fun r => T.map r.evR) (fun r => T.map r.evR * N r - M r * T.map r.evR) := h

namespace Journey

def gauge (J : Journey B m) (T : GL m B.line.R) : Journey B m where
  mon := J.mon
  P r := GeneralLinearGroup.map r.evR T * J.P r

theorem gauge_connects (T : GL m B.line.R) :
    Strand.Connects ⟨1, T.val⟩ J (J.gauge T) := by
  intro r
  dsimp only
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  rfl

theorem Travels.gauge (h : J.Travels) (T : GL m B.line.R) :
    (J.gauge T).Travels := by
  intro p r
  change T.val.map r.evR * (J.P (pre p r)).val = _ * _ * _
  rw [h, ← Matrix.mul_assoc]
  rfl

theorem Runs.gauge {M : Potential B m} (h : J.Runs N) {T : GL m B.line.R}
    (ht : Horizontal N M T.val) : (J.gauge T).Runs M := by
  refine (ht.hasD.rect h.hasD).replace (fun _ => rfl) (fun r => ?_)
  rw [Matrix.sub_mul, Matrix.mul_neg, ← Matrix.mul_assoc, ← sub_eq_add_neg,
    sub_right_comm, sub_self, zero_sub, Matrix.mul_assoc]
  rfl

open scoped Matrix.Norms.Operator in
theorem Runs.charts {N : Matrix m m ℚ[X]} (h : J.Runs (finiteConn B N)) :
    J.Charts N := by
  intro r
  obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp (isOpen_U _) _ r.x.prop
  have hc := convex_ball r.z d
  refine ⟨d, hd, hs, fun y => J.P (r.near y), ?_, ?_⟩
  · intro y hy
    have e : (r.near y).z = y := coe_toU (hs hy)
    have t := h (r.near y)
    dsimp only [finiteConn, Route.conn] at t
    rw [e] at t
    refine t.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.eventually_mem hy] with z hz
    have eq : (r.near y).near z = r.near z := by
      simp only [Route.near]
      rw [Path.Homotopic.Quotient.trans_assoc,
        direct_trans hc hs (Metric.mem_ball_self hd)
          (by rwa [coe_toU (hs hy)]) (by rwa [coe_toU (hs hz)])]
    rw [eq]
  · intro x p hp
    simp only [eq_direct hc hs hp, Route.near]
    rw [toU_coe x]

end Journey

end Trellis
end OAI.NumberTheory.Transcendence.MumfordTate.M
