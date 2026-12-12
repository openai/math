module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Algebra of subpower growth

Subpower quantities form a ring. This also controls entries of products,
determinants and adjugates of matrices of such quantities.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale

open Filter Matrix Schanuel.MovingFlags

variable {Ω : Type} {s : ApproximationScale Ω} {A I J L : Type*} {x y : Ω → A}

lemma Subpower.congr [Norm A] (hx : s.Subpower x) (h : x =ᶠ[s.u] y) : s.Subpower y :=
  hx.mono (h.mono fun _ e => le_of_eq (congrArg _ e.symm))

section

variable [SeminormedAddCommGroup A]

lemma Subpower.neg (hx : s.Subpower x) : s.Subpower (fun n => -x n) :=
  LogScale.Good.neg hx

lemma Subpower.add (hx : s.Subpower x) (hy : s.Subpower y) : s.Subpower (fun n => x n + y n) :=
  LogScale.Good.add hx hy

lemma Subpower.sub (hx : s.Subpower x) (hy : s.Subpower y) : s.Subpower (fun n => x n - y n) :=
  LogScale.Good.sub hx hy

lemma subpower_sum (s : ApproximationScale Ω) {t : Finset I} {f : Ω → I → A}
    (h : ∀ i ∈ t, s.Subpower fun n => f n i) : s.Subpower (fun n => ∑ i ∈ t, f n i) := by
  rw [← show ∑ i ∈ t, (fun n => f n i) = fun n => ∑ i ∈ t, f n i from
    funext fun n => Finset.sum_apply ..]
  exact Finset.sum_induction _ _ (fun _ _ a b => a.add b) (s.subpower_const 0) h

end

section

variable [SeminormedRing A]

lemma Subpower.mul (hx : s.Subpower x) (hy : s.Subpower y) : s.Subpower (fun n => x n * y n) :=
  LogScale.Good.mul hx hy

def subpowerRing (s : ApproximationScale Ω) : Subring (Ω → A) :=
  s.growthScale.log.subRing.comap (Germ.coeRingHom _)

lemma mem_subpowerRing : x ∈ s.subpowerRing ↔ s.Subpower x := Iff.rfl

lemma Subpower.pow (hx : s.Subpower x) (m : ℕ) : s.Subpower (fun n => x n ^ m) :=
  show x ^ m ∈ s.subpowerRing from (s.subpowerRing (A := A)).pow_mem (mem_subpowerRing.mpr hx) m

lemma subpower_matrix_mul (s : ApproximationScale Ω) [Fintype J] {X : Ω → Matrix I J A} {Y : Ω → Matrix J L A}
    (hx : ∀ i j, s.Subpower fun n => X n i j) (hy : ∀ i j, s.Subpower fun n => Y n i j)
    (i : I) (j : L) : s.Subpower (fun n => (X n * Y n) i j) := by
  simp only [mul_apply]
  exact s.subpower_sum (fun k _ => (hx i k).mul (hy k j))

end

variable [SeminormedCommRing A] (s : ApproximationScale Ω)

lemma subpower_prod {t : Finset I} {f : Ω → I → A}
    (h : ∀ i ∈ t, s.Subpower fun n => f n i) : s.Subpower (fun n => ∏ i ∈ t, f n i) := by
  rw [← show ∏ i ∈ t, (fun n => f n i) = fun n => ∏ i ∈ t, f n i from
    funext fun n => Finset.prod_apply ..]
  exact mem_subpowerRing.mp ((s.subpowerRing (A := A)).prod_mem (fun i hi => mem_subpowerRing.mpr (h i hi)))

variable [Fintype I] [DecidableEq I] {X : Ω → Matrix I I A}

lemma subpower_det (hx : ∀ i j, s.Subpower fun n => X n i j) :
    s.Subpower (fun n => (X n).det) := by
  let R := s.subpowerRing (A := A)
  let M : Matrix I I R := of fun i j => ⟨_, hx i j⟩
  have h : s.Subpower (M.det : Ω → A) := M.det.property
  exact h.congr (.of_forall fun n => ((Pi.evalRingHom _ n).comp R.subtype).map_det M)

lemma subpower_adjugate (hx : ∀ i j, s.Subpower fun n => X n i j) (i j : I) :
    s.Subpower (fun n => (X n).adjugate i j) := by
  let R := s.subpowerRing (A := A)
  let M : Matrix I I R := of fun i j => ⟨_, hx i j⟩
  have h : s.Subpower (M.adjugate i j : Ω → A) := (M.adjugate i j).property
  exact h.congr (.of_forall fun n => congrArg (· i j)
    (((Pi.evalRingHom _ n).comp R.subtype).map_adjugate M))

end OAI.NumberTheory.Transcendence.IteratedPeriods.ApproximationScale
