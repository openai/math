module
public import OAI.NumberTheory.RankCircuits.Pas.Axis.Matrix
public import OAI.NumberTheory.RankCircuits.Pas.Mahler.Compression

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Port
open Matrix

variable {S A B R : Type*}

lemma vary_sub_vary [Zero R] (x : Port S A) (y : Port A B)
    (N : A → Matrix B B R) :
    (x.sub y).vary (fun s => N (x.get s)) = x.infM (y.vary N) := by
  classical
  ext s t
  simp [vary, infM, sub_fiber, sub_get, ite_and]

lemma infM_icast [Ring R] (x : Port S A) (M : Matrix A A ℤ) :
    icast R (x.infM M) = x.infM (icast R M) :=
  (x.vary_map (fun _ => M) (Int.cast (R := R)) Int.cast_zero).symm

lemma infM_zsmul [AddCommGroup R] (x : Port S A) (M : Matrix A A R) (z : ℤ) :
    z • x.infM M = x.infM (z • M) :=
  (x.vary_map (fun _ => M) (z • ·) (smul_zero z)).symm

variable {m : ℕ}

def half (m : ℕ) : Port (Fin (2*m)) (Fin m) :=
  (full (twinEquiv m).symm).sub snd

def coin (m : ℕ) : Port (Fin (2*m)) Bool :=
  (full (twinEquiv m).symm).sub fst

lemma coin_orth_half (m : ℕ) : (coin m).Orth (half m) :=
  fst_orth_snd.inside _

lemma half_fst [Zero R] (N : Bool → Matrix (Fin m) (Fin m) R) (i j : Fin m) :
    (half m).vary (fun a => N ((coin m).get a)) (fstRow i) (fstRow j) =
      N false i j := by
  simp [vary, Fiber, half,coin,fstRow,sub_get,sub_put,full,snd,fst]

variable [Fintype S] [DecidableEq S] [Ring R]

/-- Twisted shift defect on a port. -/
def portDefect (x : Port S (Fin m)) (L M : ℤ → R) (t : S → ℤ) :
    Matrix S S R :=
  let E := icast R (x.vary (fun s => shiftM m (t s)))
  diagonal (fun s => M (x.get s + t s)) * E * diagonal (fun s => L (x.get s)) - E

lemma portDefect_vary (x : Port S (Fin m)) (L M : ℤ → R) (t : S → ℤ) :
    portDefect x L M t = x.vary (fun s => twistDefect m L M (t s)) := by
  ext s u
  by_cases h : x.Fiber s u <;>
    simp [portDefect,icast_apply,vary,h,twistDefect]

universe u

private lemma cut (m : ℕ) :
    ∃ C : Matrix (Fin m) (Fin (2*m)) ℤ, ∀ {R : Type u} [Ring R] (D : Matrix (Fin (2*m)) (Fin (2*m)) R),
      icast R C * D * icast R Cᵀ = D.submatrix fstRow fstRow := by
  refine ⟨of (fun i j => if j = fstRow i then 1 else 0), ?_⟩
  intro R _ D
  ext i j
  simp [Matrix.mul_apply,icast_apply]

def coinShift (m : ℕ) (b : Bool) : ℤ := if b then 0 else m

theorem portDefect_compression (x : Port S (Fin (2*m))) (t : ℤ) :
    ∃ A B : Matrix S S ℤ,
    ∀ {R : Type u} [Ring R] {L M : ℤ → R},
      IsMahler (m+1) L → IsMahler (m+1) M → (∀ z, M z * L z = 1) →
      denom (2*m) • portDefect x L M (fun _ => t) =
        icast R A * portDefect (x.sub (half m)) L M
          (fun s => coinShift m ((x.sub (coin m)).get s)) * icast R B := by
  obtain ⟨C,hC⟩ := cut.{u} m
  obtain ⟨B,hB⟩ := twistDefect_compression.{u} m
  obtain ⟨A,hA⟩ := hB t
  refine ⟨x.infM (A*C), x.infM (Cᵀ*B), ?_⟩
  intro R _ L M hL hM hinv
  simp only [portDefect_vary, sub_get]
  let D b := twistDefect m L M (coinShift m b)
  let DA a := D ((coin m).get a)
  rw [show x.vary (fun _ => twistDefect _ L M t) = x.infM _ from rfl,
      x.vary_sub_vary (half m) DA,
      infM_icast, infM_icast, infM_zsmul, ← infM_mul, ← infM_mul]
  apply congrArg
  rw [hA hL hM hinv,icast_mul,icast_mul]
  have he : icast R C * (half m).vary DA * icast R Cᵀ = twistDefect m L M m := by
    rw [hC]
    ext i j
    exact half_fst D i j
  rw [← he]
  simp only [Matrix.mul_assoc]

end OAI.NumberTheory.RankCircuits.Pas.Port
