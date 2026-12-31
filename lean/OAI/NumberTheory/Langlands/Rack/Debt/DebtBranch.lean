module

public import OAI.NumberTheory.Langlands.Rack.Transfer
public import OAI.NumberTheory.Langlands.Rack.Debt
import OAI.NumberTheory.Langlands.Words
import OAI.NumberTheory.Langlands.Rack.TransferAPI
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.LMS.Basic
import OAI.NumberTheory.Langlands.BTMetric
import OAI.Combinatorics.Langlands.GapSup

/-!
# Quantitative deletion by branching

We have a point x in a row space that, after tensoring a spectator y,
behaves well under transfer with a squared error controlled by a debt.
We want to test against an arbitrary w; we need subharmonicity of rank
for x ⊔ w, allowing small constant error and a multiple of debt.

Use tensor powers of x ⊔ w and the spectator reservoir idea of the
qualitative deletion theorem. Here branching over supremands can pay
an exponential price in heat error, but we only need a finite price!
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Rack.Debt

open Combinatorics.Langlands

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*}

/-- Families with error controlled by debt. -/
public structure Boiler (J : JensenTest Ω) (S : LMS C) where
  T (A) : Transfer J (S A)
  has {A} (x : Ω → S A) (e : ℝ) : Prop
  bound {A} {x : Ω → S A} {e} : has x e → HasBound x
  rank {A} {x : Ω → S A} {e} :
    has x e → J.source (fun s ↦ rk (x s)) = rk (x J.center)
  error {A} {x : Ω → S A} {e} : has x e → dist (T A x) (x J.center)^2 ≤ 2*e
  const {A} (x : S A) : has (fun _ ↦ x) 0
  act {A B} {x : Ω → S A} {e} : has x e → ∀ f : A.Iso B, has (fun s ↦ S.act f (x s)) e
  mul {A B} {x : Ω → S A} {y : Ω → S B} {d e} :
    has x d → has y e → has (fun s ↦ S.mul (x s) (y s)) (d+e)

variable {A B : Row C} {J : JensenTest Ω} {S : LMS C} (H : Boiler J S)

inductive Branch : ℕ → ℝ → (Ω → S A) → Prop
  | leaf {e x} (hx : H.has x e) : Branch 0 e x
  | fork {n e x y} (hx : Branch n e x) (hy : Branch n e y) :
      Branch (n+1) e (fun s ↦ x s ⊔ y s)
  | up {n d e x y} (hx : Branch n d x) (h : d ≤ e)
      (le : ∀ s, x s ≤ y s) (eq : x J.center = y J.center) :
      Branch n e y

variable {H} {x : Ω → S A} {y : Ω → S B} {n : ℕ} {d e : ℝ}

lemma Branch.act (hx : Branch H n e x) (f : A.Iso B) :
    Branch H n e (fun s ↦ S.act f (x s)) := by
  induction hx with
  | leaf h => exact .leaf (H.act h f)
  | fork _ _ i k =>
    simp only [S.act_sup]
    exact .fork i k
  | up _ h le eq i => exact .up i h (fun s ↦ (S.act_le_act f).mpr (le s)) (congrArg _ eq)

lemma Branch.mul (hy : Branch H n e y) (hx : H.has x d) :
    Branch H n (d+e) (fun s ↦ S.mul (x s) (y s)) := by
  induction hy with
  | leaf h => exact .leaf (H.mul hx h)
  | fork _ _ i k =>
    simp only [S.mul_sup_right]
    exact .fork i k
  | up _ h le eq i =>
    exact .up i (by gcongr) (fun s ↦ S.mul_mono le_rfl (le s)) (congrArg _ eq)

open BTMetric

lemma Branch.gap_est (hx : Branch H n e x) {z} (bz : HasBound z) (hz : ∀ s, x s ≤ z s) :
    gap (x J.center) (H.T A z) ≤ 2^n * √(2*e) := by
  induction hx with
  | @leaf e x h =>
    refine (gap_anti_right ((H.T A).mono (H.bound h) bz hz) _).trans
      ((gap_le_dist ..).trans ?_)
    rw [S.mass, Real.sqrt_one, one_mul, dist_comm, pow_zero, one_mul]
    exact Real.le_sqrt_of_sq_le (H.error h)
  | fork _ _ i k =>
    refine (gap_sup₂_left ..).trans ?_
    rw [pow_succ', mul_assoc, two_mul]
    exact add_le_add (i fun s ↦ le_sup_left.trans (hz s)) (k fun s ↦ le_sup_right.trans (hz s))
  | up _ h le eq i =>
    rw [← eq]
    refine (i fun s ↦ (le s).trans (hz s)).trans ?_
    gcongr

abbrev tape (A : Row C) : ℕ → Row C
  | 0 => 1
  | n+1 => A * tape A n

def power (z : S A) : (n : ℕ) → S (tape A n)
  | 0 => 0
  | n+1 => S.mul z (power z n)

lemma rk_power (z : S A) (n : ℕ) : rk (power z n) = n * rk z := by
  induction n with
  | zero => simp [power]
  | succ n ih => rw [power,S.rk_mul,ih,Nat.cast_succ]; ring

lemma bound_power (hx : HasBound x) (n : ℕ) : HasBound (fun s ↦ power (x s) n) := by
  induction n with
  | zero => exact HasBound.const _
  | succ n i => exact hx.lmsMul i

/-- Reservoir varying y around p; every initial run of y's is covered. -/
def high (p q : S B) : (n : ℕ) → S (tape B n)
  | 0 => 0
  | n+1 => power p (n+1) ⊔ S.mul q (high p q n)

lemma power_le (p q : S B) : power p n ≤ high p q n := by
  cases n
  · exact le_rfl
  · exact le_sup_left

lemma high_diag (p : S B) (n : ℕ) : high p p n = power p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [high,ih,power]
    simp only [sup_idem]

lemma high_bound [S.Pure] (p q : S B) {D : ℝ} (h : rk q = rk p) (d : dist q p ^2 ≤ D)
    (n : ℕ) : dist (high p q n) (power p n) ^2 ≤ n * D := by
  induction n with
  | zero => simp [high,power]
  | succ n i =>
    have e : dist (high p q (n+1)) (power p (n+1)) ≤
        dist (S.mul q (high p q n)) (S.mul p (power p n)) := by
      rw [high,sup_comm]
      simpa only [sup_idem] using!
        dist_sup_right_le (S.mul q (high p q n)) (power p (n+1)) (power p (n+1))
    refine (pow_le_pow_left₀ dist_nonneg e _).trans ?_
    rw [S.dist_mul_sq_of_pure,h,Nat.cast_succ]
    linarith

public lemma unassoc {D : Row C} (x : S A) (y : S B) (z : S D) :
    S.act (Row.Iso.mulAssoc A B D).symm (S.mul x (S.mul y z)) = S.mul (S.mul x y) z := by
  rw [← S.act_mulAssoc, S.act_symm_act]

public lemma exchange (S : LMS C) (A B D E : Row C) :
    ∃ f : Row.Iso ((A*B)*(D*E)) ((A*D)*(B*E)), ∀ (x : S A) (y : S B) (z : S D) (w : S E),
      S.act f (S.mul (S.mul x y) (S.mul z w)) = S.mul (S.mul x z) (S.mul y w) := by
  let g : Row.Iso (B*(D*E)) (D*(B*E)) :=
    (((Row.Iso.mulAssoc ..).symm.trans (.mul (.mulComm ..) (.refl _))).trans (.mulAssoc ..))
  refine ⟨((Row.Iso.mulAssoc ..).trans (.mul (.refl _) g)).trans
    (Row.Iso.mulAssoc ..).symm, fun x y z w ↦ ?_⟩
  simp only [g,S.act_trans,S.act_mulAssoc,S.act_mul,S.act_refl,unassoc,S.act_mulComm]

public lemma Boiler.nonneg (h : H.has x e) : 0 ≤ e := by
  linarith [H.error h,sq_nonneg (dist (H.T A x) (x J.center))]

lemma branch_power (h : H.has (fun s ↦ S.mul (x s) (y s)) e)
    (z : S A) (n m : ℕ) (hm : n ≤ m) :
    Branch H n (n*e) (fun s ↦ S.mul (power (x s ⊔ z) n) (high (y J.center) (y s) m)) := by
  induction n generalizing m with
  | zero =>
    refine .up (.leaf (H.const (S.mul (0 : S 1) (power (y J.center) m)))) (by simp)
      (fun _ ↦ S.mul_mono le_rfl (power_le ..)) ?_
    rw [high_diag]; rfl
  | succ n i =>
    obtain _|m := m
    · omega
    let p s := power (x s ⊔ z) n
    let q s := high (y J.center) (y s) (m+1)
    rw [Nat.cast_succ,add_mul,one_mul,add_comm _ e]
    have hx : Branch H n (e + n*e) (fun s ↦ S.mul (S.mul (x s) (p s)) (q s)) := by
      obtain ⟨f,hf⟩ := exchange S A B (tape A n) (tape B m)
      have k := ((i m (by omega)).mul h).act f
      simp only [hf] at k
      refine .up k le_rfl (fun _ ↦ S.mul_mono le_rfl le_sup_right) ?_
      simp only [q,high_diag]; rfl
    have hz : Branch H n (e + n*e) (fun s ↦ S.mul (S.mul z (p s)) (q s)) := by
      have k := ((i (m+1) (by omega)).mul (H.const z)).act (Row.Iso.mulAssoc ..).symm
      simp only [unassoc] at k
      exact .up k (by gcongr; exact H.nonneg h) (fun _ ↦ le_rfl) rfl
    change Branch H (n+1) _ (fun s ↦ S.mul (S.mul (x s ⊔ z) (p s)) (q s))
    simp only [S.mul_sup_left]
    exact .fork hx hz

public theorem Boiler.estimate [S.Pure] (h : H.has (fun s ↦ S.mul (x s) (y s)) e)
    {D : ℝ} (r : ∀ i j, rk (y i) = rk (y j)) (b : ∀ i j, dist (y i) (y j)^2 ≤ D) :
    HasBound x ∧ J.source (fun s ↦ rk (x s)) = rk (x J.center) ∧ ∀ z n,
      (n : ℕ) * (gap z (x J.center) - J.source (fun s ↦ gap z (x s))) ≤
        √(n * D) + 2^n * √(2 * (n * e)) := by
  have bx : HasBound x := by
    obtain ⟨M,hM⟩ := (H.bound h).dist_le (S.mul 0 (y J.center))
    refine HasBound.of_dist_le (b := 0) (C := M + √D) fun s ↦ ?_
    rw [← S.dist_mul_left _ _ (y s)]
    refine (dist_triangle ..).trans (add_le_add (hM s) ?_)
    rw [S.dist_mul_right]
    exact Real.le_sqrt_of_sq_le (b ..)
  have rx : J.source (fun s ↦ rk (x s)) = rk (x J.center) := by
    have yr : J.source (fun s ↦ rk (y s)) = rk (y J.center) :=
      (J.source.congr (fun s ↦ r s J.center)).trans (J.source.const _)
    have k := H.rank h
    simp only [S.rk_mul,Mean.add,yr] at k
    exact add_right_cancel k
  refine ⟨bx,rx,fun z n ↦ ?_⟩
  let q s := high (y J.center) (y s) n
  have qd (s) : dist (q s) (q J.center) ≤ √(n * D) := by
    simp only [q,high_diag]
    exact Real.le_sqrt_of_sq_le (high_bound _ _ (r ..) (b ..) n)
  have qb := HasBound.of_dist_le qd
  have qr : J.source (fun s ↦ rk (q s)) ≤ rk (q J.center) + √(n * D) := by
    refine J.source.le_const qb.btRank (fun s ↦ sub_le_iff_le_add'.mp ?_)
    refine (le_abs_self _).trans (le_trans ?_ (qd s))
    simpa using abs_rk_sub_le_dist (q s) (q J.center)
  let u s := S.mul (power (x s ⊔ z) n) (q s)
  have ub : HasBound u := (bound_power (bx.btSup (.const z)) n).lmsMul qb
  have ur : rk (u J.center) - J.source (fun s ↦ rk (u s)) ≤ 2^n * √(2 * (n * e)) := by
    rw [← (H.T _).rank ub]
    refine le_trans ?_ ((branch_power h z n n le_rfl).gap_est ub (fun _ ↦ le_rfl))
    rw [gap_eq]
    exact sub_le_sub (rk_mono le_sup_left) le_rfl
  have gz (p : S A) : gap z p = rk (p ⊔ z) - rk p := by rw [gap_eq,sup_comm]
  simp only [u,S.rk_mul,rk_power, Mean.add, Mean.const_mul] at ur
  simp only [gz,Mean.sub,rx]
  linarith only [ur,qr]

end OAI.NumberTheory.Langlands.Rack.Debt
