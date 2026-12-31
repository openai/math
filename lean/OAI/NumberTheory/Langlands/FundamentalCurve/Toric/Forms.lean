module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Window
public import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Binary forms

Bigraded support and matrices. We use windows of strict width n: binary
forms *of degree n-1*, or empty at n=0. Works even for the CRT argument
at the critical dimension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open AddMonoidAlgebra

variable {R S : Type} [CommRing R] [CommRing S]
section
variable {M : Type} [AddCommMonoid M] {D : Type} [AddCommMonoid D]

/-- A form of a given multidegree. -/
def Homog (d : M →+ D) (n : D) (f : R[M]) : Prop := On (d · = n) f

variable {d : M →+ D} {n m : D} {f g : R[M]}

lemma Homog.single {a} (h : d a = n) (r : R) : Homog d n (single a r) := On.single h

lemma Homog.zero : Homog d n (0 : R[M]) := On.zero

lemma Homog.add (hf : Homog d n f) (hg : Homog d n g) : Homog d n (f + g) := On.add hf hg

lemma Homog.sub (hf : Homog d n f) (hg : Homog d n g) : Homog d n (f - g) := On.sub hf hg

lemma Homog.one : Homog d 0 (1 : R[M]) := .single (map_zero d) _

lemma Homog.mul (hf : Homog d n f) (hg : Homog d m g) : Homog d (n + m) (f * g) :=
  On.mul hf hg fun ha hb => by rw [map_add, ha, hb]

lemma Homog.pow (hf : Homog d n f) (k : ℕ) : Homog d (k • n) (f ^ k) := by
  induction k <;> simp [*, Homog.one, pow_succ, succ_nsmul, Homog.mul]

def cst : R →+* R[M] := singleZeroRingHom

lemma cst_apply (r : R) : cst r = single (0 : M) r := rfl

lemma cst_mul (r : R) (f : R[M]) : cst r * f = r • f :=
  (Algebra.smul_def _ _).symm

lemma Homog.cst (r : R) : Homog d 0 (cst r) := .single (map_zero d) _

lemma Homog.map (hf : Homog d n f) (σ : R →+* S) : Homog d n (mapRingHom _ σ f) :=
  On.map hf σ

/-- `[u,v] = u₁ v₀ - u₀ v₁`. -/
def detB (u v : R × R) : R := u.2 * v.1 - u.1 * v.2

def pairMap (σ : R →+* S) : (R × R) →+* (S × S) :=
  RingHom.prodMap σ σ

lemma detB_map (σ : R →+* S) (u v : R × R) :
    σ (detB u v) = detB (pairMap σ u) (pairMap σ v) := by
  rw [detB, map_sub, map_mul, map_mul]
  rfl

abbrev PairN := ℕ × ℕ

def wt : PairN →+ ℕ := AddMonoidHom.fst .. + AddMonoidHom.snd ..

lemma wt_apply (a : PairN) : wt a = a.1 + a.2 := rfl

/-- Binary variables. -/
def vars : R[PairN] × R[PairN] := (single (1, 0) 1, single (0, 1) 1)

/-- Equation of point p. -/
def lin (p : R × R) : R[PairN] := detB vars (pairMap cst p)

lemma lin_eq (p : R × R) :
    lin p = single (0, 1) p.1 - single (1, 0) p.2 := by
  change vars.2 * cst _ - vars.1 * cst _ = _
  simp [vars, cst_apply]

lemma Homog.lin (p : R × R) : Homog wt 1 (lin p) := by
  rw [lin_eq]
  exact .sub (.single rfl _) (.single rfl _)

lemma Homog.linPow (p : R × R) (k : ℕ) : Homog wt k (Toric.lin p ^ k) := by
  simpa using (Homog.lin p).pow k

lemma lin_map (σ : R →+* S) (p : R × R) :
    mapRingHom _ σ (lin p) = lin (pairMap σ p) := by
  rw [lin_eq, map_sub, mapRingHom_single, mapRingHom_single, lin_eq]
  rfl

lemma lin_ne {p : R × R} (hp : p ≠ 0) : lin p ≠ 0 := by
  rw [lin_eq]
  intro h
  apply hp
  ext
  · simpa using congr(($(h)).coeff (0, 1))
  · simpa using congr(($(h)).coeff (1, 0))

/-- Window of width n. -/
def win (n : ℕ) : Fin n ↪ PairN :=
  ⟨fun i => (n - i.val - 1, i.val), fun _ _ h => Fin.ext (congrArg Prod.snd h)⟩

lemma win_apply (n : ℕ) (i : Fin n) :
    win n i = (n - i.val - 1, i.val) := rfl

lemma range_win {a : PairN} {n : ℕ} : a ∈ Set.range (win n) ↔ wt a + 1 = n := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [wt_apply, win_apply]
    dsimp
    omega
  · rw [wt_apply]
    exact fun h => ⟨⟨a.2, by omega⟩, Prod.ext (show n - a.2 - 1 = a.1 by omega) rfl⟩

end

variable {n m k : ℕ} {f : R[PairN]}

lemma Homog.fits (hf : Homog wt k f) (he : n - k = m) :
    Fits (win n) (win m) f := by
  intro a ha b
  rw [range_win, map_add, hf ha, range_win]
  omega

lemma vars_mono (i j : ℕ) :
    vars.1 ^ i * vars.2 ^ j = single (i, j) (1 : R) := by
  simp [vars, single_pow]

abbrev short (n m : ℕ) (f : R[PairN]) : Matrix (Fin m) (Fin n) R :=
  cutM (win n) (win m) f

lemma short_single {a : PairN} (he : n - wt a = m) (r : R) (j : Fin m) (i : Fin n) :
    short n m (single a r) j i = if j.val + a.2 = i.val then r else 0 := by
  rw [short, cutM_single]
  congr 1
  rw [Prod.ext_iff, win_apply, win_apply]
  simp only [Prod.fst_add, Prod.snd_add]
  rw [wt_apply] at he
  exact propext ⟨And.right, fun h => ⟨by omega, h⟩⟩

section Substitute

variable {M N : Type} [AddCommMonoid M] [AddCommMonoid N]
 {I J K L : Type} (u : I ↪ M) (v : J ↪ N)

/-- Matrix for a polynomial substitution, dual direction. -/
def subM (g : R[N] →ₐ[R] R[M]) : Matrix J I R :=
  .of fun j => readW u (g (single (v j) 1))

lemma subM_apply (g : R[N] →ₐ[R] R[M]) (j : J) (i : I) :
    subM u v g j i = (g (single (v j) 1)).coeff (u i) := rfl

lemma through_subM [Fintype J] (g : R[N] →ₐ[R] R[M]) (x : R[N])
    (hx : On (· ∈ Set.range v) x) (i : I) :
    (∑ j, readW v x j * subM u v g j i) = readW u (g x) i := by
  conv_rhs => rw [← writeW_readW hx]
  rw [writeW, map_sum, map_sum, Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply]
  rfl

variable {u v}

lemma through_cutM [Fintype J] {w : K ↪ N} {p : R[N]} (hp : Fits v w p)
    (g : R[N] →ₐ[R] R[M]) (j : K) (i : I) :
    (cutM v w p * subM u v g) j i =
      readW u (g (single (w j) 1) * g p) i := by
  rw [Matrix.mul_apply]
  simp only [cutM_row]
  rw [← map_mul]
  exact through_subM _ _ _ _ (On.mul (On.single (Set.mem_range_self _)) hp
    (fun ha hb => (hb _).mpr ha)) _

lemma through_killsId [Fintype J] {w : K ↪ N} {p : R[N]} (hp : Fits v w p)
    (g : R[N] →ₐ[R] R[M]) {T : Submodule R (I → R)}
    (h : g p ∈ killsId u T) (j : K) :
    (cutM v w p * subM u v g) j ∈ T := by
  have := funext (through_cutM (u := u) hp g j)
  rw [this]
  apply h

lemma cov_subM [Fintype J] [Fintype L] {w : K ↪ N} {x : L ↪ M} {p : R[N]}
    (hp : Fits v w p) (g : R[N] →ₐ[R] R[M]) (hq : Fits u x (g p)) :
    cutM v w p * subM u v g = subM x w g * cutM u x (g p) := by
  ext j i
  rw [through_cutM hp, hq.acts, Finset.sum_apply, Matrix.mul_apply]
  rfl

end Substitute

section Eval

variable [Algebra R S]

def evalB (x y : S) : R[PairN] →ₐ[R] S :=
  AddMonoidAlgebra.lift R S PairN
    { toFun := fun a => x ^ a.toAdd.1 * y ^ a.toAdd.2
      map_one' := by simp
      map_mul' := by
        intros
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, pow_add]
        exact mul_mul_mul_comm .. }

lemma evalB_single (x y : S) (a : PairN) (r : R) :
    evalB x y (single a r) = r • (x ^ a.1 * y ^ a.2) := by
  rw [evalB, lift_single]
  rfl

lemma evalB_lin (x y : S) (p : R × R) :
    evalB x y (lin p) = p.1 • y - p.2 • x := by
  simp [lin_eq, evalB_single]

end Eval

lemma Homog.y : Homog wt 1 (vars.2 : R[PairN]) := .single rfl _
lemma Homog.x : Homog wt 1 (vars.1 : R[PairN]) := .single rfl _

lemma homog_evalB_single {x y : R[PairN]} (hx : Homog wt 1 x) (hy : Homog wt 1 y)
    (a : PairN) (r : R) :
    Homog wt (wt a) (evalB x y (single a r)) := by
  rw [evalB_single, ← cst_mul]
  simpa [wt_apply] using (Homog.cst r).mul ((hx.pow a.1).mul (hy.pow a.2))

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
