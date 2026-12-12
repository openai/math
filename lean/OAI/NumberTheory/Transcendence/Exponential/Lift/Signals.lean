module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Config
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-!
# Two channels of central signals

At the center of the Heisenberg action use a vector of carriers
indexed by keys (position and j). An X-direction embeds the Y
column into these, keyed by a position and weighted by an argument.

* A complex linear functional on the center, using M and displacement
  data T, reads the displacement for interpolation.
* The finite pad reads a phase via another functional using M.
  Its covariance under a mode change uses exactly the `Seed.Rel` identity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)

variable {R : Type*} [CommRing R]
variable (i : P.B.Island) (k : P.B.Slot)

def key (j : P.B.I i) : P.Key := ⟨i,k,j⟩

/-- Inject one carrier. -/
def atKey (R : Type*) [Zero R] [One R] (p : P.Key) : Matrix P.T P.V R :=
  .of fun t v => if t = (p,v) then 1 else 0

/-- Inject across keys at one position. -/
def select (u : P.B.I i → ℤ) : Matrix P.T P.V ℤ :=
  ∑ j, u j • P.atKey ℤ (P.key i k j)

/-- X-direction at one position, assembled across rows. -/
def x (u : P.B.Row → P.B.I i → ℤ) : P.L.XDir ℤ :=
  .of fun (a,t) v => P.select i k (u a) t v

lemma cell_x (u) (y : P.L.YDir ℤ) (c) :
    P.L.cell (P.x i k u * y) c = P.select i k (u c.2) *ᵥ y.col c.1 := rfl

lemma vecMul_atKey (l : P.T → R) (p) :
    l ᵥ* P.atKey R p = fun v => l (p,v) := by
  ext v
  simp [vecMul, dotProduct, atKey]

lemma cast_select (u) :
    castZ[R] (P.select i k u) =
      ∑ j, (u j : R) • P.atKey R (P.key i k j) := by
  ext t v
  simp only [select, Matrix.sum_apply, map_apply, Matrix.smul_apply]
  simp [atKey]

lemma vecMul_select (l : P.T → R) (u) :
    l ᵥ* castZ[R] (P.select i k u) =
      ∑ j, (u j : R) • fun v => l (P.key i k j,v) := by
  rw [cast_select, vecMul_sum]
  simp_rw [vecMul_smul, vecMul_atKey]

lemma sense_x (l : P.T → R) (u) (a : P.B.Row) :
    (P.L.sense l * castZ[R] (P.x i k u)).row a =
      ∑ j, (u a j : R) • fun v => l (P.key i k j,v) := by
  rw [← vecMul_select]
  exact funext fun v => P.L.sense_mul _ _ a v

lemma x_neg (u) : P.x i k (-u) = -P.x i k u := by
  ext ⟨a,t⟩ v
  simp [x, select]

lemma copies_atKey (A : GL P.V R) (p) :
    (Groups.glCopies P.Key A).val * P.atKey R p = P.atKey R p * A.val := by
  ext ⟨q,v⟩ w
  simp [mul_apply, atKey, Groups.glCopies_val_apply]

  by_cases h : q = p <;> simp [h]

lemma copies_select (A : GL P.V R) (u) :
    (Groups.glCopies P.Key A).val * castZ[R] (P.select i k u) =
      castZ[R] (P.select i k u) * A.val := by
  rw [cast_select, Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [Matrix.mul_smul, Matrix.smul_mul, copies_atKey]

lemma copies_x (A : GL P.V R) (u) :
    (P.L.repeatRows (Groups.glCopies P.Key A)).val * castZ[R] (P.x i k u) =
      castZ[R] (P.x i k u) * A.val := by
  ext ⟨a,t⟩ v
  change _ = (castZ[R] (P.select i k (u a)) * A.val) t v
  rw [← copies_select]
  simp only [repeatRows]
  rw [mul_apply, Fintype.sum_prod_type]
  simp [one_apply]
  rfl

/-- Central argument after contraction by M. -/
def arg (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.I i → ℤ :=
  ∑ j, u j • (P.s.M i j *ᵥ v)

scoped notation:max "castV[" R "] " x:max => (Int.castRingHom R ∘ x)

lemma cast_arg (u v) :
    castV[R] (P.arg i u v) =
      ∑ j, (u j : R) • (castZ[R] (P.s.M i j) *ᵥ castV[R] v) := by
  ext a
  simp [arg, mulVec, dotProduct, Finset.sum_apply]

lemma cast_mulVec {a b : Type*} [Fintype a] (A : Matrix b a ℤ) (v : a → ℤ) :
    castV[R] (A *ᵥ v) = castZ[R] A *ᵥ castV[R] v :=
  funext ((Int.castRingHom R).map_mulVec A v)

/-- Any functional on T whose components read through M
sees a selected shift just via the corresponding argument. -/
lemma detect (u v) (l : P.T → R) (r : P.B.I i → R)
    (h : ∀ j, (fun w => l (P.key i k j,w)) = r ᵥ* castZ[R] (P.s.M i j)) :
    l ⬝ᵥ castV[R] (P.select i k u *ᵥ v) = r ⬝ᵥ castV[R] (P.arg i u v) := by
  rw [cast_mulVec, dotProduct_mulVec, vecMul_select, sum_dotProduct,
    cast_arg, dotProduct_sum]
  simp_rw [h, smul_dotProduct, dotProduct_smul, dotProduct_mulVec]

lemma arg_w_mod (u) :
    castV[P.Zn] (P.arg i u P.w) = P.κ.val • castV[P.Zn] u := by
  rw [cast_arg, w_mod]
  simp_rw [P.activates i]
  ext j
  simp [Finset.sum_apply, Pi.single_apply, mul_comm]

lemma arg_zero (u) :
    P.arg i u 0 = 0 := by simp [arg]

/-- Interpolation displacement. -/
def offset (u : P.B.I i → ℤ) (v : P.V → ℤ) : P.B.W → ℤ :=
  P.B.T i k *ᵥ P.arg i u v

/-- Exact complex readout (E will be interpolation node data). -/
def link (E : P.B.W → R) : P.T → R
  | (⟨i,k,j⟩,v) =>
    (E ᵥ* castZ[R] (P.B.T i k) ᵥ* castZ[R] (P.s.M i j)) v

lemma link_select (u v) (E : P.B.W → R) :
    P.link E ⬝ᵥ castV[R] (P.select i k u *ᵥ v) =
      E ⬝ᵥ castV[R] (P.offset i k u v) := by
  rw [offset, cast_mulVec (P.B.T i k), dotProduct_mulVec E]
  apply detect
  exact fun _ => rfl

/-! ### Finite pad -/

def padLink (t : P.Pad) : P.T → P.Zn
  | (⟨i,_,j⟩,v) => (P.pad i t ᵥ* castZ[P.Zn] (P.s.M i j)) v

def twist (σ : P.Gal) := Groups.glCopies P.Key (P.gale σ)⁻¹

/-- Complex realization pad rule with a cyclotomic multiplier. -/
def padC (a : P.Znˣ) : P.L.PadRule ℂ :=
  fun z => diagonal (fun t => ZMod.stdAddChar (a.val * (P.padLink t ⬝ᵥ z)))

def cyc (σ : P.Gal) := modCyc P.B.n σ.val

def padQ : P.L.PadRule qbar :=
  fun z => diagonal (fun t => tateChar P.B.n (P.padLink t ⬝ᵥ z))

lemma padC_rep (a) : P.L.PadRep (P.padC a) where
  zero := by simp [padC]
  add := by
    intros
    rw [padC, padC, padC, diagonal_mul_diagonal]
    simp [dotProduct_add, mul_add, AddChar.map_add_eq_mul]

def emb (σ : P.Gal) : qbar →+* ℂ :=
  qbar.val.toRingHom.comp σ.val.toAlgHom.toRingHom

lemma map_padQ (σ : P.Gal) (z) :
    (P.padQ z).map (P.emb σ) = P.padC (P.cyc σ) z := by
  ext s t
  by_cases h : s = t
  · rw [padQ, map_apply, padC, h, diagonal_apply_eq, diagonal_apply_eq]
    change (σ.val _ : ℂ) = _
    rw [gal_tateChar, coe_tateChar]
    rfl
  · simp [padQ, padC, h]

/-- Choice of a pad with compatibility `Rel`, and an embedding at which to decode. -/
structure Mode where
  σ : P.Gal
  fixed : σ.val ∈ GK P.s.K
  pad : P.B.Pad
  τ : P.Znˣ
  rel : ∀ i t, P.s.Rel σ τ i (P.pad i t) (pad i t)

def home : P.Mode where
  σ := 1
  fixed := (GK _).one_mem
  pad := P.pad
  τ := 1
  rel := by simp [Seed.Rel]

def freq (m : P.Mode) := P.cyc m.σ * m.τ

lemma freq_home : P.freq P.home = 1 := by simp [freq, cyc, home]

lemma pad_select (u v) (m : P.Mode) (t) :
    P.padLink t ⬝ᵥ
      ((P.twist m.σ).val *ᵥ castV[P.Zn] (P.select i k u *ᵥ v)) =
        m.τ.val * (m.pad i t ⬝ᵥ castV[P.Zn] (P.arg i u v)) := by
  rw [dotProduct_mulVec, ← smul_eq_mul, ← smul_dotProduct]
  refine P.detect i k u v _ _ (fun j => ?_)
  rw [smul_vecMul, ← m.rel i t j]
  have he :
      (P.padLink t ᵥ* (P.twist m.σ).val) ᵥ* P.atKey P.Zn (P.key i k j) =
      (P.pad i t ᵥ* castZ[P.Zn] (P.s.M i j)) ᵥ* (P.gale m.σ)⁻¹.val := by
    rw [twist, vecMul_vecMul, copies_atKey, ← vecMul_vecMul, vecMul_atKey]
    rfl
  rwa [vecMul_atKey, gale_inv_val] at he

/-! ### Exact complex system -/

variable (E : P.B.W → ℂ) (σ : P.Gal)

def sys : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := P.twist σ
  p := P.padC (P.cyc σ)
  padRep := P.padC_rep _

lemma sys_dx (u) {m : ℕ} (j : P.Spine m) :
    (P.sys E σ).dx (P.x i k u) (P.F m σ j) =
      castZ[P.Zn] (P.x i k u) * (P.frame j.1).val := by
  simp only [System.dx, System.turn, sys, twist, F_eq, Units.val_mul]
  rw [copies_x, Matrix.mul_assoc]
  simp

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
