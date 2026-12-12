module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Sense
public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs

/-!
# The column word and its reference action

A request has address (position, column) and an argument.
Use letters X (shear with those row arguments), Y (pulse at that
column), H (exciting translation from the drive), each with either
sign. For the reference comparison use exact motions for H as
well as X and Y; the commutator then gives a central step activating
the column. In the grid basis, up to controlled rank loss, it
is diagonal with the required phase.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)


/-- Address (position, column) of a column request. -/
structure Addr where
  i : P.B.Island
  k : P.B.Slot
  c : P.B.Col

instance : Finite P.Addr :=
  Finite.of_injective (fun d => (d.i, d.k, d.c)) (by rintro ⟨⟩ ⟨⟩; simp)

abbrev Addr.Arg {P : Config} (d : P.Addr) := P.B.Arg d.i

variable (m : ℕ) (E : P.B.W → ℂ) (σ : P.Gal)
variable (d : P.Addr) (a : d.Arg) (b : Bool)

def pos := P.B.pos d.i d.k

/-- Signed integer row arguments. -/
def coeff : P.B.Row → P.B.I d.i → ℤ :=
  signed b (fun r j => (a (r,d.c) j).val)

def dirX := P.x d.i d.k (P.coeff d a b)

/-- Y column insertion. -/
def insertY {R : Type*} [Zero R] (v : P.V → R) : P.L.YDir R :=
  .of fun j c => if c = d.c then v j else 0

def dirY := signed b (P.insertY d P.e)
def aim := P.insertY d P.w

lemma coeff_lt (r j) : (P.coeff d a b r j).natAbs < P.B.U := by
  cases b <;> simp [coeff]

lemma dirX_true : P.dirX d a true = -P.dirX d a false := P.x_neg _ _ _

lemma dirY_true : P.dirY d true = -P.dirY d false := rfl

section
variable {R : Type*} [CommRing R]

lemma cast_insertY (v) :
    castZ[R] (P.insertY d v) = P.insertY d (castV[R] v) := by
  ext
  simp [insertY]

lemma mul_insertY (A : Matrix P.V P.V R) (v) :
    A * P.insertY d v = P.insertY d (A *ᵥ v) := by
  ext j c
  by_cases h : c = d.c
  · simp [mul_apply, insertY, h, mulVec, dotProduct]
  · simp [mul_apply, insertY, h]

lemma linear_dirY (g : GL P.s.ι R) :
    (AGL.sym P.s.d (AGL.linear g)).val * castZ[R] (P.dirY d b) =
      castZ[R] (P.dirY d b) := by
  cases b
  · rw [dirY, signed_false, cast_insertY, mul_insertY, linear_e]
  · rw [dirY, signed_true, Matrix.map_neg, Matrix.mul_neg, cast_insertY,
      mul_insertY, linear_e]
    simp

end

lemma move_dirY :
    (P.move false).val * P.dirY d b = signed b (P.aim d) := by
  cases b <;> simp [dirY, aim] <;> rw [mul_insertY, move_e]

lemma response_aim (r : P.B.Reads d.i) :
    P.response P.home d.i (P.coeff d a false) (P.aim d) r =
      Instructions.colPhase P.κ d.i d.c a r := by
  rw [response, Fintype.prod_prod_type, Fintype.prod_eq_single d.c]
  swap
  · intro c hc
    have hz : (P.aim d).col c = 0 := by ext; simp [aim, insertY, hc]
    simp [echo, hz, arg_zero, Function.comp_def]
  have hw : (P.aim d).col d.c = P.w := by ext; simp [aim, insertY]
  simp only [echo, hw, arg_w_mod, freq_home, Units.val_one, one_mul]
  have map_sum (s : Finset P.B.Row) (f : P.B.Row → P.Zn) :
      ZMod.stdAddChar (∑ i ∈ s, f i) = ∏ i ∈ s, ZMod.stdAddChar (f i) := by
    induction s using Finset.induction_on <;> simp [*, AddChar.map_add_eq_mul]
  rw [Instructions.colPhase, Finset.mul_sum, map_sum]
  refine Finset.prod_congr rfl fun i _ => congrArg _ ?_
  rw [dotProduct_smul]
  simp [dotProduct, coeff, mul_comm]

inductive Letter
  | X : Bool → Letter
  | Y : Bool → Letter
  | H : Bool → Letter

instance : Finite Letter :=
  Finite.of_surjective (Sum.elim Letter.X (Sum.elim Letter.Y Letter.H)) (by
    rintro (_|_|_)
    · exact ⟨.inl _, rfl⟩
    · exact ⟨.inr (.inl _), rfl⟩
    · exact ⟨.inr (.inr _), rfl⟩)

/-- Commutator word. -/
def word : List Letter :=
  [.X true, .H false, .Y true, .H true,
   .X false, .H false, .Y false, .H true]

lemma word_length : word.length = 8 := rfl
def play {M : Type*} [Monoid M] (g : Letter → M) := (word.map g).prod

lemma play_eq {M : Type*} [Monoid M] (g : Letter → M) :
    play g = g (.X true) * (g (.H false) * g (.Y true) * g (.H true)) *
      (g (.X false) * (g (.H false) * g (.Y false) * g (.H true))) := by
  simp [play, word, mul_assoc]

lemma play_count (r : ℝ) : (word.map (fun _ => r)).sum = 8 * r := by
  rw [List.map_const', word_length, List.sum_replicate]; simp

abbrev GateMat (m : ℕ) (R : Type*) := Matrix (P.State m) (P.State m) R
abbrev ModelMat (m : ℕ) := Matrix (P.Labels m) (P.Labels m) ℂ
abbrev Decoder (m : ℕ) := Coord (P.Labels m) (P.State m) ℂ


/-- Exact command family using a parameterized motion for H. -/
def cmd (motion : Bool → P.GateMat m ℂ) : Letter → P.GateMat m ℂ
  | .X b => (P.sys E σ).X (P.F m σ) (P.dirX d a b)
  | .Y b => (P.sys E σ).Y (P.F m σ) (P.dirY d b)
  | .H b => motion b

def refMotion := (P.sys E 1).refH (P.move b) (P.jump m b)

lemma excited :
    P.refMotion m E false * (P.sys E 1).Y (P.F m 1) (P.dirY d b) * P.refMotion m E true =
      (P.sys E 1).Y (P.F m 1) (signed b (P.aim d)) := by
  rw [refMotion, refMotion, move_true, jump_true,
    System.refH_Y_inv _ _ _ _ _ (fun j => P.F_jump j false), move_dirY]

lemma ref_exact :
    play (P.cmd m E 1 d a (P.refMotion m E)) =
      (P.sys E 1).Z (P.Spine m) (P.dirX d a false * P.aim d) := by
  rw [play_eq]
  simp only [cmd]
  rw [excited, excited, signed_true, signed_false, dirX_true, System.commutator]

/-- Reorder putative labels to the target `Labels` shape. -/
abbrev parade := reindex (P.relabel m) (P.relabel m) (α := ℂ)

abbrev decoder
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) : P.Decoder m :=
  g.symm.reindex (P.relabel m) (.refl _)

lemma decode
    (g : Coord (P.State m) (P.Model × P.Shell m) ℂ) (A : P.GateMat m ℂ) :
    (P.decoder m g).change (P.decoder m g) A = P.parade m (g.symm.change g.symm A) :=
  g.symm.reindex_change g.symm (P.relabel m) (.refl _) (P.relabel m) (.refl _) A

def refPlan : P.ModelMat m :=
  diagonal fun z => Instructions.colPhase P.κ d.i d.c a (P.B.reads P.pad d.i d.k z.1)

lemma refPlan_eq :
    P.refPlan m d a =
      P.parade m (blockDiagonal fun _ =>
        P.diagResponse P.home d.i d.k (P.coeff d a false) (P.aim d)) := by
  ext x y
  obtain ⟨⟨u,s⟩, rfl⟩ := (P.relabel m).surjective x
  obtain ⟨⟨v,t⟩, rfl⟩ := (P.relabel m).surjective y
  simp only [refPlan, diagonal_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, parade,
    reindex_apply, submatrix_apply, Equiv.symm_apply_apply, blockDiagonal_apply, diagResponse,
    response_aim]
  simp only [and_comm (a := u = v), ite_and]
  rfl

variable {E}

def refDecoder (hE : P.Sep E) : P.Decoder m :=
  P.decoder m (Coord.blockDiagonal fun _ => P.sonde hE P.home)

lemma ref_decodes (hE : P.Sep E) (h : P.Hits d.i d.k (P.coeff d a false) (P.aim d)) :
    RankErr P.fee
      ((P.refDecoder m hE).change (P.refDecoder m hE)
        (play (P.cmd m E 1 d a (P.refMotion m E))))
      (P.refPlan m d a) := by
  rw [ref_exact, refDecoder, decode, refPlan_eq]
  apply RankErr.reindex
  rw [blockDiagonal_symm, System.Z, Coord.blockDiagonal_change]
  exact RankErr.blockDiagonal fun _ => P.sense hE P.home _ _ _ _ h

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config
