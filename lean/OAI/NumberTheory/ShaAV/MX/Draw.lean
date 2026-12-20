module

public import OAI.NumberTheory.ShaAV.MX.Arena
public import OAI.NumberTheory.ShaAV.MX.Layout
public import OAI.NumberTheory.ShaAV.MX.Eval.Packet
public import OAI.NumberTheory.ShaAV.SF.Jets.FiniteAPI
public import OAI.NumberTheory.ShaAV.MX.Path.Kit
public import OAI.NumberTheory.ShaAV.MX.Eval.PacketBasic

/-!
# The data specifying the transfers

We organize the matrices for a whole family at one grid level via its
`Draw`: the choice of interpolating columns with some precise properties.
The construction of this data, and the verification that it gives a
system of transfers satisfying the raw finite-integration requirements,
are both broken into various parts. Here we define the data, transfers,
domain, sizes, and other shared objects.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw Filter Classical

variable [NNData] [NNTheory] [ArchTorusKit] [PathKit] {X : AV} [X.Algebraic]

namespace DynData
variable (A : DynData X)

abbrev Path := {p : X.Arc Unit // p.base = 0 ∧ p.Adm A.K}
def still : A.Path := ⟨0, by simp, PV.Inf.adm_zero A.defined⟩

def axis (i : Fin A.u.dim) : A.Path :=
  ⟨X.param.axis (i.cast A.dim), X.param.axis_base _,
   X.param.adm_axis A.defined (X.param_defined A.defined) _⟩

/-- Domain of the transfer families. -/
abbrev dom (l : ℕ) : Domain A.arena (2^l) where
  Site z := z ∈ A.Z
  tor t := A.tor t
  tor_zero := congrArg Subtype.val (map_zero A.tor)
  site_tor := A.tor_mem
  site_z S i _ σ := (A.valid S).mem i σ
  Path := A.Path
  still := A.still
  axis := A.axis

/-- Right inverse requirements on coordinates. -/
structure GoodRI (l m n j : ℕ)
    (R : Matrix (Atom X l m n) (A.Slot l j) ℂ) : Prop where
  degree : m + n = A.J l j
  rat : ∀ x y, R x y ∈ A.K
  integral : ∀ q ∈ A.need, ∀ (e : ℂ ≃+* Cp q), ∀ x y, ‖e (R x y)‖ ≤ 1
  cost : Cost R (A.J l j * (A.T l : ℝ)^6)
  identity : atomEval X A.b l m n (A.N l j) (A.point l) 0 * R = 1
  det : ∀ z ∈ A.Z, ∀ q ∈ A.need, ∀ (e : ℂ ≃+* Cp q),
    ‖e (atomEval X A.b l m n (A.N l j) (A.point l) z * R).det‖ = 1

end DynData

/-- Interpolation data at a level. -/
structure Draw (A : DynData X) (l : ℕ) where
  dvd : 2 ^ l ∣ A.u.D
  m : ℕ
  n : ℕ → ℕ
  R (j : ℕ) : Matrix (Atom X l m (n j)) (A.Slot l j) ℂ
  good : ∀ᶠ j in atTop, A.GoodRI l m (n j) j (R j)

namespace Draw
variable {A : DynData X} {l : ℕ} (W : Draw A l)

def col (j : ℕ) : A.Slot l j → X → ℂ := columns X (W.R j)

/-- Transfer matrices of the family. -/
def pack (j : ℕ) : Pack (A.dom l) (A.shape l j) where
  center z := staticEval X A.b l (W.m + W.n j) (A.N l j) (A.point l) z (W.col j)
  eval z p := pathEval X A.b l (W.m + W.n j) (A.N l j) (A.point l) z p.1 (W.col j)

omit [PathKit] [NNTheory] in
lemma col_mem [X.Standard] (j : ℕ) (c : A.Slot l j) :
    W.col j c ∈ X.forms (4 ^ l * (W.m + W.n j)) :=
  columns_mem ..

lemma center_eq (j : ℕ) (z : X) :
    (W.pack j).center z =
      staticEval X A.b l (W.m + W.n j) (A.N l j) (A.point l) z (W.col j) := rfl

lemma eval_eq (j : ℕ) (z : X) (p : A.Path) :
    (W.pack j).eval z p =
      pathEval X A.b l (W.m + W.n j) (A.N l j) (A.point l) z p.1 (W.col j) := rfl

variable [X.Standard]

lemma center_eq_mul (j : ℕ) (z : X) :
    (W.pack j).center z =
      atomEval X A.b l W.m (W.n j) (A.N l j) (A.point l) z * W.R j :=
  staticEval_columns ..

lemma identity : ∀ᶠ j in atTop, (W.pack j).center 0 = 1 :=
  W.good.mono fun _ h => (W.center_eq_mul ..).trans h.identity

end Draw

end SAV.MX
