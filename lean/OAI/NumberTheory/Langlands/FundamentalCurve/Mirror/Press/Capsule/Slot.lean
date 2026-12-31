module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease.LeaseAll
public import OAI.NumberTheory.Langlands.Recording.Both
public import OAI.NumberTheory.Langlands.TensorFold

/-!
# Slot layout for the repeated-pair assembly

For a single passive capsule and its amplification, the pair layers
are repeated constantly across the pairing grid (`panels`, `board`).
Slot factors at a bit string (and in the amplified room) are just
the tensor of outcomes (`pot`). Its Lease (`rate`) depends on
matching through the probes passed to pairs. `tailInc` and `tailRead`
are the parts of Record incidence just involving slot factors.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Recording

variable {τ : Type} {N C : Ac.{0}} [Tensor N] [Tensor C]
variable {J : Type} [Fintype J]

variable (u : Capsule τ N) (f : TFun N C)

/-- Passive and amplified layouts. -/
abbrev panels (J : Type) : (u.room J).PairLayers Bool := fun _ _ => u.layers

abbrev space (J : Type) := (u.room J).via f

abbrev board (J : Type) : (u.space f J).PairLayers Bool :=
  (u.room J).viaPairs (u.panels J) f

/-- Pot of outcomes at a bit string. -/
abbrev pot (b : J → Bool) : N := tAll fun i => u.layers.obj (b i)
abbrev pot' (b : J → Bool) : C := tAll fun i => f (u.layers.obj (b i))
abbrev source' (b : J → Bool) : C := tAll fun i => f (u.layers.source (b i))

abbrev fold (b : J → Bool) : IsoA (u.pot' f b) (f (u.pot b)) :=
  f.fold (tAll.shape J) (fun i => u.layers.obj (b (tAll.index J i)))

abbrev tailInc (π : Equiv.Perm J) (b : J → Bool) :
    Mor (u.source' f b) (u.space f J).slot :=
  tAllMap (fun i => (u.board f J i (π i)).inc (b i)) ≫ₐ
    ((u.space f J).pairUp π).inv

abbrev tailRead (b : J → Bool) : Mor (u.source' f b) (u.pot' f b) :=
  tAllMap fun i => f.map (u.layers.read (b i))

def port (π : Equiv.Perm J) (i : J) : (J ⊕ J → ℤ) →+ ℤ × ℤ where
  toFun x := (x (.inl i), x (.inr (π i)))
  map_zero' := rfl
  map_add' _ _ := rfl

def rate (π : Equiv.Perm J) (b : J → Bool) : Lease τ (J ⊕ J → ℤ) (u.pot b) :=
  .all fun i => (u.lease (b i)).pull (port π i)

/-- Pair containing a given axis. -/
def pair (π : Equiv.Perm J) : J ⊕ J → J :=
  Sum.elim id π.symm

def bit (z : Both J) : J ⊕ J → Bool :=
  Sum.elim z.left z.right

omit [Fintype J] in
lemma port_eq_zero [DecidableEq J] (π : Equiv.Perm J) (j : J ⊕ J) (i : J)
    (h : i ≠ pair π j) : port π i (Pi.single j 1) = 0 := by
  cases j with
  | inl j =>
    change i ≠ j at h
    simp [port, h]
  | inr j =>
    have : π i ≠ j := fun e => h ((π.eq_symm_apply).mpr e)
    simp [port, this]

omit [Fintype J] in
lemma bit_eq {σ : Type} {p : σ → Equiv.Perm J} {z}
    (a : Record.Fiber (Both.label p) z) (j : J ⊕ J) :
    bit z j = a.1.2 (pair (p a.1.1) j) := by
  cases j with
  | inl i => exact congrFun (Both.left_eq a) i
  | inr i => simpa [bit, pair] using Both.right_eq a ((p a.1.1).symm i)

variable {u} [Abel N] [Measured N] {sg : Signs τ N}

lemma Good.rate_signs (hu : u.Good sg) (hsg : Signs.Closed sg)
    (π : Equiv.Perm J) (b : J → Bool) :
    sg (u.rate π b) :=
  Lease.signs_all _ hsg fun i => hsg.pull (hu.signs (b i)) _

lemma Good.rate_price (hu : u.Good sg) (π : Equiv.Perm J) (b : J → Bool)
    (v : J ⊕ J → ℤ) :
    (u.rate π b).q v = ∑ i, award (b i) * (v (.inl i) + v (.inr (π i)))^2 := by
  rw [rate, Lease.all_q]
  exact Finset.sum_congr rfl fun i _ => hu.price (b i) _ _

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Capsule
