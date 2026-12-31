module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SurfaceBasic
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fee.Charged
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Split

/-!
# Slot laws

Specification of properties of predicates, restrictions, single reductions,
fees (P8 §§72.2–3,72.5).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {K : Sky} {S : Static} {ι : Type*}

def Shape.weights (X : Shape K) (Y : ι → Shape K) (i : ι) : ℝ := (Y i).mass / X.mass

/-- Assemble a shape by summing thicknesses. Used for unions. -/
def Side.join (s : Side) [Fintype ι] (Y : ι → Shape K) : Shape K :=
  ⟨s, ∑ i, (Y i).thick⟩

namespace Surface

variable (F : Surface K S)

section
variable {X : Shape K} {A : Alphabet}

/-- Absolute length on a slot (mass × rank). -/
def len (W : (F.slot X).Cut A) : ℝ := X.mass * rk W

/-- Intercept ξ: fee minus opposite slot mass times length. -/
def xi (W : (F.slot X).Cut A) : EReal :=
  (F.fee X).bill W - ↑(X.otherMass * F.len W : ℝ)

def proj [Fintype ι] {Y : ι → Shape K} (m : X.Partition Y) (i : ι) :
    Beam (F.slot X) (F.slot (Y i)) :=
  F.res (m.mask i)

end

open _root_.MeasureTheory

/-- Laws on slots and the board. -/
structure SlotLaw : Prop where
  board_rank : F.board.rank = 1
  board_indep {A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : F.board.Cut A) (y : F.board.Cut B) :
    rk (F.board.push f x ⊓ F.board.push g y) = rk x * rk y
  cost_total (s) : (F.cost s).total = 0
  slot_rank (X) : (F.slot X).rank = 1 ↔ 0 < X.mass
  fee_total {X : Shape K} (h : X.Regular) : (F.fee X).total = X.energy
  regular_join (s : Side) {ι : Type} [Fintype ι] (Y : ι → Shape K)
      (h : ∀ i, (Y i).Regular) : (s.join Y).Regular

  /-- Prefix crops are functorial. -/
  crop_refl (X : Shape K) : F.crop (.refl X) = .id _
  crop_trans {Y W X : Shape K} (h : W.Starts Y) (k : Y.Starts X) :
    F.crop (h.trans k) = (F.crop h).comp (F.crop k)
  /-- Including a prefix is left adjoint to crop. -/
  into_le {Y X : Shape K} (h : Y.Starts X) {A} (w : (F.slot Y).Cut A) (v : (F.slot X).Cut A) :
    F.into h w ≤ v ↔ w ≤ (F.crop h).cut v
  crop_into {Y X : Shape K} (h : Y.Starts X) {A} (w : (F.slot Y).Cut A) :
    (F.crop h).cut (F.into h w) = w
  into_crop {Y X : Shape K} (h : Y.Starts X) {A} (v : (F.slot X).Cut A) :
    F.into h ((F.crop h).cut v) = F.into h ⊤ ⊓ v
  into_push {Y X : Shape K} (h : Y.Starts X) {A B} (p : Port A B) (w : (F.slot Y).Cut A) :
    F.into h ((F.slot Y).push p w) = (F.slot X).push p (F.into h w)
  crop_reduce {Y X : Shape K} (h : Y.Starts X) :
    (F.crop h).comp (F.reduce X) = F.reduce Y
  /-- Includes transposition-invariance of ξ by changing sides. -/
  xi_into {Y X : Shape K} (h : Y.Starts X) (hY : Y.Regular) (hX : X.Regular)
      {A} (w : (F.slot Y).Cut A) :
    F.xi (F.into h w) = F.xi w

  /-- For masks we have full splitting as a product. -/
  res_exact {Y X : Shape K} (h : Y.Mask X) : (F.res h).Exact
  split {ι : Type} [Fintype ι] {X : Shape K} {Y : ι → Shape K} (m : X.Partition Y) :
    Split (F.slot X) (fun i => F.slot (Y i)) (F.proj m) (X.weights Y)

  /-- Lengths, both rankings, are local in the address variable. -/
  len_eq {X A} (w : (F.slot X).Cut A) :
    F.len w = X.side.mass (F.occ w)
  occ_mono {X A} {w v : (F.slot X).Cut A} (h : w ≤ v) :
    ∀ᵐ z ∂K.κ, F.occ w z ≤ F.occ v z
  occ_mod {X A} (w v : (F.slot X).Cut A) :
    ∀ᵐ z ∂K.κ, F.occ (w ⊓ v) z + F.occ (w ⊔ v) z = F.occ w z + F.occ v z
  occ_reduce (X : Shape K) {A} (x : F.board.Cut A) :
    ∀ᵐ z ∂K.κ, F.occ ((F.reduce X).cut x) z = rk x * X.thick z
  occ_indep_reduce {X A B C} {f : Port A C} {g : Port B C} (h : f.Apart g)
      (x : (F.slot X).Cut A) (y : F.board.Cut B) :
    ∀ᵐ z ∂K.κ,
      F.occ ((F.slot X).push f x ⊓ (F.slot X).push g ((F.reduce X).cut y)) z =
        F.occ x z * rk y
  occ_into {Y X : Shape K} (h : Y.Starts X) {A} (w : (F.slot Y).Cut A) :
    ∀ᵐ z ∂K.κ, F.occ (F.into h w) z = F.occ w z
  occ_crop {Y X : Shape K} (h : Y.Starts X) {A} (w : (F.slot X).Cut A) :
    ∀ᵐ z ∂K.κ, Y.thick z = X.thick z →
      F.occ ((F.crop h).cut w) z = F.occ w z
  occ_push {X A B} (p : Port A B) (w : (F.slot X).Cut A) :
    ∀ᵐ z ∂K.κ, F.occ ((F.slot X).push p w) z = F.occ w z

  rk_reduce (X : Shape K) {A} (x : F.board.Cut A) :
    rk ((F.reduce X).cut x) = (F.slot X).rank * rk x
  /-- Vertical degree pays for single-reduction meet gains. -/
  charges_reduce {ι : Type} [Fintype ι] (s : Side) (X : ι → Shape K)
      (h : ∀ i, (X i).side = s) (ha : Pairwise fun i j => (X i).Apart (X j)) :
    (F.cost s).Charges (fun i => F.reduce (X i)) (fun i => (X i).mass)

end Surface
end OAI.NumberTheory.Langlands.GaloisReciprocity
