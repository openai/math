module
public import OAI.NumberTheory.RankCircuits.Square.RowPrice
public import OAI.NumberTheory.RankCircuits.NSA.Analytic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA
open scoped NumberField

/-- Arithmetic passes in this bundle when abstracting over
internal number fields. Most other ordinary-stage APIs can stick
to unbundled `{K} [Field K] [NumberField K] ...`. -/
structure StationField where
  K : Type
  [field : Field K]
  [nf : NumberField K]
  [gal : IsGalois ℚ K]

attribute [instance] StationField.field StationField.nf StationField.gal

abbrev NF := Hy StationField
abbrev HPri := Hy Nat.Primes

namespace NF
variable (k : NF)

@[internal] def K : Obj := ★(k.K)
@[internal] def O : Obj := ★(𝓞 k.K)
@[internal] def mat (I J : Obj) : Obj := ★(Matrix I J k.K)
@[internal] def Gal : Obj := ★(k.K ≃ₐ[ℚ] k.K)
@[internal] def arch : Obj := ★(Arch k.K)
@[internal] def fin (p : HPri) : Obj := ★(FinEmb k.K p)

instance : HFinite k.Gal := by standardize; infer_instance
instance : Nonempty k.Gal := by standardize; infer_instance
instance : HFinite k.arch := by standardize; infer_instance
instance (p : HPri) : HFinite (k.fin p) := by standardize; infer_instance

instance : Zero k.K := ⟨★(0)⟩
instance : One k.K := ⟨★(1)⟩
instance : Add k.K := ⟨fun x y => ★(x+y)⟩
instance : Sub k.K := ⟨fun x y => ★(x-y)⟩
instance : Neg k.K := ⟨fun x => ★(-x)⟩
instance : Mul k.K := ⟨fun x y => ★(x*y)⟩
instance : Inv k.K := ⟨fun x => ★(x⁻¹)⟩
instance : Div k.K := ⟨fun x y => ★(x/y)⟩

variable (I J : Obj)

instance : Zero (k.mat I J) := ⟨★(0)⟩
open Classical in
instance : One (k.mat I I) := ⟨★(1)⟩
instance : Add (k.mat I J) := ⟨fun x y => ★(x+y)⟩
instance : Sub (k.mat I J) := ⟨fun x y => ★(x-y)⟩
instance : Neg (k.mat I J) := ⟨fun x => ★(-x)⟩
instance : SMul k.K (k.mat I J) := ⟨fun x y => ★(x • y)⟩
instance (L : Obj) [h : HFinite J] : HMul (k.mat I J) (k.mat J L) (k.mat I L) :=
  ⟨fun x y => ★(letI := h; letI := Fintype.ofFinite J; x*y)⟩

variable {k I J}

instance : CoeFun (k.mat I J) (fun _ => I → J → k.K) where
  coe A i j := ★(A i j)

@[internal] def scalar (I : Obj) (x : k.K) : k.mat I I := x • 1
@[internal] def Whole (x : k.K) := ★(IsIntegral ℤ x)
@[internal] def home (x : k.K) : ℝˢ := ★(house x)
@[internal] def OK (A : k.mat I J) := ★(Integral A)
@[internal] def ht (A : k.mat I J) : ℝˢ := ★(rowHt A)
@[internal] def price (A : k.mat I J) : ℝˢ := ★(rowPrice A)
@[internal] def total {P : Obj} (f : P ⟶ᵢ k.mat I J) : ℝˢ := ★(commonPrice f)

@[internal] def Full [h : HFinite I] (A : k.mat I I) :=
  ★(letI := h; letI := Fintype.ofFinite I; Function.Injective A.mulVec)

variable (k) in
@[internal] def nz (n : ℤˢ) : k.K := ★((n: k.K))
variable (k) in
@[internal] def nn (n : ℕˢ) : k.K := ★((n: k.K))

theorem price_nonneg [i : HFinite I] [j : HFinite J] (A : k.mat I J) : 0 ≤ price A := by
  standardize with i j; exact rowPrice_nonneg _

theorem price_mul [i : HFinite I] [j : HFinite J] {L : Obj} [l : HFinite L]
    (A : k.mat I J) (B : k.mat J L) :
    price (A * B) ≤ price A + price B := by
  standardize with i j l
  let := Fintype.ofFinite J
  exact rowPrice_mul ..

end NF

end OAI.NumberTheory.RankCircuits.Square
