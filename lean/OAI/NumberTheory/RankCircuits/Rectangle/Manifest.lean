/- Changed for OAI.NumberTheory.EllipticRank: station trial signatures. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Guards
public import OAI.NumberTheory.RankCircuits.Place.Frobenius

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace NF
open Classical
variable (k : NF) (P Q I : Obj)

section
local notation "A" => (P ⟶ᵢ k.mat I I)

instance : Zero A := ⟨★(0)⟩
instance : One A := ⟨★(1)⟩
instance : Add A := ⟨fun x y => ★(x+y)⟩
instance : Sub A := ⟨fun x y => ★(x-y)⟩
instance : Neg A := ⟨fun x => ★(-x)⟩
instance : SMul k.K A := ⟨fun x y => ★(x • y)⟩
instance [h : HFinite I] : Mul A :=
  ⟨fun x y => ★(letI := h; letI := Fintype.ofFinite I; x*y)⟩

end

section
local notation "A" => (P ⟶ᵢ Q ⟶ᵢ k.mat I I)

instance : Zero A := ⟨★(0)⟩
instance : One A := ⟨★(1)⟩
instance : Add A := ⟨fun x y => ★(x+y)⟩
instance : Sub A := ⟨fun x y => ★(x-y)⟩
instance : Neg A := ⟨fun x => ★(-x)⟩
instance : SMul k.K A := ⟨fun x y => ★(x • y)⟩
instance [h : HFinite I] : Mul A :=
  ⟨fun x y => ★(letI := h; letI := Fintype.ofFinite I; x*y)⟩

end

/-- Log-root local contribution. -/
@[internal] def diff (p : HPrime) : ℝˢ := ★(diffLog k.K p)

/-- Integral at all places over p. -/
@[internal] def IntegralAt (p : HPrime) {I J} (A : k.mat I J) :=
  ★(∀ (v : FinEmb k.K p) i j, ‖v (A i j)‖ ≤ 1)

/-- If the low branch is σ, this is the one at frequency p^e
times as high (for an unramified prime). -/
@[internal] def asHigh {p : HPrime} (v : k.fin p) (e : ℕˢ) (σ : k.Gal) : k.Gal :=
  ★((frobeniusAt v)^e * σ)

end NF

namespace Params
variable (z : Params)

/-- Branch matrix family. -/
abbrev branch : NSA.Obj := Arr z.k.Gal z.mat

/-- Prime-local branch matrix family; may vary by embedding (entries still in the field). -/
abbrev localMat (p : HPrime) : NSA.Obj := Arr (z.k.fin p) z.branch

/-- Constant on all branches (vertical). -/
@[internal] def vert (A : z.mat) : z.branch := ★(fun _ => A)

/-- Same branch assignment at all worlds. -/
@[internal] def atPrime (p : HPrime) (A : z.branch) : z.localMat p := ★(fun _ => A)

@[internal] def scalar (c : z.k.K) : z.mat := c • 1

/-- Scalar p^e matrix. -/
@[internal] def powMat (p : HPrime) (e : ℤˢ) : z.mat :=
  z.scalar ★((p.val : _) ^ e)

/-- Price (signed) of iterative p-multiplication. -/
@[internal,trop_unfold] def fare (p : HPrime) (e : ℤˢ) : ℝˢ := e * p.log / (z.n : ℝˢ)

/-- Height and price are normalized by n. -/
@[internal] def ht (A : z.mat) : ℝˢ := NF.ht A / z.n
/-- Matrix price (normalized scalar-clearance cost). -/
@[internal] def price (A : z.mat) : ℝˢ := NF.price A / z.n
/-- Branch family height. -/
@[internal] def htB (A : z.branch) : ℝˢ := ★(⨆ i, rowHt (A i)) / z.n
/-- Family price (single clearing scalar). -/
@[internal] def priceB (A : z.branch) : ℝˢ := NF.total A / z.n

/-- Integral matrix. -/
@[internal] def OK (A : z.mat) := NF.OK A
/-- Global integrality on each branch. -/
@[internal] def OkB (A : z.branch) := ∀ σ, z.OK (A σ)
/-- Full rank. -/
@[internal] def Full (A : z.mat) := NF.Full A

/-- Locally integral (each color at its own place). -/
@[internal] def OkLocal {p : HPrime} (A : z.localMat p) :=
  ★[k := z.k](∀ (v : FinEmb k.K p) (σ : k.K ≃ₐ[ℚ] k.K) i j, ‖v (σ (A v σ i j))‖ ≤ 1)

/-- Moderate price. -/
@[trop_unfold] def Cheap (A : z.mat) := z.d.Mod (z.price A)
/-- Moderate family price. -/
@[trop_unfold] def CheapB (A : z.branch) := z.d.Mod (z.priceB A)

/-- Section arrow condition. -/
structure Pass (x y : ℝˢ) (A : z.mat) : Prop where
  left : z.Width x
  right : z.Width y
  ok : z.OK A
  covers : x + z.ht A ≤ₐ[z.sharp.v] y

@[trop_trigger ht] theorem ht_nonneg (A : z.mat) : 0 ≤ z.ht A := by
  unfold ht
  apply div_nonneg _ (by trop)
  standardize; exact rowHt_nonneg _

@[trop_trigger price] theorem price_nonneg (A : z.mat) : 0 ≤ z.price A :=
  div_nonneg (NF.price_nonneg _) (by trop)

@[trop_trigger priceB] theorem priceB_nonneg (A : z.branch) : 0 ≤ z.priceB A := by
  apply div_nonneg _ (by trop)
  have i := z.finite
  standardize with i
  exact commonPrice_nonneg _

@[trop_trigger htB] theorem htB_nonneg (A : z.branch) : 0 ≤ z.htB A := by
  apply div_nonneg _ (by trop)
  standardize
  exact Real.iSup_nonneg (fun _ => rowHt_nonneg _)

theorem price_le {A : z.mat} (h : z.OK A) : z.price A ≤ z.ht A := by
  apply div_le_div_of_nonneg_right _ (by trop)
  standardize with h; exact h.rowPrice_le

theorem priceB_le {A : z.branch} (h : z.OkB A) : z.priceB A ≤ z.htB A := by
  apply div_le_div_of_nonneg_right _ (by trop)
  standardize with h
  apply commonPrice_le
  intro i
  exact (h i).clear.mono <| le_ciSup (Set.finite_range (fun i => rowHt (A i))).bddAbove i

@[simp] theorem vert_apply (A : z.mat) (σ) : z.vert A σ = A := by standardize; rfl
@[simp] theorem atPrime_apply (p) (A : z.branch) (v) : z.atPrime p A v = A := by standardize; rfl

@[simp] theorem okB_vert (A : z.mat) : z.OkB (z.vert A) ↔ z.OK A := by
  standardize; simp

@[simp] theorem priceB_vert (A : z.mat) : z.priceB (z.vert A) = z.price A := by
  standardize; rw [commonPrice_const]

@[simp] theorem htB_vert (A : z.mat) : z.htB (z.vert A) = z.ht A := by
  standardize; rw [ciSup_const]

@[simp] theorem cheapB_vert (A : z.mat) : z.CheapB (z.vert A) ↔ z.Cheap A := by
  unfold CheapB Cheap
  rw [priceB_vert]

theorem Pass.cheap {z} {x y : ℝˢ} {A} (h : Pass z x y A) : z.Cheap A := by
  trop [h.left, h.right, h.covers, z.price_le h.ok]

end Params
end OAI.NumberTheory.RankCircuits.Square
