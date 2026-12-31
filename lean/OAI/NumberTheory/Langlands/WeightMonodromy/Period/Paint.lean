module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Setup
public import OAI.NumberTheory.Langlands.TiltOfCp
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Paint

Coefficient ring for the two kinds of gates.
Over coefficient valuation ring O. Its first coordinate is used on an
away sheet; second, an integral Ainf tensor, on a p-adic sheet. Keeping
both avoids switches of coefficient rings.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime]
variable {E : Type} [Field E] [NumberField E]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {d : ℕ} (S : Sheet E G d)

namespace Paint

/-- Hidden carrier to keep unification cheap when assembling operators. -/
structure Model where
  carrier : Type
  [ring : CommRing carrier]
  iso : carrier ≃+* S.O × (S.O ⊗[ℤ] AinfC p)

opaque model : Model p S :=
  { carrier := S.O × (S.O ⊗[ℤ] AinfC p)
    iso := RingEquiv.refl _ }

end Paint

/-- The gate coefficient ring over S. -/
def Paint := (Paint.model p S).carrier

namespace Paint

instance : CommRing (Paint p S) := (model p S).ring

def equiv : Paint p S ≃+* S.O × (S.O ⊗[ℤ] AinfC p) :=
  (model p S).iso

/-- Ordinary coefficient, diagonal. -/
def ofO : S.O →+* Paint p S :=
  (equiv p S).symm.toRingHom.comp
    ((RingHom.id _).prod (Algebra.TensorProduct.includeLeft (S := ℤ)).toRingHom)

variable {p S}

/-- Projection for sheets away from p. -/
def away : Paint p S →+* S.O :=
  (RingHom.fst ..).comp (equiv p S).toRingHom

/-- Projection for sheets at p. -/
def adic : Paint p S →+* (S.O ⊗[ℤ] AinfC p) :=
  (RingHom.snd ..).comp (equiv p S).toRingHom

def pair (a : S.O) (b : S.O ⊗[ℤ] AinfC p) : Paint p S :=
  (equiv p S).symm (a, b)

/-- Ainf scalar, with away component set to zero; at p this component
does not matter. -/
def scalar (S : Sheet E G d) (x : AinfC p) : Paint p S :=
  pair 0 (1 ⊗ₜ[ℤ] x)

@[simp] lemma away_pair (a : S.O) (b : S.O ⊗[ℤ] AinfC p) : away (pair a b) = a := by
  simp [pair, away]

@[simp] lemma adic_pair (a : S.O) (b : S.O ⊗[ℤ] AinfC p) : adic (pair a b) = b := by
  simp [pair, adic]

@[simp] lemma adic_scalar (x : AinfC p) : adic (scalar S x) = 1 ⊗ₜ[ℤ] x :=
  adic_pair ..

@[simp] lemma away_ofO (a : S.O) : away (ofO p S a) = a :=
  away_pair ..

@[simp] lemma adic_ofO (a : S.O) : adic (ofO p S a) = a ⊗ₜ[ℤ] 1 :=
  adic_pair ..

/-! ### Ainf endomorphisms -/

variable (S)

def adicMap (f : AinfC p →+* AinfC p) :
    (S.O ⊗[ℤ] AinfC p) →+* S.O ⊗[ℤ] AinfC p :=
  (Algebra.TensorProduct.map (AlgHom.id ℤ S.O) f.toIntAlgHom).toRingHom

/-- Apply an endomorphism to the Ainf entries. -/
def map (f : AinfC p →+* AinfC p) : Paint p S →+* Paint p S :=
  (equiv p S).symm.toRingHom.comp (away.prod ((adicMap S f).comp adic))

variable {S}

lemma ext {x y : Paint p S} (ha : away x = away y) (hb : adic x = adic y) : x = y :=
  (equiv p S).injective (Prod.ext ha hb)

variable (f : AinfC p →+* AinfC p)

@[simp] lemma away_map (x : Paint p S) : away (map S f x) = away x :=
  away_pair ..

@[simp] lemma adic_map (x : Paint p S) : adic (map S f x) = adicMap S f (adic x) :=
  adic_pair ..

@[simp] lemma adicMap_tmul (a : S.O) (b : AinfC p) :
    adicMap S f (a ⊗ₜ[ℤ] b) = a ⊗ₜ[ℤ] f b := by
  simp [adicMap]

@[simp] lemma map_ofO (a : S.O) : map S f (ofO p S a) = ofO p S a := by
  apply ext <;> simp

@[simp] lemma away_scalar (b : AinfC p) : away (scalar S b) = 0 :=
  away_pair ..

@[simp] lemma map_scalar (b : AinfC p) : map S f (scalar S b) = scalar S (f b) := by
  apply ext <;> simp

lemma adicMap_comp (g : AinfC p →+* AinfC p) (b : S.O ⊗[ℤ] AinfC p) :
    adicMap S (f.comp g) b = adicMap S f (adicMap S g b) := by
  induction b with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => simp

lemma map_comp (g : AinfC p →+* AinfC p) (x : Paint p S) :
    map S (f.comp g) x = map S f (map S g x) := by
  apply ext <;> simp [adicMap_comp]

lemma map_id (x : Paint p S) : map S (RingHom.id _) x = x := by
  apply ext (away_map ..)
  rw [adic_map]
  induction adic x with
  | add _ _ hx hy => simp [hx, hy]
  | tmul => simp

end Paint

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
