module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Law

/-!
# Orders on fractions
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open FundamentalCurve Sites
@[expose] public section

variable {k : Type} [CommRing k] {R : Type} [Ring R] [Algebra k R]
variable {A S : Type} [CommRing A] [CommRing S] [Algebra k A] [Algebra k S]

/-- `x` represents fraction `u` for algebra A observed in R.
Only require denominator invertible in S, not R. -/
def Cashes (f : A →ₐ[k] R) (g : A →ₐ[k] S) (x : R) (u : S) : Prop :=
  ∃ a b : A, IsUnit (g b) ∧ x * f b = f a ∧ u * g b = g a

namespace Cashes

variable {f : A →ₐ[k] R} {g : A →ₐ[k] S} {x y : R} {u v : S}

lemma map (a) : Cashes f g (f a) (g a) :=
  ⟨a, 1, by simp, by simp, by simp⟩

lemma one : Cashes f g 1 1 := by simpa using map (f := f) (g := g) 1

lemma mul (hx : Cashes f g x u) (hy : Cashes f g y v) :
    Cashes f g (x*y) (u*v) := by
  obtain ⟨a,b,hb,hx,hu⟩ := hx
  obtain ⟨c,d,hd,hy,hv⟩ := hy
  refine ⟨a*c,b*d,by rw [map_mul]; exact hb.mul hd,?_,?_⟩
  · rw [mul_comm b, map_mul, mul_assoc, ← mul_assoc y, hy, ← map_mul, mul_comm c,
      map_mul, ← mul_assoc, hx, map_mul]
  · rw [map_mul, mul_mul_mul_comm u, hu, hv, map_mul]


lemma eq (hu : Cashes f g x u) (hv : Cashes f g x v)
    (hf : Function.Injective f) : u = v := by
  obtain ⟨a,b,hb,hx,hu⟩ := hu
  obtain ⟨c,d,hd,hy,hv⟩ := hv
  have h : a*d = c*b := hf (by rw [map_mul,map_mul,← hx,← hy,mul_assoc,mul_assoc,← map_mul,
    mul_comm b,map_mul])
  apply (hb.mul hd).mul_right_cancel
  rw [← mul_assoc,hu,mul_comm (g b),← mul_assoc,hv,← map_mul,h,map_mul]

end Cashes

variable {D : Display k} {P : Type} [AddCommGroup P] [Lattice P]

def OrderSale (L : Orders D P) (X : D.Test) (s : L.S)
    (f : X.base.unop →ₐ[k] R) (x : R) (p : P) : Prop :=
  ∃ u, Cashes f (L.inc s X).hom x u ∧ ∃ q ≥ p, L.Bound s q X u

namespace OrderSale

variable {L : Orders D P} {X : D.Test} {s : L.S}
variable {f : X.base.unop →ₐ[k] R} {x y : R} {p q : P}

lemma mono (h : OrderSale L X s f x p) (he : q ≤ p) :
    OrderSale L X s f x q :=
  let ⟨u,hx,_,hp,hu⟩ := h
  ⟨u,hx,_,he.trans hp,hu⟩

variable [Module ℝ P] [L.Law]

lemma map (a) : OrderSale L X s f (f a) 0 :=
  ⟨_, Cashes.map a, _, le_rfl, Orders.Bound.inc a⟩

lemma one : OrderSale L X s f 1 0 := by rw [← map_one f]; exact map _

lemma mul [IsOrderedAddMonoid P] (h : OrderSale L X s f x p) (k : OrderSale L X s f y q) :
    OrderSale L X s f (x*y) (p+q) :=
  let ⟨_,hx,_,hp,hu⟩ := h
  let ⟨_,hy,_,hq,hv⟩ := k
  ⟨_,hx.mul hy,_,add_le_add hp hq,hu.mul hv⟩

lemma test (hf : Function.Injective f) (hp : L.Fits s p) {e} (he : L.Fits s e)
    (h : OrderSale L X s f x (p-e)) (k : OrderSale L X s f y (-p-e))
    (hy : x * y = 1) :
    ∃ u, L.Test s X 1 p e u ∧ Cashes f (L.inc s X).hom x u.val := by
  obtain ⟨u,hx,_,hp',hu⟩ := h
  obtain ⟨v,hv,_,hq,hv'⟩ := k
  have h : u*v = 1 := (hx.mul hv).eq (by rw [hy]; exact .one) hf
  refine ⟨⟨u,v,h,mul_comm v u |>.trans h⟩, ⟨hp,he,?_,?_⟩,hx⟩
  · rw [one_smul]
    exact hu.mono (hp.sub he) hp'
  · rw [one_smul]
    exact hv'.mono (hp.neg.sub he) hq

end OrderSale

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
