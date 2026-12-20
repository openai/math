module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Pt

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

structure Lagoon (F k : Type*) [Field F] [Field k] where
  Res : F → k → Prop
  unique' : ∀ {x a b}, Res x a → Res x b → a = b
  one : Res 1 1
  sub' : ∀ {x y a b}, Res x a → Res y b → Res (x-y) (a-b)
  mul' : ∀ {x y a b}, Res x a → Res y b → Res (x*y) (a*b)
  huge_inv : ∀ {x}, (¬∃ a, Res x a) → Res x⁻¹ 0

namespace Lagoon

variable {F k : Type*} [Field F] [Field k] (v : Lagoon F k)

def Bdd (x : F) := ∃ a, v.Res x a

variable {x y u : F} {a b : k}

lemma zero : v.Res 0 0 := by simpa only [sub_self] using v.sub' v.one v.one

lemma transfer (h : x = y) (hx : v.Res x a) (hy : v.Res y b) : a = b :=
  v.unique' (h ▸ hx) hy

lemma huge_ne (h : ¬v.Bdd x) : x ≠ 0 := by rintro rfl; exact h ⟨_,v.zero⟩

namespace Res
variable {v}

lemma unique (h : v.Res x a) (h' : v.Res x b) : a = b := v.unique' h h'
lemma ne (h : v.Res x a) (ha : a ≠ 0) : x ≠ 0 := fun e => ha (v.transfer e h v.zero)
lemma bdd (h : v.Res x a) : v.Bdd x := ⟨_,h⟩

lemma sub (hx : v.Res x a) (hy : v.Res y b) : v.Res (x-y) (a-b) := v.sub' hx hy
lemma mul (hx : v.Res x a) (hy : v.Res y b) : v.Res (x*y) (a*b) := v.mul' hx hy

lemma neg (h : v.Res x a) : v.Res (-x) (-a) := by simpa only [zero_sub] using v.zero.sub h
lemma add (hx : v.Res x a) (hy : v.Res y b) : v.Res (x+y) (a+b) := by
  simpa only [sub_neg_eq_add] using hx.sub hy.neg

lemma pow (h : v.Res x a) (n : ℕ) : v.Res (x^n) (a^n) := by
  induction n with
  | zero => simpa using v.one
  | succ n ih => simpa only [pow_succ] using ih.mul h

lemma inv (h : v.Res x a) (ha : a ≠ 0) : v.Res x⁻¹ a⁻¹ := by
  have H : v.Bdd x⁻¹ := by
    by_contra hn; exact ha (h.unique (by simpa using v.huge_inv hn))
  obtain ⟨b,hb⟩ := H
  have hab := v.transfer (mul_inv_cancel₀ (h.ne ha)) (h.mul hb) v.one
  rwa [inv_eq_of_mul_eq_one_right hab]

lemma div (hx : v.Res x a) (hy : v.Res y b) (hb : b ≠ 0) : v.Res (x/y) (a/b) := by
  simpa only [div_eq_mul_inv] using hx.mul (hy.inv hb)

lemma small_mul (hx : v.Res x 0) (hy : v.Bdd y) : v.Res (x*y) 0 := by
  obtain ⟨_,h⟩ := hy; simpa using hx.mul h

lemma sum {ι : Type*} {s : Finset ι} {f : ι → F} {g : ι → k}
    (h : ∀ i ∈ s, v.Res (f i) (g i)) : v.Res (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using v.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end Res

lemma natCast (n : ℕ) : v.Res n n := by
  induction n with
  | zero => simpa using v.zero
  | succ n ih => simpa using ih.add v.one

lemma ofNat (n : ℕ) [n.AtLeastTwo] : v.Res ofNat(n) ofNat(n) := v.natCast n

lemma bdd_zero : v.Bdd 0 := v.zero.bdd
lemma bdd_one : v.Bdd 1 := v.one.bdd
lemma bdd_natCast (n : ℕ) : v.Bdd n := (v.natCast n).bdd
lemma bdd_ofNat (n : ℕ) [n.AtLeastTwo] : v.Bdd ofNat(n) := (v.ofNat n).bdd

namespace Bdd
variable {v}

lemma add (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x+y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.add hy).bdd

lemma mul (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x*y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.mul hy).bdd

lemma sub (hx : v.Bdd x) (hy : v.Bdd y) : v.Bdd (x-y) := by
  obtain ⟨_,hx⟩ := hx; obtain ⟨_,hy⟩ := hy; exact (hx.sub hy).bdd

lemma neg (hx : v.Bdd x) : v.Bdd (-x) := by
  obtain ⟨_,hx⟩ := hx; exact hx.neg.bdd

lemma pow (hx : v.Bdd x) (n : ℕ) : v.Bdd (x^n) := by
  obtain ⟨_,hx⟩ := hx; exact (hx.pow n).bdd

lemma mul_small (hx : v.Bdd x) (hy : v.Res y 0) : v.Res (x*y) 0 :=
  mul_comm y x ▸ hy.small_mul hx

end Bdd

lemma quadratic (hx : v.Bdd x) (hy : v.Bdd y) (h : u^2 + x*u = y) : v.Bdd u := by
  by_contra hn
  have hu := v.huge_ne hn
  have hi := v.huge_inv hn
  have e : 1+x*u⁻¹ = y*u⁻¹*u⁻¹ := by rw [← h]; field_simp
  have H := v.transfer e (v.one.add (hx.mul_small hi)) ((hy.mul_small hi).small_mul hi.bdd)
  simp at H

lemma quadratic_small (hx : v.Res x 0) (hy : v.Res y 0) (h : u^2 + x*u = y) :
    v.Res u 0 := by
  obtain ⟨b,hb⟩ := v.quadratic hx.bdd hy.bdd h
  have : b = 0 := by simpa using v.transfer h ((hb.pow 2).add (hx.mul hb)) hy
  exact this ▸ hb

/-- Discharge ring-operation reduction (`Res`) goals. -/
scoped macro "lagoon_res" : tactic =>
  `(tactic| focus with_reducible_and_instances (repeat' first
    | assumption
    | apply Res.mul
    | apply Res.add
    | apply Res.pow
    | apply Res.sub
    | apply Res.neg
    | apply zero
    | apply one
    | apply natCast
    | apply ofNat))

/-- Discharge ring-operation boundedness goals. -/
scoped macro "lagoon_bdd" : tactic =>
  `(tactic| focus with_reducible_and_instances (repeat' first
    | assumption
    | apply Bdd.mul
    | apply Bdd.add
    | apply Bdd.pow
    | apply Bdd.sub
    | apply Bdd.neg
    | apply bdd_zero
    | apply bdd_one
    | apply bdd_natCast
    | apply bdd_ofNat))

open WeierstrassCurve
variable {E : WeierstrassCurve F} {D : WeierstrassCurve k}

/-- The coefficients reduce. -/
structure Coast (E : WeierstrassCurve F) (D : WeierstrassCurve k) : Prop where
  a₁ : v.Res E.a₁ D.a₁
  a₂ : v.Res E.a₂ D.a₂
  a₃ : v.Res E.a₃ D.a₃
  a₄ : v.Res E.a₄ D.a₄
  a₆ : v.Res E.a₆ D.a₆

namespace Coast
variable {v}

lemma of_map {R : Type*} [CommRing R] (A : WeierstrassCurve R)
    (f : R →+* F) (g : R →+* k) (h : ∀ x, v.Res (f x) (g x)) :
    v.Coast (A.map f) (A.map g) :=
  ⟨h _, h _, h _, h _, h _⟩

lemma equation (c : v.Coast E D) (he : E.toAffine.Equation x y)
    (hx : v.Res x a) (hy : v.Res y b) : D.toAffine.Equation a b := by
  cases c
  exact (Affine.equation_iff ..).mpr (v.transfer ((Affine.equation_iff ..).mp he)
    (by lagoon_res) (by lagoon_res))

lemma disc (c : v.Coast E D) : v.Res E.Δ D.Δ := by
  cases c
  have h₂ : v.Res E.b₂ D.b₂ := by unfold b₂; lagoon_res
  have h₄ : v.Res E.b₄ D.b₄ := by unfold b₄; lagoon_res
  have h₆ : v.Res E.b₆ D.b₆ := by unfold b₆; lagoon_res
  have h₈ : v.Res E.b₈ D.b₈ := by unfold b₈; lagoon_res
  unfold Δ
  lagoon_res

lemma elliptic (c : v.Coast E D) [D.IsElliptic] : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (c.disc.ne D.isUnit_Δ.ne_zero)⟩

end Coast
end Lagoon
end OAI.NumberTheory.RankCircuits.XL.Reef
