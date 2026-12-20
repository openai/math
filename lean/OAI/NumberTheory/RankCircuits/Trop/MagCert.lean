module

public import OAI.NumberTheory.RankCircuits.Trop.LinearCert

/-!
Farkas certificates for magnitude comparisons. After taking valuations,
each literal is a weak or strict linear inequality *modulo its scale*.
To certify inconsistency, we work modulo a judiciously chosen maximum scale →
get extra scale bounds by positive combinations → include more weak rows →
contradict every possibility for the scale attaining the maximum. Linearity
of these steps suffices for small certificates. We use packed vectors again,
this time encoding multiplicative identities.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Tropic.Mag

open OAI.NumberTheory.RankCircuits.Growth

variable {K : Type*} [Field K]

-- To share coordinates with linear certificates, assign a default unit to zero.
def unitOf (x : K) : Kˣ := by
  classical
  exact if h : x = 0 then 1 else Units.mk0 x h

private theorem unitOf_val {x : K} (h : x ≠ 0) : (unitOf x : K) = x := by
  rw [unitOf, dite_eq_right h]
  rfl

variable (k : Kit)

/-- g is a scale modulo G. -/
def Mark (G g : k.K) : Prop := scale g ≼ₐ[G] 1

def join (g h : k.K) : k.K := if scale g ≤ scale h then h else g

theorem rootMark (G : k.K) : Mark k G G := Grow.scale_self _

theorem twoMark (G : k.K) : Mark k G 2 := (Grow.scale_self 2).weaken

private theorem viaLe {G g h : k.K} (m : Mark k G h) (l : scale g ≤ scale h) :
    Mark k G g :=
  (Grow.of_abs_le (by simpa only [abs_of_pos (scale_pos (K := k.K) _)] using l)).trans m

theorem leftMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G g := by
  apply viaLe k m
  unfold join; split
  · assumption
  · exact le_rfl

theorem rightMark (G g h : k.K) (m : Mark k G (join k g h)) : Mark k G h := by
  apply viaLe k m
  unfold join; split
  · exact le_rfl
  · exact le_of_not_ge ‹_›

/-- g cannot be the maximal contender G. -/
def Out (G g : k.K) : Prop := g ≠ G

theorem joinOut (G g h : k.K) (l : Out k G g) (r : Out k G h) : Out k G (join k g h) := by
  unfold join; split <;> assumption

theorem finish (G : k.K) (p : Out k G G) : False := p rfl

variable (b : Basis k)

def Val (c : Pack) (x : k.K) : Prop :=
  ∃ u : k.Kˣ, (u : k.K) = x ∧
    Decode b.base (fun i => Additive.ofMul (unitOf (b.env i))) c (Additive.ofMul u)

section
variable {c d : Pack} {x y : k.K}

private theorem spotVal (h : Spot k b c x) (nz : x ≠ 0) : Val k b c x := by
  obtain ⟨i, rfl, rfl⟩ := h
  exact ⟨_,unitOf_val nz,Decode.spot _⟩

variable {k b}

private theorem Val.one : Val k b Pack.zero 1 := ⟨1,rfl,.nil _⟩

private theorem Val.mul (p : Val k b c x) (q : Val k b d y) :
    Val k b (c.plus d) (x*y) := by
  obtain ⟨u,rfl,h⟩ := p; obtain ⟨v,rfl,g⟩ := q
  exact ⟨u*v,rfl,h.plus g⟩

private theorem Val.inv (p : Val k b c x) : Val k b c.swap x⁻¹ := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u⁻¹,Units.val_inv_eq_inv_val _,h.swap⟩

private theorem Val.pow (p : Val k b c x) (n : Nat) : Val k b (c.times n) (x^n) := by
  obtain ⟨u,rfl,h⟩ := p
  exact ⟨u^n,Units.val_pow_eq_pow_val _ _,h.times n⟩

private theorem Val.eq_one (p : Val k b c x) (check : Checked k b c) : x = 1 := by
  obtain ⟨u,rfl,h⟩ := p
  have : u = 1 := Additive.ofMul.injective (h.eq_zero check)
  rw [this]; rfl

end

-- Exact monomial equalities.
def UnitEq (c : Pack) : Prop := Val k b c 1

theorem ofOne (c : Pack) (h : Spot k b c 1) : UnitEq k b c :=
  spotVal k b h one_ne_zero

theorem ofMul (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y)
    (z : k.K) (e : Pack) (hz : Spot k b e z) (h : x*y = z) (nz : z ≠ 0) :
    UnitEq k b ((c.plus d).plus e.swap) := by
  subst z
  obtain ⟨xn,yn⟩ := mul_ne_zero_iff.mp nz
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using ((spotVal k b hx xn).mul (spotVal k b hy yn)).mul (spotVal k b hz nz).inv

theorem ofInv (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : x⁻¹ = y) (nz : x ≠ 0) :
    UnitEq k b (c.plus d) := by
  subst y
  simpa only [UnitEq, mul_inv_cancel₀ nz]
    using (spotVal k b hx nz).mul (spotVal k b hy (inv_ne_zero nz))

theorem ofPow (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (n : Nat) (h : x^n = y) (nz : x ≠ 0) :
    UnitEq k b ((c.times n).plus d.swap) := by
  subst y
  have ny := pow_ne_zero n nz
  simpa only [UnitEq, mul_inv_cancel₀ ny]
    using ((spotVal k b hx nz).pow n).mul (spotVal k b hy ny).inv

theorem negUnit (c : Pack) (h : UnitEq k b c) : UnitEq k b c.swap := by
  simpa only [UnitEq, inv_one] using Val.inv h

variable (G : k.K)

/-- Lower bounded valuation mod G (logs, sign convention large positive). -/
def LB (c : Pack) : Prop := ∃ x : k.K, Val k b c x ∧ 1 ≼ₐ[G] x

theorem ofUnit (c : Pack) (h : UnitEq k b c) : LB k b G c :=
  ⟨_,h,.rfl⟩

theorem zero : LB k b G Pack.zero := ofUnit k b G _ Val.one

theorem plus (c : Pack) (p : LB k b G c) (d : Pack) (q : LB k b G d) :
    LB k b G (c.plus d) := by
  obtain ⟨x,hx,h⟩ := p; obtain ⟨y,hy,g⟩ := q
  exact ⟨_,hx.mul hy,by simpa using h.mul g⟩

theorem times (c : Pack) (p : LB k b G c) (n : Nat) : LB k b G (c.times n) := by
  obtain ⟨x,hx,h⟩ := p
  exact ⟨_,hx.pow n,by simpa using h.pow n⟩

theorem scaleLB (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) : LB k b G c := by
  refine ⟨_,spotVal k b hc (scale_pos g).ne',.of_abs_le ?_⟩
  rw [abs_one, abs_of_pos (scale_pos _)]
  exact one_le_two.trans (two_le_scale g)

theorem marked (g : k.K) (c : Pack) (hc : Spot k b c (scale g)) (m : Mark k G g) :
    LB k b G c.swap := by
  have nz := (scale_pos g).ne'
  refine ⟨_,(spotVal k b hc nz).inv,?_⟩
  simpa [mul_inv_cancel₀ nz] using Grow.mul m (Grow.refl (scale g)⁻¹)

private theorem ofGrow {x y : k.K} {c d : Pack} (hx : Spot k b c x)
    (hy : Spot k b d y) (h : x ≼ₐ[G] y) (nz : x ≠ 0) : LB k b G (d.plus c.swap) :=
  ⟨_,(spotVal k b hy (h.nonzero nz)).mul (spotVal k b hx nz).inv,
    by simpa [mul_inv_cancel₀ nz] using h.mul (Grow.refl x⁻¹)⟩

theorem weak (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : Cmp k g x y) (nz : x ≠ 0)
    (m : Mark k G g) : LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (Grow.mono_scale h m) nz

theorem strong (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0) :
    LB k b G (d.plus c.swap) :=
  ofGrow k b G hx hy (.of_abs_le (Much.abs_lt h).le) nz

-- Closure: if a monomial times a lower-bound monomial is 1, it is upper bounded.
private theorem upper {c d : Pack} {x : k.K} (hx : Val k b c x)
    (l : LB k b G d) (check : Checked k b (c.plus d)) : x ≼ₐ[G] 1 := by
  obtain ⟨_,hy,h⟩ := l
  simpa only [mul_one, (hx.mul hy).eq_one check] using (Grow.refl x).mul h

theorem forceMark (g : k.K) (c : Pack) (hc : Spot k b c (scale g))
    (d : Pack) (l : LB k b G d) (check : Checked k b (c.plus d)) : Mark k G g :=
  upper k b G (spotVal k b hc (scale_pos _).ne') l check

theorem forceOut (g : k.K) (x : k.K) (c : Pack) (hx : Spot k b c x)
    (y : k.K) (d : Pack) (hy : Spot k b d y) (h : ¬ Cmp k g y x) (nz : x ≠ 0)
    (e : Pack) (l : LB k b G e) (check : Checked k b ((d.plus c.swap).plus e)) :
    Out k G g := by
  intro he; subst g
  apply h
  have v := (spotVal k b hy (Much.nonzero h)).mul (spotVal k b hx nz).inv
  unfold Cmp
  simpa [mul_assoc, inv_mul_cancel₀ nz] using (upper k b G v l check).mul (Grow.refl x)

end OAI.NumberTheory.RankCircuits.Tropic.Mag
