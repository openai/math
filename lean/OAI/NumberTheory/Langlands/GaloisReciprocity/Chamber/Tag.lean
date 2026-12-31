module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Bank
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Hum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Port.PortSide
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.Adjoin
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Thermal tags

Marginal Gaussian laws and joint laws needed for the literal marker
bath and velocity calculations. A tag is heating or cooling a port.
All statements in this file are for the **physical** flags, not the
velocity signatures.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {S : Static} {A B C D : Alphabet}
  {s t u v w : ℝ}

open ProbabilityTheory

lemma Hum.run {R : Rack} {X : R.Flag A} (h : Hum X v) (p : Port A B) :
    Hum (R.run p X) v :=
  ⟨h.nonneg, (R.law_run p X).trans h.law⟩

lemma Hum.adjoin {R : Screen S} {X : R.Flag A} {Y : S.Flag B} (h : Hum X v) (k : Hum Y w) :
    Hum (R.adjoin X Y) (v+w) := by
  refine ⟨add_nonneg h.nonneg k.nonneg, ?_⟩
  rw [R.law_adjoin, h.law, k.law, Real.toNNReal_add h.nonneg k.nonneg]
  exact gaussianReal_conv_gaussianReal.trans (by rw [add_zero])

lemma Hum.lace {X : S.Flag A} {Y : S.Flag B} (h : Hum X v) (k : Hum Y w) :
    Hum (S.screen.adjoin X Y) (v+w) :=
  Hum.adjoin (R:=S.screen) h k

namespace Thermal

variable (T : Thermal S)

/-- Variance of one full heating tick. -/
def mass (A : Alphabet) : ℝ := T.rate * Real.log (Nat.card A)

lemma mass_nonneg (A) : 0 ≤ T.mass A :=
  mul_nonneg T.rate_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=A))))

lemma mass_gate (g : A.Gate B) : T.mass A = T.mass B := by
  unfold mass
  rw [Nat.card_congr g.toEquiv]

lemma mass_prod (A B) : T.mass (A.prod B) = T.mass A + T.mass B := by
  have c : Nat.card (A.prod B) = Nat.card A * Nat.card B := Nat.card_prod ..
  unfold mass
  rw [c, Nat.cast_mul, Real.log_mul, mul_add] <;>
    exact_mod_cast Nat.card_pos.ne'

lemma mass_le (p : Port A B) : T.mass A ≤ T.mass B := by
  obtain ⟨C,g,_⟩ := p.exists_gate
  rw [← T.mass_gate g, mass_prod]
  exact le_add_of_nonneg_right (T.mass_nonneg C)

lemma mass_trivial (A : Alphabet) [Subsingleton A] : T.mass A = 0 := by
  simp [mass]

lemma hum_heat (A t) : Hum (T.heat A t) (t^2 * T.mass A) :=
  ⟨mul_nonneg (sq_nonneg _) (T.mass_nonneg _), T.gaussian A t⟩

lemma heat_trivial (A : Alphabet) [Subsingleton A] (t) : T.heat A t = 0 :=
  Hum.eq_zero (by simpa only [mass_trivial, mul_zero] using T.hum_heat A t)

lemma hum_tag (p : Port A B) (t) : Hum (T.tag p t) (t^2 * T.mass A) :=
  (T.hum_heat A t).run p

lemma tag_trivial [Subsingleton A] (p : Port A B) (t) : T.tag p t = 0 := by
  rw [tag, heat_trivial, Rack.run_zero]

lemma run_tag (p : Port A B) (q : Port B C) (t) :
    S.run q (T.tag p t) = T.tag (p.trans q) t :=
  (S.run_trans p q _).symm

@[simp] lemma tag_gate (g : A.Gate B) (t) : T.tag g.port t = T.heat B t := T.gate g t

@[simp] lemma tag_refl (A t) : T.tag (.refl A) t = T.heat A t := S.run_refl _

lemma tag_pre (p : Port B C) (g : A.Gate B) (t) :
    T.tag (g.port.trans p) t = T.tag p t := by rw [← run_tag, tag_gate]; rfl

@[simp] lemma tag_zero (p : Port A B) : T.tag p 0 = 0 := by
  rw [tag, T.zero, Rack.run_zero]

lemma add_tag (p : Port A B) (s t) : T.tag p s + T.tag p t = T.tag p (s+t) := by
  rw [tag, tag, ← Rack.run_add, T.add]
  rfl

lemma pair_tag_self (p : Port A B) (s t) :
    (T.tag p s).pair (T.tag p t) = s * t * T.mass A := by
  apply (T.hum_tag p s).pair_of_add (T.hum_tag p t)
  rw [T.add_tag]
  convert T.hum_tag p (s+t) using 1
  ring

lemma scale_tag (p : Port A B) (t) (hs : 0 ≤ s) :
    (T.tag p t).scale s = T.tag p (s*t) := by
  have h := ((T.hum_tag p t).scale hs).pair_self
  rw [← mul_assoc, ← mul_pow] at h
  apply eq_of_pair_ge h (T.hum_tag _ _).pair_self
  rw [Score2.toScore_scale, Score.scale_pair _ _ hs, pair_tag_self]
  exact le_of_eq (by ring)

lemma scale_heat (A t) (hs : 0 ≤ s) :
    (T.heat A t).scale s = T.heat A (s*t) := by
  simpa only [tag_refl] using T.scale_tag (.refl A) t hs

lemma heat_prod (A B t) :
    T.heat (A.prod B) t = S.screen.adjoin (T.heat A t) (T.heat B t) := T.prod A B t

lemma tag_prod (p : Port A C) (q : Port B D) (t) :
    T.tag (p.prod q) t = S.screen.adjoin (T.tag p t) (T.tag q t) := by
  rw [tag, heat_prod]
  exact S.screen.run_prod_adjoin ..

lemma tag_pair {p : Port A C} {q : Port B C} (h : p.Apart q) (t) :
    T.tag h.pair t = T.tag p t + T.tag q t := by
  rw [tag, heat_prod]
  exact S.screen.run_adjoin _ _ h

lemma hum_tag_apart {p : Port A C} {q : Port B C} (h : p.Apart q) (s t) :
    Hum (T.tag p s + T.tag q t) (s^2 * T.mass A + t^2 * T.mass B) := by
  rw [show T.tag p s + T.tag q t = _ from (S.screen.run_adjoin (T.heat A s) (T.heat B t) h).symm]
  exact ((T.hum_heat ..).lace (T.hum_heat ..)).run _

lemma pair_tag_apart {p : Port A C} {q : Port B C} (h : p.Apart q) (s t) :
    (T.tag p s).pair (T.tag q t) = 0 := by
  apply (T.hum_tag p s).pair_of_add (T.hum_tag q t)
  simpa using T.hum_tag_apart h s t

lemma heat_add_tag_eq (g : (A.prod B).Gate C) (s t) :
    T.heat C s + T.tag ((.left A B : Port A _).trans g.port) t =
      S.run g.port (S.screen.adjoin (T.heat A (s+t)) (T.heat B s)) := by
  rw [← T.gate g s, ← run_tag, ← Rack.run_add, ← T.add, heat_prod]
  exact congrArg (S.run _) (S.screen.adjoin_add_left ..).symm

lemma hum_heat_tag (p : Port A B) (s t) :
    Hum (T.heat B s + T.tag p t)
      (s^2 * T.mass B + t^2 * T.mass A + 2 * (s * t * T.mass A)) := by
  obtain ⟨D,g,rfl⟩ := p.exists_gate
  rw [heat_add_tag_eq, ← T.mass_gate g, mass_prod]
  convert ((T.hum_heat A (s+t)).lace (T.hum_heat D s)).run (R:=S.toRack) g.port using 1
  ring

lemma pair_heat_tag (p : Port A B) (s t) :
    (T.heat B s).pair (T.tag p t) = s * t * T.mass A :=
  (T.hum_heat _ _).pair_of_add (T.hum_tag _ _) (T.hum_heat_tag p s t)

lemma hum_tag_trans (p : Port A B) (q : Port B C) (s t) :
    Hum (T.tag q s + T.tag (p.trans q) t)
      (s^2 * T.mass B + t^2 * T.mass A + 2 * (s * t * T.mass A)) := by
  rw [← run_tag, tag, ← Rack.run_add]
  exact (T.hum_heat_tag ..).run q

lemma pair_tag_trans (p : Port A B) (q : Port B C) (s t) :
    (T.tag q s).pair (T.tag (p.trans q) t) = s * t * T.mass A :=
  (T.hum_tag q s).pair_of_add (T.hum_tag _ _) (T.hum_tag_trans p q s t)

lemma tag_get (p q : Port A C) (ht : 0 ≤ t) (h : p.get = q.get) :
    T.tag p t = T.tag q t := T.ctrl p q h t ht

lemma tag_fibers (p : Port A C) (q : Port B C) (ht : 0 ≤ t)
    (h : ∀ x y, p.get x = p.get y ↔ q.get x = q.get y) :
    T.tag p t = T.tag q t := by
  obtain ⟨x⟩ := (inferInstance : Nonempty C)
  let g : A.Gate B :=
    ⟨{ toFun := fun a => q.get (p.put x a)
       invFun := fun b => p.get (q.put x b)
       left_inv := fun a =>
         ((h _ _).mpr (q.get_put x _)).trans (p.get_put x a)
       right_inv := fun b =>
         ((h _ _).mp (p.get_put x _)).trans (q.get_put x b) }, trivial⟩
  rw [← T.tag_pre q g]
  exact T.tag_get _ _ ht (funext fun y => (h _ _).mpr (q.get_put x _).symm)

private lemma cool (g : (A.prod B).Gate C) (t) :
    T.tag ((Port.left A B).trans g.port) t =
      T.heat C t + T.tag ((Port.right A B).trans g.port) (-t) := by
  rw [← T.gate g t, ← run_tag, ← run_tag, ← Rack.run_add, heat_prod]
  refine congrArg (S.run _) (Eq.trans ?_ (S.screen.adjoin_add_right ..))
  rw [T.add, add_neg_cancel, T.zero, Screen.adjoin_zero]
  rfl

private lemma fiber_right (g : (A.prod B).Gate C) (x y) :
    let p := (Port.left A B).trans g.port
    let q := (Port.right A B).trans g.port
    q.get x = q.get y ↔ p.put x (p.get y) = y := by
  simp only [Port.get_trans, Port.get_right, Port.get_port, Port.put_trans, Port.put_port,
    Port.put_left, Port.get_left]
  rw [← g.symm.toEquiv.injective.eq_iff]
  simp
  exact ⟨fun e => Prod.ext rfl e, fun e => (Prod.ext_iff.mp e).2⟩

lemma tag_orbits (p : Port A C) (q : Port B C) (ht : t ≤ 0)
    (h : ∀ x y, p.put x (p.get y) = y ↔ q.put x (q.get y) = y) :
    T.tag p t = T.tag q t := by
  obtain ⟨D,g,rfl⟩ := p.exists_gate
  obtain ⟨E,f,rfl⟩ := q.exists_gate
  rw [cool, cool _ f]
  exact congrArg (_ + ·) (T.tag_fibers _ _ (neg_nonneg.mpr ht) (fun x y =>
    (fiber_right ..).trans ((h x y).trans (fiber_right ..).symm)))

lemma hum_tag_off {p : Port A C} {q : Port B C} (h : p.Off q) (hs : 0 ≤ s) (t) :
    Hum (T.tag p s + T.tag q t) (s^2 * T.mass A + t^2 * T.mass B) := by
  obtain ⟨r,e,h⟩ := h.remake
  rw [← T.tag_get r p hs e]
  exact T.hum_tag_apart h s t

lemma pair_tag_off {p : Port A C} {q : Port B C} (h : p.Off q) (hs : 0 ≤ s) (t) :
    (T.tag p s).pair (T.tag q t) = 0 := by
  obtain ⟨r,e,h⟩ := h.remake
  rw [← T.tag_get r p hs e, pair_tag_apart _ h]

lemma tag_joint {p : Port A D} {q : Port B D} (h : p.Off q) (r : Port C D) (ht : 0 ≤ t)
    (hr : ∀ x y, r.get x = r.get y ↔ p.get x = p.get y ∧ q.get x = q.get y) :
    T.tag p t + T.tag q t = T.tag r t := by
  obtain ⟨u,e,h⟩ := h.remake
  rw [← T.tag_get u p ht e, ← tag_pair _ h]
  exact T.tag_fibers _ _ ht (fun x y => by
    rw [hr, Port.Apart.get_pair, Port.Apart.get_pair, e]
    exact Prod.ext_iff)

lemma hum_tag_nested (p : Port A C) (q : Port B C)
    (h : ∀ x y, q.get x = q.get y → p.get x = p.get y) (s) (ht : 0 ≤ t) :
    Hum (T.tag q s + T.tag p t)
      (s^2 * T.mass B + t^2 * T.mass A + 2 * (s * t * T.mass A)) := by
  obtain ⟨r,e⟩ := p.factor_get q h
  rw [← T.tag_get _ _ ht e]
  exact T.hum_tag_trans ..

lemma pair_tag_nested (p : Port A C) (q : Port B C)
    (h : ∀ x y, q.get x = q.get y → p.get x = p.get y) (s) (ht : 0 ≤ t) :
    (T.tag q s).pair (T.tag p t) = s * t * T.mass A :=
  (T.hum_tag ..).pair_of_add (T.hum_tag ..) (T.hum_tag_nested p q h s ht)

end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
