module

public import OAI.NumberTheory.ShaAV.Twist.Basic

/-!
# Operations on twists

Adapted from `ShaFiniteness.Descent.Class`.
-/

@[expose] public section
noncomputable section
namespace SAV.Twist

open OAI.NumberTheory.ShaFiniteness

variable {F K : Amb} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
variable {A : GAction F X} (T : Twist A) {p : Nat.Primes}

/-- Construct a twist from a cocycle with its smoothness and local-solubility data. -/
def ofCoc (A : GAction F X)
    (c : fixer F → X)
    (coc : ∀ g h, c (g*h) = c g + A.act g (c h))
    (smooth : ∃ K : Amb, NumberField K ∧ ∀ g : fixer F, Fixes g.val K → c g = 0)
    (ctr : ∀ {p : Nat.Primes}, Pad p → X)
    (cov : ∀ {p} (e e' : Pad p) (g : fixer F), (∀ z, ‖e' (g.val z)‖ = ‖e z‖) →
      c g + A.act g (ctr e) = ctr e')
    (fix : ∀ {p} (e : Pad p) (g : fixer F), Fixes g.val (padQ e) →
      c g + A.act g (ctr e) = ctr e) : Twist A where
  act g x := c g + A.act g x
  act_one x := by
    have : c 1 = 0 := by simpa using (coc 1 1).symm
    simp [this]
  act_mul g h x := by rw [coc, A.act_mul, A.act_add, add_assoc]
  act_add_auto g x y := by rw [A.act_add, add_assoc]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := smooth
    exact ⟨K, inferInstance, fun g hg => by change c g + _ = _; rw [h g hg, A.act_zero, add_zero]⟩
  ctr := ctr
  cov := cov
  defined_ctr := fix

lemma ofCoc_coc (c coc smooth ctr cov fix) :
    (ofCoc A c coc smooth ctr cov fix).coc = c :=
  funext fun g => by change c g + _ = _; rw [A.act_zero, add_zero]

/-- Trivial twist. -/
def trivial (A : GAction F X) : Twist A where
  toAction := A.toAction
  act_add_auto := A.act_add
  smooth_zero := A.smooth_zero
  ctr _ := 0
  cov _ _ g _ := A.act_zero g
  defined_ctr _ := A.defined_zero _

lemma trivial_coc : (trivial A).coc = 0 :=
  funext fun g => A.act_zero g

/-- Base change. -/
def rest (h : F ≤ K) : Twist (A.rest h) where
  toAction := T.toAction.rest h
  act_add_auto g := T.act_add_auto (incl h g)
  smooth_zero := T.smooth_zero.rest h
  ctr := T.ctr
  cov e e' g := T.cov e e' (incl h g)
  defined_ctr e := (T.defined_ctr e).rest h

lemma rest_coc (h : F ≤ K) (g) : (T.rest h).coc g = T.coc (incl h g) := rfl

lemma rest_ctr (h : F ≤ K) (e : Pad p) : (T.rest h).ctr e = T.ctr e := rfl

lemma Killed.rest {T : Twist A} {n} (k : T.Killed n) (h : F ≤ K) :
    (T.rest h).Killed n :=
  fun g => k (incl h g)

/-- Shift coordinates by a smooth point (and so the cocycle by its coboundary). -/
def shift (x : X) (hx : A.Smooth x) : Twist A where
  act g y := T.act g (y - x) + x
  act_one y := by rw [T.act_one, sub_add_cancel]
  act_mul g h y := by rw [T.act_mul, add_sub_cancel_right]
  act_add_auto g y z := by
    rw [add_sub_right_comm, T.act_add_auto, add_right_comm]
  smooth_zero := by
    obtain ⟨K, _, h⟩ := T.smooth_iff.mpr hx.neg
    exact ⟨K, inferInstance, fun g hg => by
      change T.act g (0 - x) + _ = _
      rw [zero_sub, h g hg, neg_add_cancel]⟩
  ctr e := T.ctr e + x
  cov e e' g h := by rw [add_sub_cancel_right, T.cov e e' g h]
  defined_ctr e g h := by
    change T.act g (_ - _) + _ = _
    rw [add_sub_cancel_right, T.defined_ctr e g h]

lemma shift_coc (x hx) : (T.shift x hx).coc = T.coc - A.boundary x :=
  funext fun g => by
    change T.act g (0 - x) + _ = T.coc g - (A.act g x - x)
    rw [zero_sub, act_apply, A.act_neg]
    abel

section Map

variable (B : GAction F Y) (f : X →+ Y) (hf : ∀ g x, f (A.act g x) = B.act g (f x))

/-- Push along an equivariant additive map. -/
def map : Twist B :=
  ofCoc B (fun g => f (T.coc g))
    (fun g h => by rw [coc_mul, map_add, hf])
    (by
      obtain ⟨K, _, h⟩ := T.smooth_zero
      exact ⟨K, inferInstance, fun g hg => by
        rw [show T.coc g = 0 from h g hg, map_zero]⟩)
    (fun e => f (T.ctr e))
    (fun e e' g h => by rw [← hf, ← map_add, ← act_apply, T.cov e e' g h])
    (fun e g h => by rw [← hf, ← map_add, ← act_apply, T.defined_ctr e g h])

lemma map_coc (g : fixer F) : (T.map B f hf).coc g = f (T.coc g) := by
  unfold map
  rw [ofCoc_coc]

lemma map_ctr (e : Pad p) : (T.map B f hf).ctr e = f (T.ctr e) := rfl

lemma map_act (g : fixer F) (x : X) : (T.map B f hf).act g (f x) = f (T.act g x) := by
  rw [act_apply, map_coc, ← hf, ← map_add, ← act_apply]

lemma Killed.map {T : Twist A} {n} (k : T.Killed n) : (T.map B f hf).Killed n :=
  fun g => by rw [map_coc, ← map_nsmul, k g, map_zero]

end Map

/-- Multiply a twist. -/
def scale (n : ℤ) : Twist A :=
  T.map A (n • AddMonoidHom.id X) (fun g x => (A.act_zsmul g n x).symm)

lemma scale_coc (n g) : (T.scale n).coc g = n • T.coc g := by
  unfold scale
  rw [map_coc]
  rfl

lemma scale_ctr (n) (e : Pad p) : (T.scale n).ctr e = n • T.ctr e := rfl

lemma scale_act (n g) (x : X) : (T.scale n).act g (n • x) = n • T.act g x := by
  rw [act_apply, scale_coc, A.act_zsmul, ← smul_add, ← act_apply]

lemma Killed.scale {T : Twist A} {n} (k : T.Killed n) (z) : (T.scale z).Killed n :=
  k.map A (z • AddMonoidHom.id X) (fun g x => (A.act_zsmul g z x).symm)

end SAV.Twist
