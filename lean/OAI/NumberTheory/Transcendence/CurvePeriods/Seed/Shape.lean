module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The four-site external interface for P6

Tensor arrays, local maps, restrictions, in coordinates. We work over arbitrary
commutative semirings (eventually polynomial rings). The parameterization of restriction
maps is used for universal-coefficient arguments: all local entries independently
variable.

This is just a convenience wrapper keyed to sites W, A, B, C. For pricing we'll
use the common Tensor library (ShapePrice).

* `Shape`: format. `T : X.Idx → R`: tensor of shape X.
* `Shape.act`: apply tuple of local maps (in `X.Local Y R`).
* `Shape.Res T U` when T can realize U (U is a restriction of T).
* `Shape.tmul`: tensor product grouping at the sites, on shape `X.prod Y`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

structure Shape where
  W : Type
  A : Type
  B : Type
  C : Type
  [finW : Fintype W]
  [finA : Fintype A]
  [finB : Fintype B]
  [finC : Fintype C]

namespace Shape

attribute [instance] finW finA finB finC

abbrev Idx (X : Shape) := X.W × X.A × X.B × X.C

abbrev Param (X Y : Shape) :=
  X.W × Y.W ⊕ X.A × Y.A ⊕ X.B × Y.B ⊕ X.C × Y.C

abbrev Local (X Y : Shape) (R : Type) := X.Param Y → R

variable {X Y Z X' Y' Z' : Shape} {R S : Type}

namespace Local

/-- Assemble a family of local maps from four matrices (indexed input, output). -/
def mk (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R) :
    X.Local Y R :=
  Sum.elim (Function.uncurry w) <| Sum.elim (Function.uncurry a) <|
    Sum.elim (Function.uncurry b) (Function.uncurry c)

def w (p : X.Local Y R) (i : X.W) (j : Y.W) : R :=
  p (.inl (i, j))

def a (p : X.Local Y R) (i : X.A) (j : Y.A) : R :=
  p (.inr (.inl (i, j)))

def b (p : X.Local Y R) (i : X.B) (j : Y.B) : R :=
  p (.inr (.inr (.inl (i, j))))

def c (p : X.Local Y R) (i : X.C) (j : Y.C) : R :=
  p (.inr (.inr (.inr (i, j))))

section
variable (w : X.W → Y.W → R) (a : X.A → Y.A → R) (b : X.B → Y.B → R) (c : X.C → Y.C → R)

@[simp] theorem w_mk : (mk w a b c).w = w := rfl
@[simp] theorem a_mk : (mk w a b c).a = a := rfl
@[simp] theorem b_mk : (mk w a b c).b = b := rfl
@[simp] theorem c_mk : (mk w a b c).c = c := rfl
end

end Local

section act

variable [CommSemiring R]

def Local.kernel (p : X.Local Y R) (x : X.Idx) (y : Y.Idx) : R :=
  p.w x.1 y.1 * p.a x.2.1 y.2.1 * p.b x.2.2.1 y.2.2.1 * p.c x.2.2.2 y.2.2.2

def act (p : X.Local Y R) (T : X.Idx → R) (y : Y.Idx) : R :=
  ∑ x, T x * p.kernel x y

def Res (T : X.Idx → R) (U : Y.Idx → R) : Prop :=
  ∃ p : X.Local Y R, U = act p T

section map
variable [CommSemiring S] (f : R →+* S) (p : X.Local Y R) (T : X.Idx → R)

theorem map_kernel (x y) : f (p.kernel x y) = Local.kernel (f ∘ p) x y := by
  simp only [Local.kernel, map_mul]
  rfl

theorem map_act (y) : f (act p T y) = act (f ∘ p) (f ∘ T) y := by
  simp only [act, map_sum, map_mul, map_kernel, Function.comp_apply]

theorem Res.map {T : X.Idx → R} {U : Y.Idx → R} (h : Res T U) :
    Res (f ∘ T) (f ∘ U) := by
  obtain ⟨q, rfl⟩ := h
  exact ⟨_, funext (map_act f q T)⟩

end map

/-- Composition; left map applied first. -/
def Local.thenMap (p : X.Local Y R) (q : Y.Local Z R) : X.Local Z R :=
  .mk
    (fun i k => ∑ j, p.w i j * q.w j k)
    (fun i k => ∑ j, p.a i j * q.a j k)
    (fun i k => ∑ j, p.b i j * q.b j k)
    (fun i k => ∑ j, p.c i j * q.c j k)

private theorem pair_factor {I J : Type} [Fintype I] [Fintype J] (f : I → R) (g : J → R) :
    (∑ i, f i) * ∑ j, g j = ∑ p : I × J, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_mul_sum]

theorem Local.kernel_thenMap (p : X.Local Y R) (q : Y.Local Z R)
    (x : X.Idx) (z : Z.Idx) :
    (p.thenMap q).kernel x z = ∑ y, p.kernel x y * q.kernel y z := by
  simp only [kernel, thenMap, w_mk, a_mk, b_mk, c_mk]
  rw [mul_assoc, mul_assoc, pair_factor, pair_factor, pair_factor]
  refine Finset.sum_congr rfl fun y _ => ?_
  ac_rfl

theorem act_thenMap (p : X.Local Y R) (q : Y.Local Z R) (T : X.Idx → R) :
    act (p.thenMap q) T = act q (act p T) := by
  funext z
  simp only [act, Local.kernel_thenMap, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

theorem Res.trans {T : X.Idx → R} {U : Y.Idx → R} {V : Z.Idx → R}
    (h : Res T U) (h' : Res U V) : Res T V := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := h'
  exact ⟨_, (act_thenMap p q T).symm⟩

open Classical in
/-- Local selector from each leg to a source leg value, with a weight. -/
theorem res_select (T : X.Idx → R)
    (w : Y.W → X.W) (kw : Y.W → R)
    (a : Y.A → X.A) (ka : Y.A → R)
    (b : Y.B → X.B) (kb : Y.B → R)
    (c : Y.C → X.C) (kc : Y.C → R) :
    Res T (fun y : Y.Idx =>
      T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2) *
        (kw y.1 * ka y.2.1 * kb y.2.2.1 * kc y.2.2.2)) := by
  let p : X.Local Y R := .mk
    (fun i j => if i = w j then kw j else 0)
    (fun i j => if i = a j then ka j else 0)
    (fun i j => if i = b j then kb j else 0)
    (fun i j => if i = c j then kc j else 0)
  refine ⟨p, funext fun y => Eq.symm ?_⟩
  simp [act, Fintype.sum_prod_type, Local.kernel, p, ite_mul, mul_ite]

theorem res_pull {T : X.Idx → R} {U : Y.Idx → R}
    (w : Y.W → X.W) (a : Y.A → X.A) (b : Y.B → X.B) (c : Y.C → X.C)
    (h : ∀ y : Y.Idx, U y = T (w y.1, a y.2.1, b y.2.2.1, c y.2.2.2)) : Res T U := by
  rw [show U = _ from funext h]
  simpa only [mul_one] using
    res_select T (Y := Y) w (fun _ => 1) a (fun _ => 1) b (fun _ => 1) c (fun _ => 1)

theorem res_refl (T : X.Idx → R) : Res T T :=
  res_pull id id id id (fun _ => rfl)

end act

/-- Joint external format (product with legs paired). -/
abbrev prod (X Y : Shape) : Shape :=
  ⟨X.W × Y.W, X.A × Y.A, X.B × Y.B, X.C × Y.C⟩

/-- Interpret a joint assignment as a pair. -/
def split (X Y : Shape) : (X.prod Y).Idx ≃ X.Idx × Y.Idx where
  toFun z :=
    ((z.1.1, z.2.1.1, z.2.2.1.1, z.2.2.2.1),
     (z.1.2, z.2.1.2, z.2.2.1.2, z.2.2.2.2))
  invFun p :=
    ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), (p.1.2.2.1, p.2.2.2.1), (p.1.2.2.2, p.2.2.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

def pair (x : X.Idx) (y : Y.Idx) : (X.prod Y).Idx :=
  (split X Y).symm (x, y)

def tmul [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (z : (X.prod Y).Idx) : R :=
  T (split X Y z).1 * U (split X Y z).2

@[simp] theorem tmul_pair [Mul R] (T : X.Idx → R) (U : Y.Idx → R) (x y) :
    tmul T U (pair x y) = T x * U y := rfl

theorem sum_pair [AddCommMonoid R] (f : (X.prod Y).Idx → R) :
    ∑ z, f z = ∑ x, ∑ y, f (pair x y) := by
  rw [← (split X Y).symm.sum_comp f, Fintype.sum_prod_type]
  rfl

theorem card_prod_idx (X Y : Shape) :
    Fintype.card (X.prod Y).Idx = Fintype.card X.Idx * Fintype.card Y.Idx := by
  rw [Fintype.card_congr (split X Y), Fintype.card_prod]

section
variable [CommSemiring R]

def Local.parallel (p : X.Local X' R) (q : Y.Local Y' R) :
    (X.prod Y).Local (X'.prod Y') R :=
  .mk
    (fun i j => p.w i.1 j.1 * q.w i.2 j.2)
    (fun i j => p.a i.1 j.1 * q.a i.2 j.2)
    (fun i j => p.b i.1 j.1 * q.b i.2 j.2)
    (fun i j => p.c i.1 j.1 * q.c i.2 j.2)

theorem Local.kernel_parallel (p : X.Local X' R) (q : Y.Local Y' R) (x y x' y') :
    (p.parallel q).kernel (pair x y) (pair x' y') = p.kernel x x' * q.kernel y y' := by
  simp only [kernel, parallel, w_mk, a_mk, b_mk, c_mk]
  ac_rfl

theorem pair_induction {motive : (X.prod Y).Idx → Prop} (z) (h : ∀ x y, motive (pair x y)) :
    motive z :=
  h (split X Y z).1 (split X Y z).2

theorem act_parallel (p : X.Local X' R) (q : Y.Local Y' R)
    (T : X.Idx → R) (U : Y.Idx → R) :
    act (p.parallel q) (tmul T U) = tmul (act p T) (act q U) := by
  funext z
  induction z using pair_induction with
  | _ x y =>
    rw [tmul_pair]
    unfold act
    rw [Fintype.sum_mul_sum, sum_pair]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [tmul_pair, Local.kernel_parallel]
    ac_rfl

theorem Res.prod {T : X.Idx → R} {U : Y.Idx → R}
    {T' : X'.Idx → R} {U' : Y'.Idx → R}
    (h : Res T T') (k : Res U U') :
    Res (tmul T U) (tmul T' U') := by
  obtain ⟨p, rfl⟩ := h
  obtain ⟨q, rfl⟩ := k
  exact ⟨_, (act_parallel p q T U).symm⟩

variable (T : X.Idx → R) (U : Y.Idx → R) (V : Z.Idx → R)

theorem res_comm : Res (tmul T U) (tmul U T) :=
  res_pull Prod.swap Prod.swap Prod.swap Prod.swap
    (fun _ => mul_comm _ _)

theorem res_assoc : Res (tmul (tmul T U) V) (tmul T (tmul U V)) :=
  res_pull
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun x => ((x.1, x.2.1), x.2.2))
    (fun _ => (mul_assoc _ _ _).symm)

theorem res_assoc' : Res (tmul T (tmul U V)) (tmul (tmul T U) V) :=
  res_pull
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun x => (x.1.1, x.1.2, x.2))
    (fun _ => mul_assoc _ _ _)

theorem map_tmul [CommSemiring S] (f : R →+* S) :
    f ∘ tmul T U = tmul (f ∘ T) (f ∘ U) :=
  funext (fun _ => map_mul f _ _)

end

abbrev unitFmt : Shape := ⟨Unit, Unit, Unit, Unit⟩

theorem card_unitFmt : Fintype.card unitFmt.Idx = 1 := by
  change Fintype.card (Unit × Unit × Unit × Unit) = _
  simp

section
variable [CommSemiring R] (T : X.Idx → R)

def one : unitFmt.Idx → R := fun _ => 1

theorem res_unit : Res (tmul T one) T :=
  res_pull (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ())) (fun x => (x, ()))
    (fun _ => (mul_one _).symm)

theorem res_unit' : Res T (tmul T one) :=
  res_pull Prod.fst Prod.fst Prod.fst Prod.fst
    (fun _ => mul_one _)

end

section pi
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev pi (D : I → Shape) : Shape where
  W := ∀ i, (D i).W
  A := ∀ i, (D i).A
  B := ∀ i, (D i).B
  C := ∀ i, (D i).C

def splitPi (D : I → Shape) : (pi D).Idx ≃ (∀ i, (D i).Idx) where
  toFun z i := (z.1 i, z.2.1 i, z.2.2.1 i, z.2.2.2 i)
  invFun z :=
    (fun i => (z i).1, fun i => (z i).2.1, fun i => (z i).2.2.1, fun i => (z i).2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem card_pi_idx (D : I → Shape) :
    Fintype.card (pi D).Idx = ∏ i, Fintype.card (D i).Idx := by
  rw [Fintype.card_congr (splitPi D), Fintype.card_pi]

variable [CommSemiring R] {D D' : I → Shape}

def tpi (T : ∀ i, (D i).Idx → R) (z : (pi D).Idx) : R :=
  ∏ i, T i (splitPi D z i)

def Local.prodPi (p : ∀ i, (D i).Local (D' i) R) : (pi D).Local (pi D') R :=
  .mk
    (fun x y => ∏ i, (p i).w (x i) (y i))
    (fun x y => ∏ i, (p i).a (x i) (y i))
    (fun x y => ∏ i, (p i).b (x i) (y i))
    (fun x y => ∏ i, (p i).c (x i) (y i))

theorem Local.kernel_prodPi (p : ∀ i, (D i).Local (D' i) R)
    (x : (pi D).Idx) (y : (pi D').Idx) :
    (prodPi p).kernel x y = ∏ i, (p i).kernel (splitPi _ x i) (splitPi _ y i) := by
  simp only [kernel, Finset.prod_mul_distrib]; rfl

theorem act_prodPi (p : ∀ i, (D i).Local (D' i) R)
    (T : ∀ i, (D i).Idx → R) :
    act (Local.prodPi p) (tpi T) = tpi (fun i => act (p i) (T i)) := by
  funext y
  simp only [tpi, act, Local.kernel_prodPi]
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (splitPi D) _ _ (fun x => ?_)
  exact Finset.prod_mul_distrib.symm

theorem res_pi {T : ∀ i, (D i).Idx → R} {T' : ∀ i, (D' i).Idx → R}
    (h : ∀ i, Res (T i) (T' i)) :
    Res (tpi T) (tpi T') := by
  choose p hp using h
  rw [show T' = _ from funext hp, ← act_prodPi]
  exact ⟨_, rfl⟩

theorem map_tpi [CommSemiring S] (f : R →+* S) (T : ∀ i, (D i).Idx → R) :
    f ∘ tpi T = tpi (fun i => f ∘ T i) :=
  funext (fun _ => map_prod f _ _)

end pi

end Shape
end OAI.NumberTheory.Transcendence.CurvePeriods
