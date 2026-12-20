module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Holim
public import OAI.NumberTheory.Transcendence.Geo.Cx.Path
import Mathlib.Tactic.Abel

/-!
# Derived limit: shorthand and projections

Wrapper for Cx.holim (countable homotopy limit), with cup products. In particular, accessors for
the two coordinates of a cochain at a level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open Cx
universe u v w

/-- Inverse sequence of complexes. -/
structure Inverse where
  slot : ℕ → Cx.{u}
  step : ∀ n, slot (n+1) ⟶ₖ slot n

namespace Inverse

variable {A : Inverse.{u}} {B : Inverse.{v}} {C : Inverse.{w}}
variable {i j : ℤ} {R S : Type*} [Ring R] [Ring S]

/-- Homotopy limit. -/
@[implicit_reducible] def total (A : Inverse) := Cx.holim A.step

def proj (A : Inverse) (n : ℕ) : A.total ⟶ₖ A.slot n := holim.π _ _

/-- Main coordinate, projection. -/
def top (n : ℕ) : A.total.E i →+ (A.slot n).E i := (A.proj n).f _

/-- Composite with transition. -/
def tail (n : ℕ) : A.total.E i →+ (A.slot n).E i :=
  ((A.step n).f _).comp (top (n+1))

/-- Secondary coordinate. -/
def edge (n : ℕ) : A.total.E i →+ (A.slot n).E (i-1) :=
  (pi.eval n).comp fiber.snd

def make (A : Inverse) (x : ∀ n, (A.slot n).E i) (y : ∀ n, (A.slot n).E (i-1)) :
    A.total.E i :=
  (x, y)

@[simp] lemma top_make (x y) (n) : top n (A.make (i := i) x y) = x n := rfl

@[simp] lemma edge_make (x y) (n) : edge n (A.make (i := i) x y) = y n := rfl

lemma eq (x y : A.total.E i) (h : ∀ n, top n x = top n y) (k : ∀ n, edge n x = edge n y) :
    x = y :=
  Prod.ext (funext h) (funext k)

lemma tail_def (x : A.total.E i) (n) :
    tail n x = (A.step n).f _ (top (n+1) x) := rfl

@[simp] lemma top_d (h : i+1 = j) (x : A.total.E i) (n) :
    top n (A.total.d h x) = (A.slot n).d h (top n x) := rfl

@[simp] lemma tail_d (h : i+1 = j) (x : A.total.E i) (n) :
    tail n (A.total.d h x) = (A.slot n).d h (tail n x) :=
  ((A.step n).comm h _).symm

@[simp] lemma edge_d (h : i+1 = j) (x : A.total.E i) (n) :
    edge n (A.total.d h x) =
      (A.slot n).reindex (by omega) (top n x - tail n x) -
      (A.slot n).d (by omega) (edge n x) := by
  obtain rfl : i = j-1 := by omega
  rfl

lemma d_edge {x : A.total.E i} (hx : A.total.Cycle x) (n) :
    (A.slot n).d (sub_add_cancel i 1) (edge n x) = top n x - tail n x := by
  have := edge_d rfl x n
  apply Eq.symm
  rw [hx.d_zero, map_zero, eq_comm, sub_eq_zero] at this
  simpa using congrArg ((A.slot n).reindex (show _ = i by omega)) this

/-! ## Scalars -/

class Linear (A : Inverse) (R : Type*) [Ring R] [∀ n, (A.slot n).Scalar R] : Prop where
  step_linear (n) : (A.step n).Linear R

section

variable [∀ n, (A.slot n).Scalar R] [A.Linear R]

instance : A.total.Scalar R := by
  haveI : Fact ((holim.diff A.step).Linear R) := ⟨pi.linear_lift fun n =>
    (pi.linear_π _).sub ((Linear.step_linear n).comp (pi.linear_π _))⟩
  exact inferInstanceAs ((fiber (holim.diff A.step)).Scalar R)

@[simp] lemma top_smul (n) (r : R) (x : A.total.E i) :
    top n (r • x) = r • top n x := rfl

@[simp] lemma edge_smul (n) (r : R) (x : A.total.E i) :
    edge n (r • x) = r • edge n x := rfl

@[simp] lemma tail_smul (n) (r : R) (x : A.total.E i) :
    tail n (r • x) = r • tail n x :=
  Linear.step_linear n _ r _

lemma proj_linear (n) : (A.proj n).Linear R := fun _ _ _ => rfl

end

/-! ## Maps -/

@[ext]
structure Hom (A : Inverse) (B : Inverse) where
  app (n : ℕ) : A.slot n ⟶ₖ B.slot n
  comm (n) : (B.step n).comp (app (n+1)) = (app n).comp (A.step n)

def homId (A : Inverse) : A.Hom A where
  app _ := .id _
  comm _ := rfl

namespace Hom

def total (f : A.Hom B) : A.total ⟶ₖ B.total :=
  holim.map _ _ f.app f.comm

lemma qiso (f : A.Hom B) (hf : ∀ n, (f.app n).Qiso) : f.total.Qiso :=
  holim.qiso_map _ _ _ _ hf

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C where
  app n := (g.app n).comp (f.app n)
  comm n := by
    rw [← Cx.Hom.comp_assoc, g.comm, Cx.Hom.comp_assoc, f.comm]
    rfl

@[simp] lemma app_comp (g : B.Hom C) (f : A.Hom B) (n) :
    (g.comp f).app n = (g.app n).comp (f.app n) := rfl

@[simp] lemma total_comp (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).total = g.total.comp f.total := rfl

variable (f : A.Hom B)

lemma proj_total (n) :
    (B.proj n).comp f.total = (f.app n).comp (A.proj n) := rfl

@[simp] lemma top_total (n) (x : A.total.E i) :
    top n (f.total.f _ x) = (f.app n).f _ (top n x) := rfl

@[simp] lemma edge_total (n) (x : A.total.E i) :
    edge n (f.total.f _ x) = (f.app n).f _ (edge n x) := rfl

@[simp] lemma tail_total (n) (x : A.total.E i) :
    tail n (f.total.f _ x) = (f.app n).f _ (tail n x) :=
  congrArg (fun φ => φ.f i (top (n+1) x)) (f.comm n)

lemma semilinear [∀ n, (A.slot n).Scalar R] [A.Linear R]
    [∀ n, (B.slot n).Scalar S] [B.Linear S] {σ : R →+* S}
    (h : ∀ n, (f.app n).Semilinear σ) : f.total.Semilinear σ := by
  intro i r x
  apply eq
  · intro n; exact h n i r (top n x)
  · intro n; exact h n _ r (edge n x)

end Hom

@[simp] lemma app_homId (n) : A.homId.app n = .id _ := rfl

@[simp] lemma total_homId : A.homId.total = .id _ := rfl

lemma total_comp_eq {f : A.Hom B} {g : B.Hom C} {h : A.Hom C}
    (e : ∀ n, (g.app n).comp (f.app n) = h.app n) :
    g.total.comp f.total = h.total := by
  rw [← Hom.total_comp, Hom.ext (x := g.comp f) (y := h) (funext e)]

lemma total_square {D : Inverse}
    {f : A.Hom B} {g : B.Hom D} {f' : A.Hom C} {g' : C.Hom D}
    (e : ∀ n, (g.app n).comp (f.app n) = (g'.app n).comp (f'.app n)) :
    g.total.comp f.total = g'.total.comp f'.total :=
  total_comp_eq (h := g'.comp f') e

/-! ## Augmentations -/

structure Cone (X : Cx) (A : Inverse) where
  app (n : ℕ) : X ⟶ₖ A.slot n
  comm (n) : (A.step n).comp (app (n+1)) = app n

namespace Cone

variable {X : Cx} (f : Cone X A)

def total : X ⟶ₖ A.total :=
  holim.lift _ f.app f.comm

lemma proj_total (n) :
    (A.proj n).comp f.total = f.app n := rfl

@[simp] lemma top_total (n) (x : X.E i) :
    top n (f.total.f _ x) = (f.app n).f _ x := rfl

@[simp] lemma edge_total (n) (x : X.E i) :
    edge n (f.total.f _ x) = 0 := rfl

@[simp] lemma tail_total (n) (x : X.E i) :
    tail n (f.total.f _ x) = (f.app n).f _ x :=
  congrArg (fun φ => φ.f i x) (f.comm n)

lemma semilinear [X.Scalar R] [∀ n, (A.slot n).Scalar S] [A.Linear S] {σ : R →+* S}
    (h : ∀ n, (f.app n).Semilinear σ) : f.total.Semilinear σ := by
  intro i r x
  apply eq
  · intro n; exact h n i r x
  · intro n; rw [edge_total, edge_smul, edge_total, smul_zero]

lemma square {Y : Cx} {f : Cone X A} {g : Cone Y B} {a : X ⟶ₖ Y} {b : A.Hom B}
    (h : ∀ n, (b.app n).comp (f.app n) = (g.app n).comp a) :
    b.total.comp f.total = g.total.comp a := by
  apply Cx.Hom.ext
  intro i x
  apply eq
  · intro n; exact congrArg (fun φ => φ.f i x) (h n)
  · simp

end Cone

/-! ## Pairings -/

structure Pair (A : Inverse) (B : Inverse) (C : Inverse) where
  app (n : ℕ) : Pairing (A.slot n) (B.slot n) (C.slot n)
  maps (n) : (app (n+1)).Maps (app n) (A.step n) (B.step n) (C.step n)

namespace Pair

variable (P : Pair A B C)
variable {k : ℤ}

def edgeTerm (n : ℕ) (h : i+j = k) (x : A.total.E i) (y : B.total.E j) :
    (C.slot n).E (k-1) :=
  (P.app n).f (by omega) (edge n x) (top n y) +
  sign i • (P.app n).f (by omega) (tail n x) (edge n y)

def op (h : i+j = k) :
    A.total.E i →+ B.total.E j →+ C.total.E k :=
  biAdd (fun x y => C.make
    (fun n => (P.app n).f h (top n x) (top n y))
    (fun n => P.edgeTerm n h x y))
    (by
      intros
      apply eq
      · simp
      · intro n
        simpa [edgeTerm, smul_add] using add_add_add_comm _ _ _ _)
    (by
      intros
      apply eq
      · simp
      · intro n
        simpa [edgeTerm, smul_add] using add_add_add_comm _ _ _ _)

@[simp] lemma top_op (n) (h : i+j = k) (x y) :
    top n (P.op h x y) = (P.app n).f h (top n x) (top n y) := rfl

@[simp] lemma tail_op (n) (h : i+j = k) (x y) :
    tail n (P.op h x y) = (P.app n).f h (tail n x) (tail n y) :=
  P.maps n h (top _ x) (top _ y)

@[simp] lemma edge_op (n) (h : i+j = k) (x y) :
    edge n (P.op h x y) = P.edgeTerm n h x y := rfl

/-- Ordered cup product: in the edge term the left factor of bidegree
`(0,i)` comes from the tail level there. -/
def total : Pairing A.total B.total C.total where
  f := P.op
  leibniz {i j k i' j' k'} h hi hj hk x y := by
    apply eq
    · simp [Pairing.leibniz _ h hi hj hk]
    intro n
    subst i' j'
    simp [edgeTerm]
    rw [Pairing.leibniz _ _ (show _ = i+1-1 by omega) rfl,
        Pairing.leibniz _ _ rfl (show _ = j+1-1 by omega)]
    simp
    abel

lemma maps_proj (n) :
    P.total.Maps (P.app n) (A.proj n) (B.proj n) (C.proj n) :=
  fun _ _ _ _ _ _ => rfl

lemma total_f (h : i+j = k) : P.total.f h = P.op h := rfl

lemma maps_total {A' : Inverse} {B' : Inverse} {C' : Inverse}
    (Q : Pair A' B' C') {f : A.Hom A'} {g : B.Hom B'} {h : C.Hom C'}
    (m : ∀ n, (P.app n).Maps (Q.app n) (f.app n) (g.app n) (h.app n)) :
    P.total.Maps Q.total f.total g.total h.total := by
  intro i j k e x y
  apply eq
  · intro n
    exact m n e (top n x) (top n y)
  intro n
  simp [total_f, edgeTerm]
  rw [m n, m n]

lemma maps_cone {X : Cx} {Y : Cx} {Z : Cx} (Q : Pairing X Y Z)
    {f : Cone X A} {g : Cone Y B} {h : Cone Z C}
    (m : ∀ n, Q.Maps (P.app n) (f.app n) (g.app n) (h.app n)) :
    Q.Maps P.total f.total g.total h.total := by
  intro i j k e x y
  apply eq
  · intro n
    exact m n e x y
  · simp [total_f, edgeTerm]

lemma assoc {A' : Inverse} {B' : Inverse} {C' : Inverse}
    (Q : Pair C A' C') (L : Pair B A' B') (M : Pair A B' C')
    (h : ∀ n, (P.app n).Assoc (Q.app n) (L.app n) (M.app n)) :
    P.total.Assoc Q.total L.total M.total := by
  intro i j k ij jk t e g u x y z
  apply eq
  · intro n
    exact h n e g u (top n x) (top n y) (top n z)
  intro n
  subst ij
  simp [total_f, edgeTerm, smul_add, sign_add, mul_smul]
  rw [h n _ g,
      h n _ (show _ = jk-1 by omega),
      h n _ (show _ = jk-1 by omega),
      add_assoc]

lemma bilinear
    [∀ n, (A.slot n).Scalar R] [A.Linear R]
    [∀ n, (B.slot n).Scalar R] [B.Linear R]
    [∀ n, (C.slot n).Scalar R] [C.Linear R]
    (h : ∀ n, (P.app n).Bilinear R) : P.total.Bilinear R where
  left := by
    intro i j k e r x y
    apply eq
    · intro n; exact (h n).left e r (top n x) (top n y)
    intro n
    simp [total_f, edgeTerm, smul_add]
    rw [(h n).left, (h n).left, smul_comm (sign i)]
  right := by
    intro i j k e r x y
    apply eq
    · intro n; exact (h n).right e r (top n x) (top n y)
    intro n
    simp [total_f, edgeTerm, smul_add]
    rw [(h n).right, (h n).right, smul_comm (sign i)]

lemma dga (P : Pair A A A) (x : ∀ n, (A.slot n).E 0)
    (hx : ∀ n, (A.step n).f 0 (x (n+1)) = x n)
    (h : ∀ n, (P.app n).DGA (x n)) :
    P.total.DGA (A.make x 0) where
  assoc := P.assoc P P P (fun n => (h n).assoc)
  cycle_one := by
    apply eq
    · intro n
      exact (h n).cycle_one.d_zero rfl
    · intro n
      simp only [edge_d, top_make, tail_def, hx, sub_self, map_zero, edge_make, Pi.zero_apply]
  one_mul := by
    intro i y
    apply eq
    · intro n
      exact (h n).one_mul (top n y)
    intro n
    simp only [total_f, edge_op, edgeTerm, edge_make, Pi.zero_apply, map_zero, tail_def, top_make]
    simp [hx, (h n).one_mul]
  mul_one := by
    intro i y
    apply eq
    · intro n
      exact (h n).mul_one (top n y)
    intro n
    simp only [total_f, edge_op, edgeTerm, edge_make, Pi.zero_apply, map_zero, top_make]
    simp [(h n).mul_one]

/-! ## Graded symmetry -/

lemma same_H (Q : Pair A B C)
    (s : ∀ n, Pairing.Homotopy (P.app n) (Q.app n))
    (hs : ∀ n, (s (n+1)).Maps (s n) (A.step n) (B.step n) (C.step n))
    (e : i+j = k) (x y) :
    P.total.H e x y = Q.total.H e x y := by
  let D : Inverse := ⟨fun n => (C.slot n).path, fun n => path.map (C.step n)⟩
  let M : Pair A B D :=
    ⟨fun n => (s n).toPath, fun n => (hs n).toPath (P.maps n) (Q.maps n)⟩
  let p : D.Hom C := ⟨fun _ => path.π₁ _, fun _ => rfl⟩
  let q : D.Hom C := ⟨fun _ => path.π₂ _, fun _ => rfl⟩
  let c : C.Hom D := ⟨fun _ => path.const _, fun n => by dsimp [D]; ext <;> simp⟩
  have eq : p.total.H k = q.total.H k := by
    ext z
    obtain ⟨z,rfl⟩ := (c.qiso (fun _ => path.qiso_const) k).surjective z
    rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply (q.total.H k),
      ← Cx.Hom.comp_H, ← Cx.Hom.comp_H]
    rfl
  have h := (M.maps_total P (f := A.homId) (g := B.homId) (h := p)
    (by intro n i j k e x y; rfl)).H e x y
  have h' := (M.maps_total Q (f := A.homId) (g := B.homId) (h := q)
    (by intro n i j k e x y; rfl)).H e x y
  rw [eq] at h
  simpa using h.symm.trans h'

def flip : Pair B A C where
  app n := (P.app n).flip
  maps n := (P.maps n).flip

lemma top_flip (n) (e : i+j = k) (x y) :
    top n (P.flip.total.flip.f e x y) = (P.app n).f e (top n x) (top n y) := by
  simp [total_f, flip, mul_comm j i]

lemma edge_flip (n) (e : i+j = k) (x y) :
    edge n (P.flip.total.flip.f e x y) =
      sign i • (P.app n).f (by omega) (top n x) (edge n y) +
      (P.app n).f (by omega) (edge n x) (tail n y) := by
  simp [total_f, edgeTerm, flip, smul_add, sub_mul, mul_sub, sign_sub,
    mul_comm j i, mul_smul]
  rw [smul_comm (sign j) (sign (i*j)), sign_smul_sign_smul, sign_smul_sign_smul]

lemma H_eq_flip (e : i+j = k) :
    P.total.H e = P.flip.total.flip.H e := by
  apply H_ext
  intro x hx
  apply H_ext
  intro y hy
  rw [Pairing.H_cl _ e hx hy, Pairing.H_cl _ e hx hy,
      cl_eq_cl (Pairing.cycle _ e hx hy) (Pairing.cycle _ e hx hy)]
  refine ⟨C.make 0 (fun n => sign i • (P.app n).f (by omega) (edge n x) (edge n y)), ?_⟩
  apply eq
  · intro n
    rw [map_sub, top_flip]
    simp [total_f]
  intro n
  rw [edge_d, edge_make, tail_def, top_make, top_make, Pi.zero_apply, Pi.zero_apply,
    map_zero, sub_self, map_zero, map_zsmul,
    Pairing.leibniz _ _ (sub_add_cancel i 1) (sub_add_cancel j 1),
    d_edge hx, d_edge hy, map_sub (edge n), edge_flip]
  simp [total_f, edgeTerm, smul_sub]
  abel

lemma comm (P : Pair A A C)
    (s : ∀ n, Pairing.Homotopy (P.app n) (P.app n).flip)
    (hs : ∀ n, (s (n+1)).Maps (s n) (A.step n) (A.step n) (C.step n))
    (e : i+j = k) (x y) :
    P.total.H e x y = sign (i*j) • P.total.H (by omega) y x := by
  rw [P.H_eq_flip e, Pairing.flip_H_apply, P.same_H P.flip s hs _ y x]

end Pair
end Inverse

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
