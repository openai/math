module

public import Mathlib.Topology.OpenPartialHomeomorph.Composition
public import OAI.NumberTheory.Transcendence.Arcs.Surface.Defs
public import OAI.NumberTheory.Transcendence.Curves.Punctured
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.PathCocycle

/-!
# Cocycles and periods as modules

Basic API for both path-cocycle types (all endpoints and marked endpoints).
Coboundaries, extension to arbitrary endpoints. No continuity here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs.Surface

open Curves (πpath)
open Topology Filter Set

namespace Cocycle

variable {X : Type*} [TopologicalSpace X] {A A' R : Type*} [AddCommGroup A] [AddCommGroup A']

@[ext] lemma ext {u v : Cocycle X A}
    (h : ∀ {x y} (p : πpath x y), u.ev p = v.ev p) : u = v := by
  cases u; cases v; congr; funext x y p; exact h p

instance : Zero (Cocycle X A) where
  zero := ⟨fun _ => 0, fun _ _ => (add_zero _).symm⟩

instance : Add (Cocycle X A) where
  add u v := ⟨fun p => u.ev p + v.ev p, fun p q => by
    rw [u.trans, v.trans]
    exact add_add_add_comm ..⟩

instance : Neg (Cocycle X A) where
  neg u := ⟨fun p => -u.ev p, fun p q => by rw [u.trans, neg_add]⟩

instance : Sub (Cocycle X A) where
  sub u v := ⟨fun p => u.ev p - v.ev p, fun p q => by
    rw [u.trans, v.trans]
    exact add_sub_add_comm ..⟩

instance [DistribSMul R A] : SMul R (Cocycle X A) where
  smul c u := ⟨fun p => c • u.ev p, fun p q => by rw [u.trans, smul_add]⟩

instance : AddCommGroup (Cocycle X A) :=
  Function.Injective.addCommGroup (fun u x y p => @u.ev x y p)
    (fun _ _ h => ext fun p => congr($h _ _ p))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semiring R] [Module R A] : Module R (Cocycle X A) :=
  Function.Injective.module R ⟨⟨fun u x y p => @u.ev x y p, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => ext fun p => congr($h _ _ p))
    (fun _ _ => rfl)

variable {x y : X} (u v : Cocycle X A) (p : πpath x y)

@[simp] lemma zero_ev : (0 : Cocycle X A).ev p = 0 := rfl
@[simp] lemma add_ev : (u + v).ev p = u.ev p + v.ev p := rfl
@[simp] lemma neg_ev : (-u).ev p = -u.ev p := rfl
@[simp] lemma sub_ev : (u - v).ev p = u.ev p - v.ev p := rfl
@[simp] lemma smul_ev [DistribSMul R A] (a : R) : (a • u).ev p = a • u.ev p := rfl

def evLinear (S : Type*) [Semiring S] [Module S A]
    (p : πpath x y) : Cocycle X A →ₗ[S] A where
  toFun w := w.ev p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sum_ev {ι : Type*} (s : Finset ι) (f : ι → Cocycle X A) :
    (∑ i ∈ s, f i).ev p = ∑ i ∈ s, (f i).ev p := by
  classical
  induction s using Finset.induction <;> simp [*]

@[simp] lemma refl : u.ev (.refl x) = 0 := by
  simpa using u.trans (.refl x) (.refl x)

@[simp] lemma symm : u.ev p.symm = -u.ev p := by
  have h := u.trans p.symm p
  simpa [eq_neg_iff_add_eq_zero] using h.symm

variable {F : Type*} [FunLike F A A'] [AddMonoidHomClass F A A']

def map (f : F) : Cocycle X A' where
  ev p := f (u.ev p)
  trans p q := by rw [u.trans, map_add]

@[simp] lemma map_ev (f : F) : (u.map f).ev p = f (u.ev p) := rfl

def re (z : Cocycle X ℂ) : Cocycle X ℝ := z.map Complex.reAddGroupHom

def im (z : Cocycle X ℂ) : Cocycle X ℝ := z.map Complex.imAddGroupHom

def ofReal (r : Cocycle X ℝ) : Cocycle X ℂ := r.map Complex.ofRealHom

def complex (r s : Cocycle X ℝ) : Cocycle X ℂ :=
  r.ofReal + Complex.I • s.ofReal

variable (z : Cocycle X ℂ) (r s : Cocycle X ℝ)

@[simp] lemma re_ev : z.re.ev p = (z.ev p).re := rfl
@[simp] lemma im_ev : z.im.ev p = (z.ev p).im := rfl
@[simp] lemma ofReal_ev : r.ofReal.ev p = ↑(r.ev p) := rfl
@[simp] lemma complex_ev :
    (r.complex s).ev p = r.ev p + Complex.I * s.ev p := rfl

@[simp] lemma re_complex : (r.complex s).re = r := by ext; simp
@[simp] lemma im_complex : (r.complex s).im = s := by ext; simp
@[simp] lemma complex_re_im : z.re.complex z.im = z := by ext; simp [mul_comm Complex.I]

end Cocycle

namespace Period

variable {B : Profile} {A A' R : Type*} [AddCommGroup A] [AddCommGroup A']

@[ext] lemma ext {u v : Period B A}
    (h : ∀ {x y} hx hy (p : πpath x y), u.ev hx hy p = v.ev hx hy p) : u = v := by
  cases u; cases v; congr; funext x y hx hy p; exact h hx hy p

instance : Zero (Period B A) where
  zero := ⟨fun _hx _hy _ => 0, fun _hx _hy _hz _ _ => (add_zero _).symm⟩

instance : Add (Period B A) where
  add u v := ⟨fun hx hy p => u.ev hx hy p + v.ev hx hy p, fun hx hy hz p q => by
    rw [u.trans hx hy hz, v.trans hx hy hz]
    exact add_add_add_comm ..⟩

instance : Neg (Period B A) where
  neg u := ⟨fun hx hy p => -u.ev hx hy p, fun hx hy hz p q => by rw [u.trans hx hy hz, neg_add]⟩

instance : Sub (Period B A) where
  sub u v := ⟨fun hx hy p => u.ev hx hy p - v.ev hx hy p, fun hx hy hz p q => by
    rw [u.trans hx hy hz, v.trans hx hy hz]
    exact add_sub_add_comm ..⟩

instance [DistribSMul R A] : SMul R (Period B A) where
  smul c u := ⟨fun hx hy p => c • u.ev hx hy p, fun hx hy hz p q => by rw [u.trans hx hy hz, smul_add]⟩

instance : AddCommGroup (Period B A) :=
  Function.Injective.addCommGroup (fun u (x y : B.marks) p => u.ev x.prop y.prop p)
    (fun _ _ h => ext fun hx hy p => congr($h ⟨_,hx⟩ ⟨_,hy⟩ p))
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance [Semiring R] [Module R A] : Module R (Period B A) :=
  Function.Injective.module R ⟨⟨fun u (x y : B.marks) p => u.ev x.prop y.prop p, rfl⟩, fun _ _ => rfl⟩
    (fun _ _ h => ext fun hx hy p => congr($h ⟨_,hx⟩ ⟨_,hy⟩ p))
    (fun _ _ => rfl)

variable {x y : B.X} (u v : Period B A) (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y)

@[simp] lemma zero_ev : (0 : Period B A).ev hx hy p = 0 := rfl
@[simp] lemma add_ev : (u + v).ev hx hy p = u.ev hx hy p + v.ev hx hy p := rfl
@[simp] lemma neg_ev : (-u).ev hx hy p = -u.ev hx hy p := rfl
@[simp] lemma sub_ev : (u - v).ev hx hy p = u.ev hx hy p - v.ev hx hy p := rfl
@[simp] lemma smul_ev [DistribSMul R A] (a : R) : (a • u).ev hx hy p = a • u.ev hx hy p := rfl

def evLinear (S : Type*) [Semiring S] [Module S A]
    (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) : Period B A →ₗ[S] A where
  toFun w := w.ev hx hy p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma sum_ev {ι : Type*} (s : Finset ι) (f : ι → Period B A) :
    (∑ i ∈ s, f i).ev hx hy p = ∑ i ∈ s, (f i).ev hx hy p := by
  classical
  induction s using Finset.induction <;> simp [*]

@[simp] lemma refl : u.ev hx hx (.refl x) = 0 := by
  simpa using u.trans hx hx hx (.refl x) (.refl x)

@[simp] lemma symm : u.ev hy hx p.symm = -u.ev hx hy p := by
  have h := u.trans hy hx hy p.symm p
  simpa [eq_neg_iff_add_eq_zero] using h.symm

variable {F : Type*} [FunLike F A A'] [AddMonoidHomClass F A A']

def map (f : F) : Period B A' where
  ev hx hy p := f (u.ev hx hy p)
  trans hx hy hz p q := by rw [u.trans hx hy hz, map_add]

@[simp] lemma map_ev (f : F) : (u.map f).ev hx hy p = f (u.ev hx hy p) := rfl

def re (z : Period B ℂ) : Period B ℝ := z.map Complex.reAddGroupHom

def im (z : Period B ℂ) : Period B ℝ := z.map Complex.imAddGroupHom

def ofReal (r : Period B ℝ) : Period B ℂ := r.map Complex.ofRealHom

def complex (r s : Period B ℝ) : Period B ℂ :=
  r.ofReal + Complex.I • s.ofReal

variable (z : Period B ℂ) (r s : Period B ℝ)

@[simp] lemma re_ev : z.re.ev hx hy p = (z.ev hx hy p).re := rfl
@[simp] lemma im_ev : z.im.ev hx hy p = (z.ev hx hy p).im := rfl
@[simp] lemma ofReal_ev : r.ofReal.ev hx hy p = ↑(r.ev hx hy p) := rfl
@[simp] lemma complex_ev :
    (r.complex s).ev hx hy p = r.ev hx hy p + Complex.I * s.ev hx hy p := rfl

@[simp] lemma re_complex : (r.complex s).re = r := by ext; simp
@[simp] lemma im_complex : (r.complex s).im = s := by ext; simp
@[simp] lemma complex_re_im : z.re.complex z.im = z := by ext; simp [mul_comm Complex.I]

end Period

variable {A : Type*} [AddCommGroup A]

namespace Cocycle

variable {X : Type*} [TopologicalSpace X] {x y z : X}

@[simp] lemma ev_trans (c : Cocycle X A) (p : πpath x y) (q : πpath y z) :
    c.ev (p.trans q) = c.ev p + c.ev q := c.trans p q

@[simp] lemma ev_cast (c : Cocycle X A) (p : πpath x y)
    {x' y'} (hx : x' = x) (hy : y' = y) : c.ev (p.cast hx hy) = c.ev p := by
  subst x' y'
  simp

/-- Equivalence with P2 path-based API. -/
def pathEquiv : Cocycle X A ≃ MixedTate.PathCocycle X A where
  toFun c :=
    { eval := fun p => c.ev (.mk p)
      trans := fun _ _ => by simp
      homotopy := fun h => congrArg _ (Path.Homotopic.Quotient.eq.mpr h) }
  invFun f :=
    { ev := Quotient.lift f.eval (fun _ _ h => f.homotopy h)
      trans := by rintro x y z ⟨p⟩ ⟨q⟩; exact f.trans p q }
  left_inv c := by ext x y p; induction p; rfl
  right_inv _ := rfl

@[simp] lemma pathEquiv_eval (c : Cocycle X A) (p : Path x y) :
    (pathEquiv c).eval p = c.ev (.mk p) := rfl

lemma congr_path (c : Cocycle X A) (p : Path x y) {x' y'} (q : Path x' y')
    (h : ∀ t, p t = q t) : c.ev (.mk p) = c.ev (.mk q) :=
  (pathEquiv c).congr h

lemma subpath (c : Cocycle X A) (p : Path x y) (t u : unitInterval) :
    c.ev (.mk (p.subpath t u)) =
      c.ev (.mk (p.subpath 0 u)) - c.ev (.mk (p.subpath 0 t)) :=
  (pathEquiv c).subpath p t u

/-- Coboundary. -/
def cob (f : X → A) : Cocycle X A where
  ev {x y} _ := f y - f x
  trans _ _ := by rw [add_comm, sub_add_sub_cancel]

@[simp] lemma cob_ev (f : X → A) (p : πpath x y) :
    (cob f).ev p = f y - f x := rfl

lemma cob_of_loop [PathConnectedSpace X] (c : Cocycle X A)
    (h : ∀ p : πpath x x, c.ev p = 0) :
    ∃ f, cob f = c ∧ f x = 0 := by
  obtain ⟨f, hf, hx⟩ := (pathEquiv c).exists_develops x (fun p => h (.mk p))
  refine ⟨f, ext ?_, hx⟩
  rintro y z ⟨p⟩
  exact (hf p).symm

variable {Y : Type*} [TopologicalSpace Y]

def pull (c : Cocycle Y A) (f : C(X,Y)) : Cocycle X A where
  ev p := c.ev (p.map f)
  trans _ _ := by simp

@[simp] lemma pull_ev (c : Cocycle Y A) (f : C(X,Y)) (p : πpath x y) :
    (c.pull f).ev p = c.ev (p.map f) := rfl

/-- Make a cocycle from a loop character, using arbitrary paths. -/
def fromLoop (c : πpath x x → A)
    (h : ∀ p q, c (p.trans q) = c p + c q)
    (r : ∀ y, πpath x y) : Cocycle X A where
  ev {y z} p := c ((r y).trans (p.trans (r z).symm))
  trans {y z w} p q := by rw [← h]; simp

lemma fromLoop_base (c : πpath x x → A) (h : ∀ p q, c (p.trans q) = c p + c q)
    (r : ∀ y, πpath x y) (p : πpath x x) :
    (fromLoop c h r).ev p = c p := by
  have hz : c (.refl x) = 0 := by simpa using h (.refl x) (.refl x)
  change c ((r x).trans (p.trans (r x).symm)) = _
  rw [h, h, add_left_comm, ← h]
  simp [hz]

lemma exists_loop_extension [PathConnectedSpace X]
    (c : πpath x x → A) (h : ∀ p q, c (p.trans q) = c p + c q) :
    ∃ u : Cocycle X A, ∀ p : πpath x x, u.ev p = c p :=
  let r : ∀ y, πpath x y := fun _ => .mk (PathConnectedSpace.somePath ..)
  ⟨_, fromLoop_base c h r⟩

end Cocycle

variable {B : Profile}

namespace Cocycle

variable (c d : Cocycle B.X A)

@[simp] lemma period_ev {x y} (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) :
    c.period.ev hx hy p = c.ev p := rfl

def periodLinear (R : Type*) [Semiring R] [Module R A] : Cocycle B.X A →ₗ[R] Period B A where
  toFun := period
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma period_zero : (0 : Cocycle B.X A).period = 0 := rfl
@[simp] lemma period_add : (c + d).period = c.period + d.period := rfl
@[simp] lemma period_neg : (-c).period = -c.period := rfl
@[simp] lemma period_sub : (c - d).period = c.period - d.period := rfl
@[simp] lemma period_smul {R : Type*} [DistribSMul R A] (a : R) :
    (a • c).period = a • c.period := rfl

@[simp] lemma period_sum {ι : Type*} (s : Finset ι) (f : ι → Cocycle B.X A) :
    (∑ i ∈ s, f i).period = ∑ i ∈ s, (f i).period := map_sum (periodLinear ℤ) f s

@[simp] lemma period_map {F A' : Type*} [AddCommGroup A'] [FunLike F A A']
    [AddMonoidHomClass F A A'] (f : F) :
    (c.map f).period = c.period.map f := rfl

variable (z : Cocycle B.X ℂ) (r s : Cocycle B.X ℝ)

@[simp] lemma period_re : z.re.period = z.period.re := rfl
@[simp] lemma period_im : z.im.period = z.period.im := rfl
@[simp] lemma period_ofReal : r.ofReal.period = r.period.ofReal := rfl
@[simp] lemma period_complex :
    (r.complex s).period = r.period.complex s.period := rfl

lemma cob_period_zero (f : B.X → A) (hf : ∀ x ∈ B.marks, f x = 0) : (cob f).period = 0 := by
  ext x y hx hy p
  simp [hf x hx, hf y hy]

lemma cob_of_period_zero (hc : c.period = 0) :
    ∃ f, cob f = c ∧ ∀ x ∈ B.marks, f x = 0 := by
  obtain ⟨x,hx⟩ := B.nonempty
  have h {y} (hy : y ∈ B.marks) (p : πpath x y) : c.ev p = 0 := by
    rw [← period_ev c hx hy, hc, Period.zero_ev]
  obtain ⟨f,hf,hx'⟩ := c.cob_of_loop (h hx)
  refine ⟨f,hf,fun y hy => ?_⟩
  simpa [← hf, hx'] using h hy (.mk (PathConnectedSpace.somePath ..))

end Cocycle

namespace Period

variable (v : Period B A)

lemma ev_cast {x y x' y'} (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    (hx' : x' ∈ B.marks) (hy' : y' ∈ B.marks) (p : πpath x y)
    (h : x' = x) (h' : y' = y) : v.ev hx' hy' (p.cast h h') = v.ev hx hy p := by
  subst x' y'; simp

lemma exists_extension : ∃ c : Cocycle B.X A, c.period = v := by
  classical
  obtain ⟨x,hx⟩ := B.nonempty
  let r : ∀ y, πpath x y := fun _ => .mk (PathConnectedSpace.somePath ..)
  let f : B.X → A := fun y => if hy : y ∈ B.marks then v.ev hx hy (r y) else 0
  refine ⟨.fromLoop (v.ev hx hx) (v.trans hx hx hx) r + .cob f, ?_⟩
  ext y z hy hz p
  change v.ev hx hx ((r y).trans (p.trans (r z).symm)) + (f z - f y) = _
  simp only [f, dite_eq_left hz, dite_eq_left hy]
  rw [v.trans hx hy hx, v.trans hy hz hx, symm]
  abel

/-- Cusp kernel of projection to absolute cohomology. -/
def Cusp : Prop :=
  ∀ ⦃x⦄ (hx : x ∈ B.marks) (p : πpath x x), v.ev hx hx p = 0

lemma cusp_cob (f : B.X → A) : (Cocycle.cob f).period.Cusp := by
  intros x hx p; simp

lemma Cusp.exists_cob {v : Period B A} (hv : v.Cusp) :
    ∃ f, (Cocycle.cob f).period = v := by
  obtain ⟨c,rfl⟩ := v.exists_extension
  obtain ⟨x,hx⟩ := B.nonempty
  obtain ⟨f,rfl,-⟩ := c.cob_of_loop (hv hx)
  exact ⟨f,rfl⟩

end Period

namespace Raw

@[ext] lemma ext {α β : Raw B} (h : α.c = β.c) : α = β := by
  cases α; cases β; cases h; rfl

@[simp] lemma period_ev (α : Raw B) {x y} (hx : x ∈ B.marks) (hy : y ∈ B.marks)
    (p : πpath x y) : α.period.ev hx hy p = α.c.ev p := rfl

@[simp] lemma period_c (α : Raw B) : α.c.period = α.period := rfl

end Raw

/-! ## Re-marking -/

namespace Remark

variable (e e' : Remark B) {x y : B.X}

@[simp] lemma marks_iff (x) : e x ∈ B.marks ↔ x ∈ B.marks := (e.2 x).1
@[simp] lemma k (x) : B.k (e x) = B.k x := (e.2 x).2

@[simp] lemma one_apply (x) : (1 : Remark B) x = x := rfl
@[simp] lemma mul_apply (x) : (e * e') x = e (e' x) := rfl
@[simp] lemma inv_apply_apply (x) : e⁻¹ (e x) = x := e.homeo.left_inv x
@[simp] lemma apply_inv_apply (x) : e (e⁻¹ x) = x := e.homeo.right_inv x

lemma one_path (p : πpath x y) : (1 : Remark B).path p = p := Curves.πpath.map_id p
lemma mul_path (p : πpath x y) : (e * e').path p = e.path (e'.path p) :=
  Path.Homotopic.Quotient.map_comp (f := e'.cm) (g := e.cm)

@[simp] lemma path_trans {z} (p : πpath x y) (q : πpath y z) :
    e.path (p.trans q) = (e.path p).trans (e.path q) :=
  Curves.πpath.map_trans ..

def push (c : Cocycle B.X A) : Cocycle B.X A :=
  c.pull e⁻¹.cm

@[simp] lemma one_push (c : Cocycle B.X A) : (1 : Remark B).push c = c := by
  ext x y p
  change c.ev ((1 : Remark B)⁻¹.path p) = _
  rw [inv_one, one_path]; rfl

@[simp] lemma mul_push (c : Cocycle B.X A) : (e * e').push c = e.push (e'.push c) := by
  ext x y p
  change c.ev ((e * e')⁻¹.path p) = _
  rw [mul_inv_rev,mul_path]
  rfl

@[simp] lemma push_ev_path (c : Cocycle B.X A) (p : πpath x y) :
    (e.push c).ev (e.path p) = c.ev p := by
  change c.ev ((e⁻¹).path _) = _
  rw [← mul_path]
  change c.ev ((e⁻¹ * e).path p) = _
  rw [inv_mul_cancel, one_path]; rfl

def move (v : Period B A) : Period B A where
  ev hx hy p := v.ev (e⁻¹.marks hx) (e⁻¹.marks hy) (e⁻¹.path p)
  trans hx hy hz p q := by rw [path_trans,v.trans (e⁻¹.marks hx) (e⁻¹.marks hy)]

@[simp] lemma period_push (c : Cocycle B.X A) :
    (e.push c).period = e.move c.period := rfl

@[simp] lemma one_move (v : Period B A) : (1 : Remark B).move v = v := by
  obtain ⟨c,rfl⟩ := v.exists_extension
  simp only [← period_push, one_push]

@[simp] lemma mul_move (v : Period B A) : (e * e').move v = e.move (e'.move v) := by
  obtain ⟨c,rfl⟩ := v.exists_extension
  simp only [← period_push, mul_push]

lemma move_ev_path (v : Period B A) (hx : x ∈ B.marks) (hy : y ∈ B.marks) (p : πpath x y) :
    (e.move v).ev (e.marks hx) (e.marks hy) (e.path p) = v.ev hx hy p := by
  obtain ⟨c,rfl⟩ := v.exists_extension
  exact e.push_ev_path c p

def linear (R : Type*) [Semiring R] [Module R A] :
    Period B A ≃ₗ[R] Period B A where
  toFun := e.move
  invFun := e⁻¹.move
  left_inv _ := by rw [← mul_move, inv_mul_cancel, one_move]
  right_inv _ := by rw [← mul_move, mul_inv_cancel, one_move]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma neutral_iff : e.Neutral ↔ ∀ v : Period B ℂ, e.move v = v := by
  constructor
  · intro h v
    ext x y hx hy p
    exact (h _ hx hy p).symm.trans (e.move_ev_path v hx hy p)
  · intro h v x y hx hy p
    simpa only [h v] using e.move_ev_path v hx hy p

end Remark

lemma Centered.push {c : Cocycle B.X ℂ} {x}
    {w : OpenPartialHomeomorph B.X ℂ} (e : Remark B) (h : Centered B c (e⁻¹ x) w) :
    Centered B (e.push c) x (e⁻¹.homeo.transOpenPartialHomeomorph w) := by
  refine ⟨h.mem, h.zero, ?_⟩
  intro a b p hp
  rw [← e⁻¹.k x]
  exact h.prim (p.map e⁻¹.cm.continuous) (by rintro _ ⟨t,rfl⟩; exact hp (mem_range_self t))

lemma IsForm.push {c : Cocycle B.X ℂ} (h : IsForm B c) (e : Remark B) :
    IsForm B (e.push c) := by
  intro x
  obtain ⟨_,hw⟩ := h (e⁻¹ x)
  exact ⟨_,hw.push e⟩

namespace Raw

instance : MulAction (Remark B) (Raw B) where
  smul e α := ⟨_, α.isForm.push e⟩
  one_smul α := Raw.ext (Remark.one_push α.c)
  mul_smul e e' α := Raw.ext (e.mul_push e' α.c)

@[simp] lemma remark_c (e : Remark B) (α : Raw B) :
    (e • α).c = e.push α.c := rfl

@[simp] lemma period_remark (e : Remark B) (α : Raw B) :
    (e • α).period = e.move α.period := rfl

end Raw

lemma Remark.sends_iff (e : Remark B) (α β : Raw B) :
    e.Sends α β ↔ e • α = β := by
  constructor
  · intro h
    suffices e⁻¹ • β = α by rw [← this, smul_inv_smul]
    ext x y p
    change β.c.ev ((e⁻¹)⁻¹.path p) = _
    rw [inv_inv,h p]
  · rintro rfl x y p
    exact e.push_ev_path α.c p

end OAI.NumberTheory.Transcendence.Arcs.Surface
