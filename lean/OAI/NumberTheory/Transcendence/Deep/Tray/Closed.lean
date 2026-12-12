module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue
public import Mathlib.Logic.Small.Set

/-!
# Closed subsets and generation in a tray

`Tray.Closed`: two subsets, in total ring and log monoid, stable under
all tray operations (some partial). In particular this includes ratio,
defined on pairs of monoid elements with equal reduction; important so
that reduction of a sub-tray embeds in reduction of the tray.

`Tray.hullR`, `Tray.hullM`: closure of a pair of subsets.

`Tray.Shadows`: a condition we need to actually get a sub-tray. Since
the shadow isn't functorial this isn't required for closed sets.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

universe u
open Function

public section
variable {T S : Tray}

section
variable (T)

/-- One plus δ as unit. -/
@[expose] def oneAdd (δ : T.J) : T.deg0ˣ :=
  (T.unitOK δ.property).unit

@[simp] lemma coe_oneAdd (δ : T.J) :
    (T.oneAdd δ : T.deg0) = 1 + δ := rfl

/-- Inverse of one plus δ. -/
@[expose] def invOneAdd (δ : T.J) : T.deg0 :=
  ((T.oneAdd δ)⁻¹).val

lemma invOneAdd_eq (δ : T.J) :
    T.invOneAdd δ = ((T.oneAdd δ)⁻¹).val := rfl

lemma one_add_mul_inv (δ : T.J) : (1 + (δ : T.deg0)) * T.invOneAdd δ = 1 := by
  rw [← coe_oneAdd, invOneAdd_eq]; simp

lemma twist_oneAdd (δ : T.J) : T.twist δ = T.isLog.unit (T.oneAdd δ) :=
  T.isLog.eq_unit (by simp)

end

@[simp] lemma Hom.map_oneAdd (φ : T.Hom S) (δ : T.J) :
    Units.map φ.f0 (T.oneAdd δ) = S.oneAdd (φ.j δ) :=
  Units.ext (by simp)

@[simp] lemma Hom.map_invOneAdd (φ : T.Hom S) (δ : T.J) :
    φ.f0 (T.invOneAdd δ) = S.invOneAdd (φ.j δ) := by
  rw [invOneAdd_eq, invOneAdd_eq, ← map_oneAdd, ← map_inv]
  rfl

/-- Closure under tray operations. -/
structure Closed (T : Tray) (r : Set T) (s : Set T.log.M) : Prop where
  zero : 0 ∈ r
  one : 1 ∈ r
  add {x y} : x ∈ r → y ∈ r → x + y ∈ r
  neg {x} : x ∈ r → -x ∈ r
  mul {x y} : x ∈ r → y ∈ r → x * y ∈ r
  sign {x} : x ∈ r → T.sign x ∈ r
  d {x} : x ∈ r → T.d x ∈ r
  dpow (n : ℕ) {x : T.deg0} :
    x ∈ T.J → (x : T) ∈ r → (T.pd n x : T) ∈ r
  inv {δ : T.J} : ((δ : T.deg0) : T) ∈ r → (T.invOneAdd δ : T) ∈ r
  oneM : 1 ∈ s
  mulM {m n} : m ∈ s → n ∈ s → m * n ∈ s
  alpha {m} : m ∈ s → (T.log.α m : T) ∈ r
  dlog {m} : m ∈ s → T.dlog m ∈ r
  unit {u : T.deg0ˣ} : (u.val : T) ∈ r → (u⁻¹.val : T) ∈ r → T.isLog.unit u ∈ s
  ratio {m n} (h : T.redM m = T.redM n) :
    m ∈ s → n ∈ s → ((T.ratio h : T.deg0) : T) ∈ r

namespace Closed
variable {r : Set T} {s : Set T.log.M} (h : T.Closed r s)

@[expose] def subring : Subring T where
  carrier := r
  zero_mem' := h.zero
  one_mem' := h.one
  add_mem' := h.add
  neg_mem' := h.neg
  mul_mem' := h.mul

@[expose] def submonoid : Submonoid T.log.M where
  carrier := s
  one_mem' := h.oneM
  mul_mem' := h.mulM

include h in
lemma sub {x y} (hx : x ∈ r) (hy : y ∈ r) : x - y ∈ r :=
  h.subring.sub_mem hx hy

include h in
lemma twist {δ : T.J} (hx : ((δ : T.deg0) : T) ∈ r) : T.twist δ ∈ s := by
  rw [twist_oneAdd]
  exact h.unit (h.add h.one hx) (h.inv hx)

end Closed

lemma ratio_congr {m n m' n' : T.log.M} {h : T.redM m = T.redM n}
    {h' : T.redM m' = T.redM n'} (hm : m = m') (hn : n = n') :
    T.ratio h = T.ratio h' := by
  subst m n
  rfl

lemma Hom.closed_eq (φ ψ : T.Hom S) :
    T.Closed {x | φ.f x = ψ.f x} {m | φ.map m = ψ.map m} where
  zero := by simp
  one := by simp
  add := by simp +contextual
  neg := by simp
  mul := by simp +contextual
  sign := by simp +contextual
  d := by simp +contextual
  dpow n _ hx he := by
    change (φ.f0 _ : S) = (ψ.f0 _ : S)
    rw [φ.map_dpow n hx, ψ.map_dpow n hx,
      show φ.f0 _ = ψ.f0 _ from GA.Piece.ext he]
  inv {δ} he := by
    have e : φ.j δ = ψ.j δ := Subtype.ext (GA.Piece.ext he)
    change (φ.f0 _ : S) = (ψ.f0 _ : S)
    rw [φ.map_invOneAdd, ψ.map_invOneAdd, e]
  oneM := by simp
  mulM := by simp +contextual
  alpha {m} he := by
    change (φ.f0 _ : S) = (ψ.f0 _ : S)
    rw [← φ.comm, ← ψ.comm, show φ.map m = _ from he]
  dlog {m} he := by simpa only [Set.mem_ofPred_eq, map_dlog] using congrArg S.dlog he
  unit {u} he _ := by
    have e : Units.map φ.f0.toMonoidHom u = Units.map ψ.f0.toMonoidHom u :=
      Units.ext (GA.Piece.ext he)
    rw [Set.mem_ofPred_eq, map_unit, map_unit]
    exact congrArg S.isLog.unit e
  ratio h hm hn := by
    have e : φ.j (T.ratio h) = ψ.j (T.ratio h) := by
      rw [map_ratio, map_ratio]
      exact ratio_congr hm hn
    exact congrArg (fun x : S.J => ((x : S.deg0) : S)) e

/-! ## Hull -/

section
variable (T) (r : Set T) (s : Set T.log.M)

/-- Ring side of closure under all operations. -/
def hullR : Set T :=
  {x | ∀ ⦃p q⦄, T.Closed p q → r ⊆ p → s ⊆ q → x ∈ p}

/-- Monoid side of closure under all operations. -/
def hullM : Set T.log.M :=
  {m | ∀ ⦃p q⦄, T.Closed p q → r ⊆ p → s ⊆ q → m ∈ q}

lemma subset_hullR : r ⊆ T.hullR r s :=
  fun _ hx _ _ _ hp _ => hp hx

lemma subset_hullM : s ⊆ T.hullM r s :=
  fun _ hx _ _ _ _ hq => hq hx

lemma closed_hull : T.Closed (T.hullR r s) (T.hullM r s) where
  zero _ _ h _ _ := h.zero
  one _ _ h _ _ := h.one
  add hx hy _ _ h a b := h.add (hx h a b) (hy h a b)
  neg hx _ _ h a b := h.neg (hx h a b)
  mul hx hy _ _ h a b := h.mul (hx h a b) (hy h a b)
  sign hx _ _ h a b := h.sign (hx h a b)
  d hx _ _ h a b := h.d (hx h a b)
  dpow n _ he hx _ _ h a b := h.dpow n he (hx h a b)
  inv hx _ _ h a b := h.inv (hx h a b)
  oneM _ _ h _ _ := h.oneM
  mulM hx hy _ _ h a b := h.mulM (hx h a b) (hy h a b)
  alpha hx _ _ h a b := h.alpha (hx h a b)
  dlog hx _ _ h a b := h.dlog (hx h a b)
  unit hx hy _ _ h a b := h.unit (hx h a b) (hy h a b)
  ratio e hx hy _ _ h a b := h.ratio e (hx h a b) (hy h a b)

/-- Generation by all (partially defined) tray operations. -/
@[expose] def Generates : Prop := ∀ ⦃p q⦄, T.Closed p q → r ⊆ p → s ⊆ q →
  (∀ x, x ∈ p) ∧ (∀ m, m ∈ q)

variable {T r s}

lemma Closed.hullR_sub {p q} (h : T.Closed p q) (hp : r ⊆ p) (hq : s ⊆ q) :
    T.hullR r s ⊆ p := fun _ hx => hx h hp hq

lemma Closed.hullM_sub {p q} (h : T.Closed p q) (hp : r ⊆ p) (hq : s ⊆ q) :
    T.hullM r s ⊆ q := fun _ hx => hx h hp hq

lemma Generates.ext (h : T.Generates r s) {φ ψ : T.Hom S}
    (hr : Set.EqOn φ.f ψ.f r) (hs : Set.EqOn φ.map ψ.map s) : φ = ψ :=
  (h (φ.closed_eq ψ) hr hs).elim Hom.ext

end

/-! ## Shadows -/

/-- Ring subset contains shadows of its elements. -/
@[expose] def Shadows (T : Tray) (r : Set T) : Prop :=
  ∀ ⦃x⦄, x ∈ r → ∃ a : T.deg0, (a : T) ∈ r ∧ T.redTotal x = T.red0 a

namespace Shadows
variable {r r' : Set T}

lemma union (h : T.Shadows r) (h' : T.Shadows r') : T.Shadows (r ∪ r') := by
  rintro x (hx|hx)
  · obtain ⟨a, ha, e⟩ := h hx
    exact ⟨a, Or.inl ha, e⟩
  · obtain ⟨a, ha, e⟩ := h' hx
    exact ⟨a, Or.inr ha, e⟩

lemma univ (T : Tray) : T.Shadows Set.univ := by
  intro x _
  obtain ⟨a, ha⟩ := T.shadow x
  exact ⟨a, trivial, (T.redTotal_eq.mpr ha).trans (T.redTotal_deg0 a)⟩

lemma deg0 (h : ∀ x ∈ r, x ∈ T.deg 0) : T.Shadows r :=
  fun x hx => ⟨⟨x, h x hx⟩, hx, T.redTotal_deg0 ⟨x, h x hx⟩⟩

lemma range_deg0 {α : Type*} (f : α → T.deg0) :
    T.Shadows (Set.range fun x => (f x : T)) :=
  deg0 (by rintro _ ⟨x, rfl⟩; exact (f x).property)

lemma image (φ : T.Hom S) (h : T.Shadows r) : S.Shadows (φ.f '' r) := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, e⟩ := h hx
  exact ⟨φ.f0 a, ⟨_, ha, rfl⟩, by rw [← φ.res_redTotal, e, φ.res_red_ring]⟩

lemma range (φ : T.Hom S) : S.Shadows (Set.range φ.f) := by
  simpa only [Set.image_univ] using image φ (univ T)

end Shadows

/-- Cut a closed pair down to its elements which have shadows. -/
private lemma Closed.shadowPart {r s} (h : T.Closed r s) :
    T.Closed
      {x | x ∈ r ∧ ∃ a : T.deg0, (a : T) ∈ r ∧ T.redTotal x = T.red0 a} s := by
  have ofDeg : ∀ {a : T.deg0}, (a : T) ∈ r →
      ((a : T) ∈ r ∧ ∃ b : T.deg0, (b : T) ∈ r ∧ T.redTotal a = T.red0 b) :=
    fun {a} ha => ⟨ha, a, ha, T.redTotal_deg0 a⟩
  exact {
    zero := ofDeg (a := 0) h.zero
    one := ofDeg (a := 1) h.one
    add := by
      rintro x y ⟨hx, a, ha, e⟩ ⟨hy, b, hb, f⟩
      exact ⟨h.add hx hy, a + b, h.add ha hb, by rw [map_add, map_add, e, f]⟩
    neg := by
      rintro x ⟨hx, a, ha, e⟩
      exact ⟨h.neg hx, -a, h.neg ha, by rw [map_neg, map_neg, e]⟩
    mul := by
      rintro x y ⟨hx, a, ha, e⟩ ⟨hy, b, hb, f⟩
      exact ⟨h.mul hx hy, a * b, h.mul ha hb, by rw [map_mul, map_mul, e, f]⟩
    sign := by
      rintro x ⟨hx, a, ha, e⟩
      exact ⟨h.sign hx, a, ha, by rw [redTotal_sign, e]⟩
    d hx := ⟨h.d hx.1, 0, h.zero, by simp⟩
    dpow n _ he hx := ofDeg (h.dpow n he hx.1)
    inv hx := ofDeg (h.inv hx.1)
    oneM := h.oneM
    mulM := h.mulM
    alpha hm := ofDeg (h.alpha hm)
    dlog {m} hm := ⟨h.dlog hm, 0, h.zero,
      by rw [map_zero]; exact T.redTotal_zero.mpr (T.dlog_mem_F m)⟩
    unit hx hy := h.unit hx.1 hy.1
    ratio e hm hn := ofDeg (h.ratio e hm hn)
  }

lemma Shadows.hull {r} (h : T.Shadows r) (s) : T.Shadows (T.hullR r s) := by
  intro x hx
  refine ((T.closed_hull r s).shadowPart.hullR_sub ?_ (T.subset_hullM r s) hx).2
  intro y hy
  obtain ⟨a, ha, e⟩ := h hy
  exact ⟨T.subset_hullR _ _ hy, a, T.subset_hullR _ _ ha, e⟩

end

/-! ## Smallness of the hull

Bound by values of expressions. Just for bounding, we use totalized
operations (including a unit lookup even when the inverse isn't known).
-/

namespace SmallProof

variable {A M : Type u}

/-- Untyped terms; each will give both a ring and a log element. -/
inductive E (A M : Type u)
  | ring (x : A)
  | log (m : M)
  | zero
  | one
  | add (x y : E A M)
  | neg (x : E A M)
  | mul (x y : E A M)
  | sign (x : E A M)
  | d (x : E A M)
  | dp (n : ℕ) (x : E A M)
  | inv (x : E A M)
  | alpha (x : E A M)
  | dlog (x : E A M)
  | unit (x : E A M)
  | ratio (x y : E A M)

variable {T : Tray}

/-- Arbitrary extension from the degree-zero piece. -/
def read0 (x : T) : T.deg0 := invFun GA.Piece.val x

lemma read0_eq (x : T.deg0) : read0 (T := T) x = x :=
  leftInverse_invFun GA.Piece.val_injective x

def readJ (x : T) : T.J := invFun Subtype.val (read0 x)

lemma readJ_eq (δ : T.J) : readJ (T := T) (δ : T.deg0) = δ := by
  rw [readJ, read0_eq]
  exact leftInverse_invFun Subtype.val_injective _

def readUnit (x : T) : T.deg0ˣ := invFun Units.val (read0 x)

lemma readUnit_eq (z : T.deg0ˣ) : readUnit (T := T) z.val = z := by
  rw [readUnit, read0_eq]
  exact leftInverse_invFun Units.val_injective _

open scoped Classical in
def rat (m n : T.log.M) : T.J :=
  if h : T.redM m = T.redM n then T.ratio h else 0

variable (a : A → T) (b : M → T.log.M)

def val : E A M → T × T.log.M
  | .ring x => (a x, 1)
  | .log m => (0, b m)
  | .zero => (0, 1)
  | .one => (1, 1)
  | .add x y => ((val x).1 + (val y).1, 1)
  | .neg x => (-(val x).1, 1)
  | .mul x y => ((val x).1 * (val y).1, (val x).2 * (val y).2)
  | .sign x => (T.sign (val x).1, 1)
  | .d x => (T.d (val x).1, 1)
  | .dp n x => (T.pd n (read0 (val x).1), 1)
  | .inv x => (T.invOneAdd (readJ (val x).1), 1)
  | .alpha x => (T.log.α (val x).2, 1)
  | .dlog x => (T.dlog (val x).2, 1)
  | .unit x => (0, T.isLog.unit (readUnit (val x).1))
  | .ratio x y => ((rat (T := T) (val x).2 (val y).2 : T.deg0), 1)

lemma closed_val : T.Closed
    (Set.range fun t => (val a b t).1) (Set.range fun t => (val a b t).2) where
  zero := ⟨.zero, rfl⟩
  one := ⟨.one, rfl⟩
  add := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.add x y, rfl⟩
  neg := by rintro _ ⟨x, rfl⟩; exact ⟨.neg x, rfl⟩
  mul := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.mul x y, rfl⟩
  sign := by rintro _ ⟨x, rfl⟩; exact ⟨.sign x, rfl⟩
  d := by rintro _ ⟨x, rfl⟩; exact ⟨.d x, rfl⟩
  dpow := by rintro n _ _ ⟨x, e⟩; exact ⟨.dp n x, by simp only [val, e, read0_eq]⟩
  inv := by rintro _ ⟨x, e⟩; exact ⟨.inv x, by simp only [val, e, readJ_eq]⟩
  oneM := ⟨.zero, rfl⟩
  mulM := by rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨.mul x y, rfl⟩
  alpha := by rintro _ ⟨x, rfl⟩; exact ⟨.alpha x, rfl⟩
  dlog := by rintro _ ⟨x, rfl⟩; exact ⟨.dlog x, rfl⟩
  unit := by rintro _ ⟨x, e⟩ _; exact ⟨.unit x, by simp only [val, e, readUnit_eq]⟩
  ratio := by
    rintro _ _ h ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨.ratio x y, by simp only [val, rat, dite_eq_left h]⟩

end SmallProof

open SmallProof in
public lemma small_hull (T : Tray) (r : Set T) (s : Set T.log.M)
    [Small.{u} r] [Small.{u} s] :
    Small.{u} (T.hullR r s) ∧ Small.{u} (T.hullM r s) := by
  let a (x : Shrink.{u} r) := ((equivShrink r).symm x).val
  let b (m : Shrink.{u} s) := ((equivShrink s).symm m).val
  have hr : r ⊆ Set.range (fun t => (val a b t).1) := fun x hx =>
    ⟨.ring (equivShrink r ⟨x, hx⟩), by simp [val, a]⟩
  have hs : s ⊆ Set.range (fun t => (val a b t).2) := fun m hm =>
    ⟨.log (equivShrink s ⟨m, hm⟩), by simp [val, b]⟩
  have h := closed_val a b
  exact ⟨small_subset (h.hullR_sub hr hs), small_subset (h.hullM_sub hr hs)⟩

end OAI.NumberTheory.Transcendence.Tray
