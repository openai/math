module

public import OAI.NumberTheory.Transcendence.Tensor.Price.Basic
public import OAI.NumberTheory.Transcendence.Shared.LogCard

/-!
# A continuation-style calculus for TP upper bounds

The purpose of this layer is to give a short syntax for pricing protocols.
For instance, we may send variables (expressions) from site to site,
sum over auxiliary variables, and use a masked-sending trick that only works
under support constraints. We can have a fixed goal to bound the price of
expression `F` and, essentially, prove it by saying: "send such-and-such;
now we can send that; finally F is computable locally."

The device is to generalize pricing to a notion of price *given some
observables at each site*. The semantics is defined in terms of ordinary
TP pricing in the presence of a factor `G` embodying the observables
and support constraints. There is only one global such factor.

Here we use planar sites, and prices in nats×length (we convert when
calling the tensor library).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Braid

open Tensor

variable {X Y Z : Type}

/-- Partial information: `ok` the admissible records, `rel` site-local agreement tests.
We need not require equivalence laws or gluing here. -/
structure View (X : Type) where
  ok : X → Prop
  rel : Plane → X → X → Prop

namespace View

variable {V W U : View X} {s t : Plane}

def original (L : Layout Plane X) : View X := ⟨fun _ => True, L.rel⟩

/-- The record determines an observable at `s`. -/
def Has (V : View X) (s : Plane) (f : X → Y) : Prop :=
  ∀ ⦃x y⦄, V.ok x → V.ok y → V.rel s x y → f x = f y

/-- Refinement, in admissibility and information. -/
structure More (W V : View X) : Prop where
  ok ⦃x⦄ : W.ok x → V.ok x
  rel ⦃s x y⦄ : W.rel s x y → V.rel s x y

theorem More.refl (V : View X) : V.More V :=
  ⟨fun _ => id, fun _ _ _ => id⟩

theorem More.trans (w : W.More V) (v : V.More U) : W.More U :=
  ⟨fun _ h => v.ok (w.ok h), fun _ _ _ h => v.rel (w.rel h)⟩

variable {f : X → Y} {g : X → Z}

theorem Has.more (hf : V.Has s f) (w : W.More V) : W.Has s f :=
  fun _ _ hx hy h => hf (w.ok hx) (w.ok hy) (w.rel h)

theorem Has.pair (hf : V.Has s f) (hg : V.Has s g) : V.Has s (fun x => (f x, g x)) :=
  fun _ _ hx hy h => Prod.ext (hf hx hy h) (hg hx hy h)

theorem Has.map (hf : V.Has s f) (a : Y → Z) : V.Has s (fun x => a (f x)) :=
  fun _ _ hx hy h => congrArg a (hf hx hy h)

theorem Has.fst {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).1) :=
  hf.map _

theorem Has.snd {f : X → Y × Z} (hf : V.Has s f) : V.Has s (fun x => (f x).2) :=
  hf.map _

theorem Has.congr (hf : V.Has s f) {g : X → Y} (h : ∀ x, V.ok x → f x = g x) :
    V.Has s g :=
  fun _ _ hx hy e => (h _ hx).symm.trans ((hf hx hy e).trans (h _ hy))

/-- Add an index as in layout product. -/
def add (V : View X) (M : Layout Plane Y) : View (X × Y) :=
  ⟨fun z => V.ok z.1, fun s x y => V.rel s x.1 y.1 ∧ M.rel s x.2 y.2⟩

theorem Has.up (hf : V.Has s f) {M : Layout Plane Z} :
    (V.add M).Has s (fun x => f x.1) :=
  fun _ _ hx hy h => hf hx hy h.1

theorem has_of_at (V : View X) {M : Layout Plane Y} {a : Y → Z} (ha : M.At s a) :
    (V.add M).Has s (fun x => a x.2) :=
  fun _ _ _ _ h => ha _ _ h.2

theorem has_snd (V : View X) (s : Plane) (Y : Type) :
    (V.add (Layout.atom s Y)).Has s Prod.snd :=
  fun _ _ _ _ h => h.2 rfl

/-- Add an admissibility condition. -/
def assuming (V : View X) (p : X → Prop) : View X :=
  ⟨fun x => V.ok x ∧ p x, V.rel⟩

theorem assuming_more (V : View X) (p : X → Prop) : (V.assuming p).More V :=
  ⟨fun _ h => h.1, fun _ _ _ => id⟩

/-- Add information that `f` can be produced with its respective parts
locally available as in `M`. -/
def plus (V : View X) (M : Layout Plane Y) (f : X → Y) : View X where
  ok := V.ok
  rel s x y := V.rel s x y ∧ M.rel s (f x) (f y)

theorem plus_more (V : View X) (M : Layout Plane Y) (f : X → Y) :
    (V.plus M f).More V :=
  ⟨fun _ => id, fun _ _ _ h => h.1⟩

theorem plus_has (V : View X) (s : Plane) (f : X → Y) :
    (V.plus (Layout.atom s Y) f).Has s f :=
  fun _ _ _ _ h => h.2 rfl

/-- An encoding of (some) records in an ordinary tensor. This is
what tests our cost upper bounds. -/
structure Model (V : View X) (L : Layout Plane Y) (G : Y → ℂ) (k : Y → X) : Prop where
  ok ⦃y⦄ : G y ≠ 0 → V.ok (k y)
  rel ⦃s x y⦄ : G x ≠ 0 → G y ≠ 0 → L.rel s x y → V.rel s (k x) (k y)

end View

/-- A price bound to compute (multiply in) the factor `F`. -/
structure Bill (V : View X) (F : X → ℂ) (p : ℝ) : Prop where
  bound : ∀ ⦃Y⦄ [Finite Y] {L G k} {r : ℝ}, V.Model L G k → TP L G r →
    TP L (fun y : Y => G y * F (k y)) (r + p / Real.log 2)

variable {V W : View X} {F H : X → ℂ} {p q : ℝ}

namespace Bill

theorem mono (h : Bill V F p) (hp : p ≤ q) : Bill V F q := by
  constructor
  intro _ _ _ _ _ _ hk hg
  exact (h.bound hk hg).mono (by gcongr)

theorem congr (h : Bill V F p) (e : ∀ x, V.ok x → F x = H x) : Bill V H p := by
  constructor
  intro _ _ _ G _ _ hk hg
  refine (h.bound hk hg).congr fun y => ?_
  by_cases he : G y = 0
  · rw [he, zero_mul, zero_mul]
  · rw [e _ (hk.ok he)]

theorem pull {U : View Y} (h : Bill V F p) (k : Y → X)
    (ho : ∀ y, U.ok y → V.ok (k y))
    (hr : ∀ s x y, U.ok x → U.ok y → U.rel s x y → V.rel s (k x) (k y)) :
    Bill U (fun y => F (k y)) p := by
  constructor
  intro _ _ _ _ u _ hu hg
  exact h.bound (k := k ∘ u) ⟨fun _ e => ho _ (hu.ok e), fun _ _ _ ex ey e =>
    hr _ _ _ (hu.ok ex) (hu.ok ey) (hu.rel ex ey e)⟩ hg

theorem more (h : Bill V F p) (w : W.More V) : Bill W F p :=
  h.pull id (fun _ h => w.ok h) (fun _ _ _ _ _ h => w.rel h)

theorem constant (V : View X) (a : ℂ) : Bill V (fun _ => a) 0 := by
  constructor
  intro Y _ L _ _ _ _ hg
  rw [zero_div]
  exact hg.mul (TP.const L a)

/-- Multiply in sequence; the second factor can exploit vanishing of the first. -/
theorem mul_if (h : Bill V F p) {c : X → Prop} (hc : ∀ x, V.ok x → F x ≠ 0 → c x)
    (h' : Bill (V.assuming c) H q) : Bill V (fun x => F x * H x) (p + q) := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.assuming c).Model L (fun y => G y * F (k y)) k := by
    constructor
    · intro y h
      obtain ⟨hy,hf⟩ := mul_ne_zero_iff.mp h
      exact ⟨hk.ok hy, hc _ (hk.ok hy) hf⟩
    · intro _ _ _ hx hy e
      exact hk.rel (mul_ne_zero_iff.mp hx).1 (mul_ne_zero_iff.mp hy).1 e
  rw [add_div, ← add_assoc]
  exact (h'.bound hm (h.bound hk hg)).congr fun _ => mul_assoc ..

theorem mul (h : Bill V F p) (h' : Bill V H q) : Bill V (fun x => F x * H x) (p + q) :=
  h.mul_if (c := fun _ => True) (by simp) (h'.more (V.assuming_more _))

theorem prod {I : Type*} {s : Finset I} {F : I → X → ℂ} {p : I → ℝ}
    (h : ∀ i ∈ s, Bill V (F i) (p i)) :
    Bill V (fun x => ∏ i ∈ s, F i x) (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on <;> simp_all
  · exact constant _ _
  · rename_i ih
    exact h.1.mul ih

/-- Sum over an auxiliary index. It can itself be distributed. -/
theorem sum [Fintype Y] (M : Layout Plane Y) {F : X → Y → ℂ}
    (h : Bill (V.add M) (fun z => F z.1 z.2) p) :
    Bill V (fun x => ∑ y, F x y) p := by
  constructor
  intro _ _ L G k _ hk hg
  have hm : (V.add M).Model (L.prod M) (fun z => G z.1) (fun z => (k z.1, z.2)) :=
    ⟨fun _ h => hk.ok h, fun _ _ _ hx hy e => ⟨hk.rel hx hy e.1, e.2⟩⟩
  exact (h.bound hm (hg.pull (L.local_fst M))).contract.congr
    fun x => (Finset.mul_sum Finset.univ (F (k x)) (G x)).symm

open scoped Classical

/-- Use a test for tuples of values to inform their respective sites.
The continuation `h'` may act as if these are available. -/
theorem tell [Finite Y] (M : Layout Plane Y) (f : X → Y)
    (h : Bill (V.add M) (fun z => if f z.1 = z.2 then 1 else 0) p)
    (h' : Bill (V.plus M f) F q) :
    Bill V F (p + q) := by
  let := Fintype.ofFinite Y
  refine (sum M (F := fun x y => (if f x = y then 1 else 0) * F x) ?_).congr
    (fun x _ => by simp)
  refine h.mul_if (c := fun z => f z.1 = z.2) (by simp) ?_
  refine h'.pull Prod.fst (fun _ h => h.1) ?_
  intro _ x y hx hy e
  refine ⟨e.1, ?_⟩
  rw [hx.2, hy.2]
  exact e.2

/-! ## Agreement with TP on layouts -/

variable {L : Layout Plane X}

/-- Extend partial local maps to local maps of product formats. -/
private theorem extend (L : Layout Plane X) (M : Layout Plane Y) (c : X → Prop) (f : X → Y)
    (hf : ∀ s x y, c x → c y → L.rel s x y → M.rel s (f x) (f y)) :
    ∃ g, L.Local M g ∧ ∀ x, c x → g x = f x := by
  -- For each coordinate, choose a representative in the support when possible.
  have (s) (a : L.Leg s) : ∃ y, ∀ x, c x → L.coord s x = a → M.rel s y (f x) := by
    by_cases h : ∃ x, c x ∧ L.coord s x = a
    · obtain ⟨x,hx,rfl⟩ := h
      exact ⟨f x, fun _ hy e => hf s _ _ hx hy ((L.coord_eq_iff ..).mp e.symm)⟩
    · exact ⟨f a.out, fun _ hy e => (h ⟨_, hy, e⟩).elim⟩
  choose r hr using this
  choose g hg using fun x => M.glue (f x) (fun s => r s (L.coord s x))
  refine ⟨g, ?_, ?_⟩
  · intro s x y e
    apply M.trans (hg x s)
    rw [(L.coord_eq_iff ..).mpr e]
    exact M.symm (hg y s)
  · intro x hx
    exact M.separate fun s => M.trans (hg x s) (hr s _ x hx rfl)

theorem of_tp [Finite X] (h : TP L F (p / Real.log 2)) :
    Bill (View.original L) F p := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g,ha,he⟩ := extend M L (fun y => G y ≠ 0) k (fun _ _ _ hx hy e => hk.rel hx hy e)
  refine (hg.mul (h.pull ha)).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]

theorem tp [Finite X] (h : Bill (View.original L) F p) : TP L F (p / Real.log 2) := by
  have hm : (View.original L).Model L (fun _ => 1) id :=
    ⟨fun _ _ => trivial, fun _ _ _ _ _ => id⟩
  simpa only [one_mul, id_eq, zero_add] using h.bound hm (TP.const _ _)

/-! ## Local factors and wires -/

theorem of_has {s : Plane} (h : V.Has s F) : Bill V F 0 := by
  constructor
  intro _ _ M G k _ hk hg
  obtain ⟨g, ha, he⟩ := extend M (Layout.atom s ℂ) (fun y => G y ≠ 0) (F ∘ k) (by
    rintro _ _ _ hx hy e rfl
    exact h (hk.ok hx) (hk.ok hy) (hk.rel hx hy e))
  rw [zero_div]
  refine (hg.mul ((M.local_atom_iff ..).mp ha).tp).congr fun y => ?_
  by_cases hy : G y = 0
  · rw [hy, zero_mul, zero_mul]
  · rw [he _ hy]; rfl

theorem mul_has (h : Bill V F p) {s : Plane} (g : V.Has s H) :
    Bill V (fun x => F x * H x) p :=
  (h.mul (of_has g)).mono (add_zero _).le

theorem eq [Finite Y] {s t : Plane} {f g : X → Y}
    (hf : V.Has s f) (hg : V.Has t g) :
    Bill V (fun x => if f x = g x then 1 else 0) (dist s t * logCard Y) := by
  have hu : Bill (View.original (Layout.wire s t Y)) (wire Y ℂ) (dist s t * logCard Y) := by
    apply of_tp
    rw [mul_div_assoc]
    exact tp_wire s t Y
  refine hu.pull (fun x => (f x, g x)) (fun _ _ => trivial) ?_
  intro _ _ _ hx hy e
  constructor
  · rintro rfl
    exact hf hx hy e
  · rintro rfl
    exact hg hx hy e

/-- Send a message. Use the new knowledge via `k`. -/
theorem send [Finite Y] {s : Plane} {f : X → Y}
    (hf : V.Has s f) (t : Plane)
    (k : ∀ W : View X, W.More V → W.Has t f → Bill W F p) :
    Bill V F (dist s t * logCard Y + p) :=
  tell (Layout.atom t Y) f (eq hf.up (V.has_snd t Y))
    (k _ (V.plus_more ..) (V.plus_has ..))

/-- One-argument local kernel with an additional sent variable. -/
theorem kernel [Finite Y] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → Z → ℂ) :
    Bill V (fun x => H (f x) (g x)) (dist s t * logCard Y) := by
  rw [← add_zero (dist s t * _)]
  exact send hf t fun _ w h => of_has ((h.pair (hg.more w)).map fun z => H z.1 z.2)

/-- Factorization through a wire. -/
theorem factor {I : Type} [Fintype I] {s t : Plane} {f : X → Y} {g : X → Z}
    (hf : V.Has s f) (hg : V.Has t g) (H : Y → I → ℂ) (K : Z → I → ℂ) :
    Bill V (fun x => ∑ i, H (f x) i * K (g x) i) (dist s t * logCard I) := by
  refine sum (Layout.atom s I) ?_
  rw [← zero_add (dist s t * _)]
  exact (of_has ((hf.up.pair (V.has_snd s I)).map fun z => H z.1 z.2)).mul
    (kernel (V.has_snd s I) hg.up fun i z => K z i)

/-- Local check, added to the view. -/
theorem check {s : Plane} {c : X → Prop} (hc : V.Has s c)
    (k : ∀ W : View X, W.More V → (∀ x, W.ok x → c x) → Bill W F p) :
    Bill V (fun x => (if c x then 1 else 0) * F x) p :=
  ((of_has (hc.map fun b => if b then 1 else 0)).mul_if (by simp)
    (k _ (V.assuming_more c) (fun _ h => h.2))).mono (zero_add _).le

end Bill

end OAI.NumberTheory.Transcendence.Exponential.Braid
