module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Model
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Lenses
-/

@[expose] public section

noncomputable section

/-!
## Window axioms for the lens construction

Paper 2, fc:standard:lens. In a pool endomorphism ring, normalized lengths.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

/-- Shifted reduced ranks at an evaluation. `pole a x` asserts `x` is
allowed (rational) and has pole at most `a`. Use `pole a x` = false for a < 0.
Only nonnegative shifts and
durations will be used here. -/
structure Aperture (d : Model k P) where
  pole : ℝ → d.R → Prop
  q : ℝ → ℝ → d.R → ℝ

namespace Aperture

variable (e : Aperture d)

structure Laws (rank : d.R → ℝ) : Prop where
  pole_scalar (c) : e.pole 0 (algebraMap k _ c)
  pole_mono {a b x} : e.pole a x → a ≤ b → e.pole b x
  pole_add {a x y} : e.pole a x → e.pole a y → e.pole a (x+y)
  pole_mul {a b x y} : e.pole a x → e.pole b y → e.pole (a+b) (x*y)
  pole_move {a x} : e.pole a x → ∀ p, e.pole a (d.move p x)
  nonneg {a s x} : e.pole a x → 0 ≤ s → 0 ≤ e.q a s x
  zero {s} : 0 ≤ s → e.q 0 s 0 = 0
  le_rank {a s x} : e.pole a x → 0 ≤ s → e.q a s x ≤ rank x
  add {a s x y} : e.pole a x → e.pole a y → 0 ≤ s →
    e.q a s (x+y) ≤ e.q a s x + e.q a s y
  mul {a b s x y} : e.pole a x → e.pole b y → 0 ≤ s →
    e.q (a+b) s (x*y) ≤ min (e.q a s x) (e.q b s y)
  move {a s x} : e.pole a x → 0 ≤ s → ∀ p, e.q a s (d.move p x) = e.q a s x
  mono {a s t x} : e.pole a x → 0 ≤ s → s ≤ t → e.q a s x ≤ e.q a t x
  shift {a b s x} : e.pole a x → 0 ≤ b → 0 < s →
    (s+b) * e.q (a+b) (s+b) x = s * e.q a s x

end Aperture
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## Lens nullity and quantitative bounds
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

/-- Sequence lens data, including residues as the case of zero scale
and filter principal at one index. -/
structure Lens (d : Model k P) where
  e : ℕ → Aperture d
  s : ℕ → ℝ
  u : Filter ℕ
  nonneg (n) : 0 ≤ s n
  rank : d.R → ℝ
  law (n) : (e n).Laws rank

namespace Lens

variable (l : Lens d)

/-- A common bound. -/
structure Bound (a : ℝ) (x : ℕ → d.R) : Prop where
  nonneg : 0 ≤ a
  pole : ∀ᶠ n in l.u, (l.e n).pole (a*l.s n) (x n)

def Safe (x : ℕ → d.R) := ∃ a, l.Bound a x

structure Test (a r : ℝ) (x : ℕ → d.R) : Prop extends l.Bound a x where
  small (t : ℝ) : 0 < t → ∀ᶠ n in l.u, (l.e n).q (a*l.s n) (t*l.s n) (x n) ≤ r

def Small (r : ℝ) (x : ℕ → d.R) := ∃ a, l.Test a r x

theorem Bound.scalar (c) : l.Bound 0 (algebraMap k _ c) :=
  ⟨le_rfl, .of_forall fun n => by rw [zero_mul]; exact (l.law n).pole_scalar c⟩

theorem zero : l.Small 0 0 := by
  have h := Bound.scalar l 0
  rw [map_zero] at h
  refine ⟨0,h,fun t ht => .of_forall fun n => ?_⟩
  rw [zero_mul]
  exact ((l.law n).zero (mul_nonneg ht.le (l.nonneg n))).le

variable {l} {a b r r' : ℝ} {x y : ℕ → d.R}

theorem Bound.mono (h : l.Bound a x) (g : a ≤ b) : l.Bound b x :=
  ⟨h.nonneg.trans g, h.pole.mono fun n hn => (l.law n).pole_mono hn
    (mul_le_mul_of_nonneg_right g (l.nonneg n))⟩

theorem Bound.add (h : l.Bound a x) (g : l.Bound a y) : l.Bound a (x+y) := by
  refine ⟨h.nonneg,?_⟩
  filter_upwards [h.pole,g.pole] with n hx hy
  exact (l.law n).pole_add hx hy

theorem Bound.mul (h : l.Bound a x) (g : l.Bound b y) : l.Bound (a+b) (x*y) := by
  refine ⟨add_nonneg h.nonneg g.nonneg,?_⟩
  filter_upwards [h.pole,g.pole] with n hx hy
  rw [add_mul]
  exact (l.law n).pole_mul hx hy

theorem Bound.move (h : l.Bound a x) (p) : l.Bound a (fun n => d.move p (x n)) :=
  ⟨h.nonneg,h.pole.mono fun n hn => (l.law n).pole_move hn p⟩

theorem Safe.add (h : l.Safe x) (g : l.Safe y) : l.Safe (x+y) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  exact ⟨max a b, (h.mono (le_max_left ..)).add (g.mono (le_max_right ..))⟩

theorem Safe.mul (h : l.Safe x) (g : l.Safe y) : l.Safe (x*y) :=
  ⟨_,h.choose_spec.mul g.choose_spec⟩

theorem Safe.move (h : l.Safe x) (p) : l.Safe (fun n => d.move p (x n)) :=
  ⟨_,h.choose_spec.move p⟩

theorem Test.mono (h : l.Test a r x) (g : a ≤ b) : l.Test b r x := by
  refine ⟨h.toBound.mono g,fun t ht => ?_⟩
  filter_upwards [h.pole,h.small t ht] with n hx hs
  have hb := (l.law n).pole_mono ((l.law n).pole_scalar 1)
    (sub_nonneg.mpr (mul_le_mul_of_nonneg_right g (l.nonneg n)))
  have m := (l.law n).mul hb hx (mul_nonneg ht.le (l.nonneg n))
  rw [map_one, one_mul, sub_add_cancel] at m
  exact m.trans ((min_le_right ..).trans hs)

theorem Small.mono (h : l.Small r x) (g : r ≤ r') : l.Small r' x := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,h.toBound,fun t ht => (h.small t ht).mono fun _ h => h.trans g⟩

theorem Small.move (h : l.Small r x) (p) : l.Small r (fun n => d.move p (x n)) := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,h.toBound.move p,fun t ht => ?_⟩
  filter_upwards [h.pole,h.small t ht] with n hx hs
  rw [(l.law n).move hx (mul_nonneg ht.le (l.nonneg n))]
  exact hs

theorem Small.add (h : l.Small r x) (g : l.Small r' y) : l.Small (r+r') (x+y) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  have H := h.mono (le_max_left _ b)
  have G := g.mono (le_max_right a _)
  refine ⟨_,H.toBound.add G.toBound,fun t ht => ?_⟩
  filter_upwards [H.pole,G.pole,H.small t ht,G.small t ht] with n hx hy h1 h2
  exact ((l.law n).add hx hy (mul_nonneg ht.le (l.nonneg n))).trans (add_le_add h1 h2)

theorem Small.mul (h : l.Small r x) (g : l.Safe y) : l.Small r (x*y) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  refine ⟨_,h.toBound.mul g,fun t ht => ?_⟩
  filter_upwards [h.pole,g.pole,h.small t ht] with n hx hy hr
  rw [add_mul]
  exact (le_min_iff.mp ((l.law n).mul hx hy (mul_nonneg ht.le (l.nonneg n)))).1.trans hr

theorem Safe.mul_small (h : l.Safe x) (g : l.Small r y) : l.Small r (x*y) := by
  obtain ⟨a,h⟩ := h; obtain ⟨b,g⟩ := g
  refine ⟨_,h.mul g.toBound,fun t ht => ?_⟩
  filter_upwards [h.pole,g.pole,g.small t ht] with n hx hy hr
  rw [add_mul]
  exact (le_min_iff.mp ((l.law n).mul hx hy (mul_nonneg ht.le (l.nonneg n)))).2.trans hr

theorem Small.of_rank (h : l.Safe x) (j : ∀ᶠ n in l.u, l.rank (x n) ≤ r) : l.Small r x := by
  obtain ⟨a,h⟩ := h
  refine ⟨a,h,fun t ht => ?_⟩
  filter_upwards [h.pole,j] with n hx hr
  exact ((l.law n).le_rank hx (mul_nonneg ht.le (l.nonneg n))).trans hr

variable (l) in
def Null (x) := ∀ r, 0 < r → l.Small r x

theorem Null.add (h : l.Null x) (g : l.Null y) : l.Null (x+y) := by
  intro r hr
  rw [← add_halves r]
  exact (h _ (half_pos hr)).add (g _ (half_pos hr))

theorem Test.lower (hr : 0 ≤ r) (hc : 0 ≤ b) (h : l.Test (a+b) r x)
    (g : l.Bound a x) : l.Test a (r+r) x := by
  refine ⟨g, fun t ht => ?_⟩
  let m := t+b
  have hv := add_pos_of_pos_of_nonneg ht hc
  filter_upwards [g.pole,h.small (m+b) (add_pos_of_pos_of_nonneg hv hc)] with n hx hq
  rcases (l.nonneg n).eq_or_lt with e | e
  · rw [← e, mul_zero, mul_zero] at hq ⊢
    exact hq.trans (le_add_of_nonneg_right hr)
  rw [add_mul, add_mul m] at hq
  apply ((l.law n).mono hx (mul_pos ht e).le
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hc) e.le)).trans
  apply le_of_mul_le_mul_left _ (mul_pos hv e)
  rw [← (l.law n).shift hx (mul_nonneg hc e.le) (mul_pos hv e)]
  apply (mul_le_mul_of_nonneg_left hq
    (add_nonneg (mul_pos hv e).le (mul_nonneg hc e.le))).trans
  rw [add_mul _ _ r,mul_add _ r r]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht.le) e.le) hr)

/-- Exact characterization of nullity; any shift works. -/
theorem Bound.null_iff (h : l.Bound a x) :
    l.Null x ↔ ∀ r, 0 < r → ∀ t, 0 < t →
      ∀ᶠ n in l.u, (l.e n).q (a*l.s n) (t*l.s n) (x n) ≤ r := by
  constructor
  · intro g r hr
    obtain ⟨b,hb⟩ := g _ (half_pos hr)
    rw [← add_halves r]
    exact (Test.lower (half_pos hr).le hb.nonneg
      (hb.mono (le_add_of_nonneg_left h.nonneg)) h).small
  · exact fun j r hr => ⟨a,h,j r hr⟩

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## The lens operator model
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

namespace Lens
open scoped Classical

def On (x : ℕ → d.R) (t : Finset P.I) := ∀ n, x n ∈ d.onWord t

variable (l : Lens d)

/-- Sequences with allowed poles and common finite support. -/
def seq : Subalgebra k (ℕ → d.R) where
  carrier := {x | l.Safe x ∧ ∃ t, On x t}
  add_mem' := by
    rintro x y ⟨u,s,g⟩ ⟨v,t,h⟩
    exact ⟨u.add v,s ∪ t,fun n => (d.onWord _).add_mem
      (d.mono Finset.subset_union_left (g n))
      (d.mono Finset.subset_union_right (h n))⟩
  mul_mem' := by
    rintro x y ⟨u,s,g⟩ ⟨v,t,h⟩
    exact ⟨u.mul v,s ∪ t,fun n => (d.onWord _).mul_mem
      (d.mono Finset.subset_union_left (g n))
      (d.mono Finset.subset_union_right (h n))⟩
  algebraMap_mem' c := ⟨⟨_, Bound.scalar l c⟩,∅,fun _ => (d.onWord _).algebraMap_mem c⟩

def word (t : Finset P.I) : Subalgebra k l.seq where
  carrier := {x | On x.val t}
  add_mem' hx hy n := (d.onWord t).add_mem (hx n) (hy n)
  mul_mem' hx hy n := (d.onWord t).mul_mem (hx n) (hy n)
  algebraMap_mem' c _ := (d.onWord t).algebraMap_mem c

theorem safe (x : l.seq) : l.Safe x := x.property.1

def moveSeq (p : P.Move) : l.seq →ₐ[k] l.seq :=
  (AlgHom.pi fun n => (d.move p).comp ((Pi.evalAlgHom _ _ n).comp l.seq.val)).codRestrict _
    fun x => by
      obtain ⟨s,g⟩ := x.property.2
      exact ⟨(l.safe x).move p, _, fun n => d.move_mem p (g n)⟩

def ideal : Ideal l.seq where
  carrier := {x | l.Null x}
  zero_mem' := fun _ hr => l.zero.mono hr.le
  add_mem' := Null.add
  smul_mem' x _ h := fun _ hr => (l.safe x).mul_small (h _ hr)

instance : l.ideal.IsTwoSided :=
  ⟨fun b h _ hr => (h _ hr).mul (l.safe b)⟩

def R := l.seq ⧸ l.ideal

instance : Ring l.R := inferInstanceAs (Ring (l.seq ⧸ l.ideal))
instance : Algebra k l.R := inferInstanceAs (Algebra k (l.seq ⧸ l.ideal))

def send : l.seq →ₐ[k] l.R := Ideal.Quotient.mkₐ k l.ideal

theorem send_zero (x) : l.send x = 0 ↔ l.Null x := Ideal.Quotient.eq_zero_iff_mem

theorem send_surj : Function.Surjective l.send :=
  Ideal.Quotient.mkₐ_surjective _ _

def move (p : P.Move) : l.R →ₐ[k] l.R :=
  Ideal.Quotient.liftₐ _ (l.send.comp (l.moveSeq p))
    fun _ h => (l.send_zero _).mpr (fun _ hr => (h _ hr).move p)

theorem move_send (p) (x) : l.move p (l.send x) = l.send (l.moveSeq p x) := rfl

def model : Model k P where
  R := l.R
  onWord s := (l.word s).map l.send
  mono := by
    rintro s t g _ ⟨x,h,rfl⟩
    exact ⟨x,fun n => d.mono g (h n),rfl⟩
  cover x := by
    obtain ⟨x,rfl⟩ := l.send_surj x
    obtain ⟨s,h⟩ := x.property.2
    exact ⟨s,x,h,rfl⟩
  commute := by
    rintro s t _ _ ⟨x,h,rfl⟩ ⟨y,g,rfl⟩ e
    have c : Commute x y := Subtype.ext (funext fun n => d.commute (h n) (g n) e)
    exact c.map l.send
  move := l.move
  move_mem := by
    rintro s _ p ⟨x,h,rfl⟩
    exact ⟨l.moveSeq p x, fun n => d.move_mem p (h n), rfl⟩
  move_congr := by
    rintro s _ p q ⟨x,h,rfl⟩ e
    change l.move p (l.send x) = l.move q (l.send x)
    rw [move_send,move_send]
    exact congrArg _ (Subtype.ext (funext fun n => d.move_congr (h n) e))
  move_one x := by
    obtain ⟨x,rfl⟩ := l.send_surj x
    rw [move_send]
    exact congrArg _ (Subtype.ext (funext fun _ => d.move_one _))
  move_mul p q x := by
    obtain ⟨x,rfl⟩ := l.send_surj x
    rw [move_send,move_send,move_send]
    exact congrArg _ (Subtype.ext (funext fun _ => d.move_mul p q _))

theorem send_onWord {x : l.seq} {s} (h : On x.val s) :
    l.send x ∈ l.model.onWord s :=
  ⟨x,h,rfl⟩

open Cardinal

theorem model_size (s) : #(l.model.onWord s) ≤ #(ℕ → d.onWord s) := by
  let f : l.word s → l.model.onWord s := fun x => ⟨_,l.send_onWord x.property⟩
  have h : Function.Surjective f := by
    rintro ⟨_,x,h,rfl⟩; exact ⟨⟨x,h⟩,rfl⟩
  let g : l.word s → ℕ → d.onWord s := fun x n => ⟨_,x.property n⟩
  have j : Function.Injective g := fun _ _ e =>
    Subtype.ext (Subtype.ext (funext fun n => congrArg Subtype.val (congrFun e n)))
  exact (mk_le_of_surjective h).trans (mk_le_of_injective j)

/-- Commutation passes to limits with generic rank control,
via a common shift in each rank estimate separately. -/
theorem commute_of_approx (x : l.seq) (y : l.model.R)
    (h : ∀ r, 0 < r → ∃ z : l.seq, Commute (l.send z) y ∧
      ∀ᶠ n in l.u, l.rank (x.val n - z.val n) ≤ r) :
    Commute (l.send x) y := by
  obtain ⟨y,rfl⟩ := l.send_surj y
  change l.send x * l.send y = l.send y * l.send x
  rw [← map_mul, ← map_mul, ← sub_eq_zero, ← map_sub, l.send_zero]
  intro r hr
  obtain ⟨z,c,g⟩ := h _ (half_pos (half_pos hr))
  have m : l.Null ↑(z*y-y*z) := (l.send_zero _).mp (by
    rw [map_sub,map_mul,map_mul]
    exact sub_eq_zero.mpr c)
  have s := Small.of_rank (l.safe (x-z)) g
  have id : ∀ (A : Type) [Ring A] (x y z : A),
      x*y-y*x = (x-z)*y + (-y)*(x-z) + (z*y-y*z) := by
    intro A _ x y z; rw [neg_mul,sub_mul,mul_sub]; abel
  have eq : x*y-y*x = (x-z)*y + (-y)*(x-z) + (z*y-y*z) := id _ ..
  rw [eq]
  have t := (s.mul (l.safe y)).add ((l.safe (-y)).mul_small s)
  have t' := t.add (m _ (half_pos hr))
  rw [add_halves, add_halves] at t'
  exact t'

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
