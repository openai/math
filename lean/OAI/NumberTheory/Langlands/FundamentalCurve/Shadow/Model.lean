module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Shadows: observable chart

This file defines the ring in Paper 2 fc:stack:observable and proves it is a
commutative algebra. It works equally for many-index backgrounds as in
fc:topos:operators. We use a single large pool of rows for all backgrounds;
the tokens assigned to its rows may depend on the background. A model has
a (possibly noncommutative) operator algebra on these row wires, union of
subalgebras on finite subsets. Slots are identified by rows, so cylinder
identities don't require dependent casts.

Our convention allows arbitrary named finite spectator configurations:
a seed on one wire has a finite set of other tensor positions as spectator.
This still gives a wire in the paper, the tensor product of those spectators.
When defining colors we allow distinguishing differently named isomorphic
spectators. We quotient position names only by wire-preserving reindexing
of the pool. Thus the exact set of tokens may reflect a naming convention;
we don't claim that two choices give definitionally the same chart.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open scoped Cardinal
open scoped Classical
universe u

/-- The common pool of rows for all stages in a comparison.
Every wire has κ copies. -/
structure Pool (W : Type u) where
  I : Type u
  κ : Cardinal.{u}
  wire : I → W
  large : 𝔠 < κ
  size : #I ≤ κ
  fiber (w : W) : #{i | wire i = w} = κ

variable {W : Type u}

/-- Monoid of wire-preserving injections of the pool. -/
abbrev Pool.Move (P : Pool W) := Place P.wire P.wire

variable (k : Type u) [CommRing k] (P : Pool W)

/-- Operator model on the wires. Supposing that tensoring by a wire is
faithful, identify the finite rings with subrings of a single ring. -/
structure Model where
  R : Type u
  [ring : Ring R]
  [alg : Algebra k R]
  onWord : Finset P.I → Subalgebra k R
  mono : Monotone onWord
  cover (x : R) : ∃ s, x ∈ onWord s
  commute {s t : Finset P.I} {x y : R} :
    x ∈ onWord s → y ∈ onWord t → Disjoint s t → Commute x y
  move : P.Move → R →ₐ[k] R
  move_mem {s} {x} (p : P.Move) :
    x ∈ onWord s → move p x ∈ onWord (s.map p.emb)
  move_congr {s} {x} {p q : P.Move} :
    x ∈ onWord s → (∀ i ∈ s, p i = q i) → move p x = move q x
  move_one (x : R) : move 1 x = x
  move_mul (p q : P.Move) (x : R) : move (p*q) x = move p (move q x)

attribute [instance] Model.ring Model.alg

variable {k P}

/-- Two supports overlap only (possibly) at row `i`. -/
def OnlyAt {I : Type*} (i : I) (s t : Finset I) : Prop :=
  ∀ j ∈ s, j ∈ t → j = i

variable {M : Type u} (m : M → Model k P)

/-- Families of operators, one in each model of `m`. -/
abbrev Families := ∀ a, (m a).R

/-- Move a family along a wire-preserving injection. -/
def moveFamily (p : P.Move) (x : Families m) : Families m :=
  fun a => (m a).move p (x a)

/-- A token (=color) specifies allowed seeds in each model, with
arbitrary placements of the spectator (all rows of s except i). -/
@[ext]
structure Token where
  wire : W
  seed : (i : P.I) → (a : M) → Finset P.I → (m a).R → Prop
  valid {i a s x} : seed i a s x →
    P.wire i = wire ∧ i ∈ s ∧ x ∈ (m a).onWord s
  move {i a s x} (p : P.Move) : seed i a s x →
    seed (p i) a (s.map p.emb) ((m a).move p x)
  commute {i a s t x y} :
    seed i a s x → seed i a t y → OnlyAt i s t → Commute x y

/-- The full palette, assigning compatible tokens to rows. -/
structure Palette where
  color : P.I → Token m
  wire (i : P.I) : (color i).wire = P.wire i
  full (t : Token m) : #{i | color i = t} = P.κ

/-- Background operators on each finite word. -/
structure Background where
  bg : Finset P.I → Subalgebra k (Families m)
  mono : Monotone bg
  valid {s x} : x ∈ bg s → ∀ a, x a ∈ (m a).onWord s
  move {s x} (p : P.Move) : x ∈ bg s → moveFamily m p x ∈ bg (s.map p.emb)

/-- Background and token choices. -/
structure Stage extends Background m, Palette m

variable {m}

/-- A test on `i`, supported on `t`, commuting on one overlap with token `c`. -/
def Token.GoodAt (c : Token m) (i : P.I) (a : M) (t : Finset P.I)
    (y : (m a).R) : Prop :=
  ∀ s x, c.seed i a s x → OnlyAt i s t → Commute x y

namespace Stage

variable (B : Stage m)

/-- Test on word s (with spectator supported in t \ s), commuting on one
overlap with its seeds. -/
structure Good (s : Finset P.I) (a : M) (t : Finset P.I) (y : (m a).R) : Prop where
  sub : s ⊆ t
  supp : y ∈ (m a).onWord t
  seed (i) : i ∈ s → (B.color i).GoodAt i a t y

/-- The commutations required of an observable, in one model. -/
def Accept (s : Finset P.I) (a : M) (x : (m a).R) : Prop :=
  ∀ t y, B.Good s a t y → Commute x y

/-- Observable on word s. -/
structure Obs (s : Finset P.I) (x : Families m) : Prop where
  bg : x ∈ B.bg s
  accept (a : M) : B.Accept s a (x a)

variable {B}
variable {s t : Finset P.I} {a : M}

theorem Good.mono {u y} (h : B.Good t a u y) (hst : s ⊆ t) : B.Good s a u y :=
  ⟨hst.trans h.sub, h.supp, fun i hi => h.seed i (hst hi)⟩

theorem Accept.mono {x} (h : B.Accept s a x) (hst : s ⊆ t) : B.Accept t a x :=
  fun _ _ hy => h _ _ (hy.mono hst)

/-- A seed is itself a good test on any word with suitable overlap. -/
theorem good_seed {i : P.I} {y : (m a).R} (_hi : i ∈ s)
    (hy : (B.color i).seed i a t y) (ho : OnlyAt i t s) :
    B.Good s a (s ∪ t) y := by
  have ys := ((B.color i).valid hy).2.2
  refine ⟨Finset.subset_union_left, (m a).mono Finset.subset_union_right ys, ?_⟩
  intro j hj u z hz hu
  by_cases h : i = j
  · subst j
    exact (B.color i).commute hz hy
      (fun l hl ht => hu l hl (Finset.subset_union_right ht))
  · apply (m a).commute ((B.color j).valid hz).2.2 ys
    rw [Finset.disjoint_left]
    intro l hl ht
    have hlj := hu l hl (Finset.subset_union_right ht)
    subst l
    exact h (ho j ht hj).symm

theorem Accept.goodAt {i : P.I} {x} (h : B.Accept s a x) (hi : i ∈ s) :
    (B.color i).GoodAt i a s x :=
  fun _ _ hy ho => (h _ _ (good_seed hi hy ho)).symm

theorem Obs.mono {x} (h : B.Obs s x) (hst : s ⊆ t) : B.Obs t x :=
  ⟨B.mono hst h.bg, fun a => (h.accept a).mono hst⟩

theorem Obs.supp {x} (h : B.Obs s x) (a : M) : x a ∈ (m a).onWord s :=
  B.valid h.bg a

theorem Obs.good {x} (h : B.Obs s x) (a : M) : B.Good s a s (x a) :=
  ⟨le_rfl, h.supp a, fun _ hi => (h.accept a).goodAt hi⟩

theorem Obs.commute {x y} (hx : B.Obs s x) (hy : B.Obs t y) : Commute x y := by
  have hx' := hx.mono (t := s ∪ t) Finset.subset_union_left
  have hy' := hy.mono (t := s ∪ t) Finset.subset_union_right
  exact funext fun a => hx'.accept a _ _ (hy'.good a)

theorem Obs.add {x y} (hx : B.Obs s x) (hy : B.Obs s y) : B.Obs s (x + y) :=
  ⟨(B.bg s).add_mem hx.bg hy.bg, fun a _ _ hz =>
    (hx.accept a _ _ hz).add_left (hy.accept a _ _ hz)⟩

theorem Obs.mul {x y} (hx : B.Obs s x) (hy : B.Obs s y) : B.Obs s (x * y) :=
  ⟨(B.bg s).mul_mem hx.bg hy.bg, fun a _ _ hz =>
    (hx.accept a _ _ hz).mul_left (hy.accept a _ _ hz)⟩

variable (B)

theorem obs_algebraMap (s) (x : k) : B.Obs s (algebraMap k _ x) :=
  ⟨(B.bg s).algebraMap_mem x, fun _ _ z _ => Algebra.commutes x z⟩

/-- Observable algebra on a finite word. -/
def wordRing (s : Finset P.I) : Subalgebra k (Families m) where
  carrier := {x | B.Obs s x}
  add_mem' := Obs.add
  mul_mem' := Obs.mul
  algebraMap_mem' := B.obs_algebraMap s

/-- Union of word rings. -/
def chartAlg : Subalgebra k (Families m) where
  carrier := {x | ∃ s, B.Obs s x}
  add_mem' := by
    rintro x y ⟨s,hx⟩ ⟨t,hy⟩
    exact ⟨s ∪ t, (hx.mono Finset.subset_union_left).add (hy.mono Finset.subset_union_right)⟩
  mul_mem' := by
    rintro x y ⟨s,hx⟩ ⟨t,hy⟩
    exact ⟨s ∪ t, (hx.mono Finset.subset_union_left).mul (hy.mono Finset.subset_union_right)⟩
  algebraMap_mem' x := ⟨∅, B.obs_algebraMap _ x⟩

/-- The observable ring on the chart of fc:stack:chart. -/
def Chart : Type u := B.chartAlg

instance : CommRing B.Chart where
  __ := (inferInstance : Ring B.chartAlg)
  mul_comm x y := by
    change (_ * _ : B.chartAlg) = _
    apply Subtype.ext
    obtain ⟨x,s,hx⟩ := x
    obtain ⟨y,t,hy⟩ := y
    exact hx.commute hy

instance : Algebra k B.Chart := (inferInstance : Algebra k B.chartAlg)

/-- The operator-valued interpretation on all models. -/
def values : B.Chart →ₐ[k] Families m := B.chartAlg.val

theorem values_injective : Function.Injective B.values :=
  Subtype.val_injective

/-- Interpretation in a single model. -/
def read (a : M) : B.Chart →ₐ[k] (m a).R :=
  (Pi.evalAlgHom k _ a).comp B.values

@[simp]
theorem values_apply (x : B.Chart) (a : M) : B.values x a = B.read a x := rfl

/-- Subalgebra of the chart on word s. -/
def word (s : Finset P.I) : Subalgebra k B.Chart :=
  (B.wordRing s).comap B.values

theorem mem_word (s) (x : B.Chart) :
    x ∈ B.word s ↔ B.Obs s (B.values x) := .rfl

theorem word_mono : Monotone B.word :=
  fun _ _ hst _ hx => Obs.mono hx hst

variable {B}

@[ext]
theorem Chart.ext {x y : B.Chart} (h : ∀ a, B.read a x = B.read a y) : x = y :=
  B.values_injective (funext h)

theorem Chart.cover (x : B.Chart) : ∃ s, x ∈ B.word s := by
  obtain ⟨_,hx⟩ := x
  exact hx

/-- Regard an observable family as a chart element. -/
def Obs.chart {x} (h : B.Obs s x) : B.Chart := ⟨x, s, h⟩

@[simp]
theorem Obs.values_chart {x} (h : B.Obs s x) : B.values h.chart = x := rfl

@[simp]
theorem Obs.read_chart {x} (h : B.Obs s x) (a : M) : B.read a h.chart = x a := rfl

theorem Obs.chart_mem {x} (h : B.Obs s x) : h.chart ∈ B.word s := h

instance [Nonempty M] [∀ a, Nontrivial (m a).R] : Nontrivial B.Chart :=
  let a : M := Classical.arbitrary M
  (B.read a).toRingHom.domain_nontrivial

/-- Monoid acting on chart functions (action in Subst.lean). -/
abbrev Rows (B : Stage m) := Place B.color B.color

end Stage
end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
