module

public import Mathlib.Order.GaloisConnection.Basic
public import Mathlib.Order.ModularLattice
public import Mathlib.Algebra.Order.Group.Defs
import Mathlib.Algebra.Order.Group.Basic

/-!
# Fitting decomposition in a modular lattice

A `RankAdjunction` relates the rank defects of an image and a preimage. On an invariant
interval, equality of the images of an endomorphism and its square gives complementary image
and kernel. Invariant elements split along this pair.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

/-! ## Mixed joins -/

variable {X Y Z : Type*} [Lattice X] [Lattice Y] [Lattice Z]

/-- Two axes `i, j` spanning an interval from base `p` to top `b`. -/
structure Axes (p b i j : X) : Prop where
  inf : i ⊓ j = p
  sup : i ⊔ j = b

namespace Axes

variable {p b i j x y : X}

lemma symm (a : Axes p b i j) : Axes p b j i :=
  ⟨(inf_comm ..).trans a.inf, (sup_comm ..).trans a.sup⟩

lemma low (a : Axes p b i j) : p ≤ i := a.inf ▸ inf_le_left

lemma high (a : Axes p b i j) : i ≤ b := a.sup ▸ le_sup_left

lemma cross (a : Axes p b i j) (hx : p ≤ x) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) : x ⊓ y = p :=
  (show x ⊓ y ≤ p from (inf_le_inf hxi hyj).trans_eq a.inf).antisymm (le_inf hx hy)

variable [IsModularLattice X] [IsModularLattice Y]

lemma weave (a : Axes p b i j) (hxi : x ≤ i)
    (hy : p ≤ y) (hyj : y ≤ j) :
    (x ⊔ j) ⊓ (i ⊔ y) = x ⊔ y := by
  rw [sup_inf_assoc_of_le _ (hxi.trans le_sup_left),
      inf_comm, sup_comm i, sup_inf_assoc_of_le _ hyj,
      a.inf, sup_eq_left.mpr hy]

lemma map_sup_axis (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) :
    f (x ⊔ j) = f x ⊔ f j := by
  calc
    _ = (f j ⊔ f i) ⊓ f (x ⊔ j) := by
      rw [a'.symm.sup, inf_eq_right.mpr
        (mono (sup_le (hxi.trans a.high) a.symm.high))]
    _ = _ := by
      rw [sup_inf_assoc_of_le _ (mono le_sup_right), inf_comm,
          ← hf, sup_inf_assoc_of_le _ hxi, a.symm.inf, sup_eq_left.mpr hx, sup_comm]

lemma map_sup (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hx : p ≤ x) (hxi : x ≤ i) (hy : p ≤ y) (hyj : y ≤ j) :
    f (x ⊔ y) = f x ⊔ f y := by
  rw [← a.weave hxi hy hyj, hf, a.map_sup_axis mono hf a' hx hxi,
      sup_comm i, a.symm.map_sup_axis mono hf a'.symm hy hyj, sup_comm (f y)]
  exact a'.weave (mono hxi) (mono hy) (mono hyj)

lemma map_inf (a : Axes p b i j) {f : X → Y} (mono : Monotone f)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (a' : Axes (f p) (f b) (f i) (f j))
    (hix : i ≤ x) (hx : x ≤ b) (hjy : j ≤ y) (hy : y ≤ b) :
    f (x ⊓ y) = f x ⊓ f y :=
  map_sup (X := Xᵒᵈ) (Y := Yᵒᵈ) (p := b) (b := p) (i := i) (j := j)
    ⟨a.sup,a.inf⟩ mono.dual hf ⟨a'.sup,a'.inf⟩ hx hix hy hjy

end Axes

/-! ## Length and defect -/

/-- Length score for an ordered lattice. Strict increase and valuation.
We don't build modularity into it. -/
structure Score (X H : Type*) [Lattice X] [AddCommGroup H] [PartialOrder H] where
  length : X → H
  strict : StrictMono length
  valn (x y : X) :
    length (x ⊔ y) + length (x ⊓ y) = length x + length y

variable {H : Type*} [AddCommGroup H] [PartialOrder H]

namespace Score

variable (s : Score X H) {x y : X}

def D (x y : X) : H := s.length (x ⊔ y) - s.length y

lemma join (x y : X) : s.D x y = s.length (x ⊔ y) - s.length y := rfl

lemma meet (x y : X) : s.D x y = s.length x - s.length (x ⊓ y) :=
  sub_eq_sub_iff_add_eq_add.mpr (s.valn _ _)

lemma mono : Monotone s.length := s.strict.monotone

lemma eq_of_le (h : x ≤ y) (h' : s.length y ≤ s.length x) : x = y :=
  by_contra fun hn => (s.strict (h.lt_of_ne hn)).not_ge h'

lemma zero : s.D x y = 0 ↔ x ≤ y := by
  rw [s.join, sub_eq_zero]
  exact ⟨fun h => sup_eq_right.mp (s.eq_of_le le_sup_right h.le).symm,
    fun h => congrArg _ (sup_eq_right.mpr h)⟩

lemma gap (h : y ≤ x) : s.D x y = s.length x - s.length y := by
  rw [s.join, sup_eq_left.mpr h]

lemma D_join (x y : X) : s.D (y ⊔ x) y = s.D x y := by
  rw [s.gap le_sup_left, sup_comm]; rfl

lemma D_meet (x y : X) : s.D x (x ⊓ y) = s.D x y := by
  rw [s.gap inf_le_left, s.meet]

variable [IsOrderedAddMonoid H]

lemma D_mono (h : x ≤ y) (z : X) : s.D x z ≤ s.D y z :=
  sub_le_sub_right (s.mono (sup_le_sup h le_rfl)) _

lemma D_anti (h : x ≤ y) (z : X) : s.D z y ≤ s.D z x := by
  rw [s.meet, s.meet]
  exact sub_le_sub_left (s.mono (inf_le_inf le_rfl h)) _

lemma eq_of_gap (h : x ≤ y) {p : X} (hp : p ≤ x)
    (h' : s.D y p ≤ s.D x p) : x = y := by
  rw [s.gap (hp.trans h), s.gap hp] at h'
  exact s.eq_of_le h ((sub_le_sub_iff_right _).mp h')

end Score

/-- Pair of adjoint arrows satisfying the rank identity. -/
structure RankAdjunction (s : Score X H) (t : Score Y H) where
  push : X → Y
  pull : Y → X
  rank (x : X) (y : Y) : t.D (push x) y = s.D x (pull y)

variable {s : Score X H} {t : Score Y H} {u : Score Z H}

namespace RankAdjunction

def one (s : Score X H) : RankAdjunction s s :=
  ⟨id,id, fun _ _ => rfl⟩

def comp (f : RankAdjunction t u) (g : RankAdjunction s t) : RankAdjunction s u :=
  ⟨fun x => f.push (g.push x), fun y => g.pull (f.pull y),
   fun _ _ => (f.rank ..).trans (g.rank ..)⟩

lemma one_push (x : X) : (one s).push x = x := rfl
lemma one_pull (x : X) : (one s).pull x = x := rfl
lemma comp_push (f : RankAdjunction t u) (g : RankAdjunction s t) (x : X) :
    (f.comp g).push x = f.push (g.push x) := rfl
lemma comp_pull (f : RankAdjunction t u) (g : RankAdjunction s t) (z : Z) :
    (f.comp g).pull z = g.pull (f.pull z) := rfl

variable (f : RankAdjunction s t)

lemma adj {x : X} {y : Y} : f.push x ≤ y ↔ x ≤ f.pull y := by
  rw [← t.zero, f.rank, s.zero]

lemma gc : GaloisConnection f.push f.pull := fun _ _ => f.adj

lemma unit (x : X) : x ≤ f.pull (f.push x) := f.adj.mp le_rfl

lemma counit (y : Y) : f.push (f.pull y) ≤ y := f.adj.mpr le_rfl

lemma ext {f g : RankAdjunction s t} (h : ∀ x, f.push x = g.push x) : f = g := by
  have k : f.pull = g.pull := funext (fun _ => f.gc.u_unique g.gc h)
  have := funext h
  cases f; cases g; cases this; cases k; rfl

lemma push_mono : Monotone f.push := f.gc.monotone_l

lemma pull_mono : Monotone f.pull := f.gc.monotone_u

lemma push_sup (x y : X) : f.push (x ⊔ y) = f.push x ⊔ f.push y :=
  f.gc.l_sup

lemma pull_inf (x y : Y) : f.pull (x ⊓ y) = f.pull x ⊓ f.pull y :=
  f.gc.u_inf

variable [IsOrderedAddMonoid H]

lemma push_le (x y : X) : t.D (f.push x) (f.push y) ≤ s.D x y :=
  (f.rank ..).trans_le (s.D_anti (f.unit y) x)

lemma pull_le (x y : Y) : s.D (f.pull x) (f.pull y) ≤ t.D x y :=
  (f.rank ..).symm.trans_le (t.D_mono (f.counit x) y)

lemma push_proj (x : X) (y : Y) :
    f.push (x ⊓ f.pull y) = f.push x ⊓ y := by
  refine t.eq_of_le (le_inf (f.push_mono inf_le_left) (f.adj.mpr inf_le_right)) ?_
  have h := f.push_le x (x ⊓ f.pull y)
  rw [s.D_meet, ← f.rank, t.gap (f.push_mono inf_le_left), t.meet] at h
  exact (sub_le_sub_iff_left _).mp h

lemma pull_proj (x : X) (y : Y) :
    f.pull (f.push x ⊔ y) = x ⊔ f.pull y := by
  refine Eq.symm (s.eq_of_gap (sup_le (f.adj.mp le_sup_left)
    (f.pull_mono le_sup_right)) le_sup_right ?_)
  rw [sup_comm, sup_comm x, s.D_join]
  exact (f.pull_le (y ⊔ f.push x) y).trans_eq ((t.D_join ..).trans (f.rank ..))

end RankAdjunction

/-- Sweep all the way across an interval, modulo its lower endpoint. -/
structure RankAdjunction.Reaches (f : RankAdjunction s s) (p i : X) : Prop where
  low : f.push p ≤ p
  sweeps : p ⊔ f.push i = i

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma le (h : f.Reaches p i) : p ≤ i := le_sup_left.trans_eq h.sweeps

lemma high (h : f.Reaches p i) : f.push i ≤ i := le_sup_right.trans_eq h.sweeps

lemma no_kernel (h : f.Reaches p i) : i ⊓ f.pull p = p := by
  have hp : p ≤ i ⊓ f.pull p := le_inf h.le (f.adj.mp h.low)
  have r := (s.D_join (f.push i) p).trans (f.rank i p)
  rw [h.sweeps, s.gap h.le, s.meet] at r
  exact (s.eq_of_le hp (sub_right_inj.mp r).ge).symm

lemma gap (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i) :
    s.D (p ⊔ f.push x) p = s.D x p := by
  have hx' : x ⊓ f.pull p = p :=
    ((inf_le_inf hxi le_rfl).trans_eq h.no_kernel).antisymm (le_inf hx (f.adj.mp h.low))
  rw [s.D_join, f.rank, s.meet, hx', s.gap hx]

variable [IsOrderedAddMonoid H]

lemma recover (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) : p ⊔ f.push x = x :=
  s.eq_of_gap (sup_le hx hs) le_sup_left (h.gap hx hxi).ge

lemma strip (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i)
    (hs : f.push x ≤ x) {y : X} (hyi : y ≤ i)
    (hy : f.push y ≤ x) : y ≤ x := by
  have h1 : x ≤ i ⊓ f.pull x := le_inf hxi (f.adj.mp hs)
  refine (le_inf hyi (f.adj.mp hy)).trans_eq (Eq.symm (s.eq_of_gap h1 hx ?_))
  rw [← h.gap (hx.trans h1) inf_le_left]
  exact s.D_mono (sup_le hx (f.adj.mpr inf_le_right)) p

end RankAdjunction.Reaches

/-- Stable image hypotheses. `j` is the kernel and `i` the image, stable
after squaring; all relative to interval `[p,b]`. -/
structure RankAdjunction.Fitting (f : RankAdjunction s s) (p b i j : X) : Prop where
  le : p ≤ b
  low : f.push p ≤ p
  high : f.push b ≤ b
  image_eq : p ⊔ f.push b = i
  kernel_eq : b ⊓ f.pull p = j
  square : p ⊔ f.push (f.push b) = i

namespace RankAdjunction.Fitting

variable {p b i j x : X} {f : RankAdjunction s s}

lemma reach (h : f.Fitting p b i j) : f.Reaches p i := by
  refine ⟨h.low, ?_⟩
  calc
    _ = p ⊔ f.push (p ⊔ f.push b) := by rw [h.image_eq]
    _ = i := by rw [f.push_sup, ← sup_assoc, sup_eq_left.mpr h.low, h.square]

lemma kills (h : f.Fitting p b i j) : f.push j ≤ p :=
  f.adj.mpr (h.kernel_eq ▸ inf_le_right)

lemma i_le (h : f.Fitting p b i j) : i ≤ b := h.image_eq ▸ sup_le h.le h.high

lemma inf (h : f.Fitting p b i j) : i ⊓ j = p := by
  rw [← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr h.i_le]
  exact h.reach.no_kernel

variable [IsOrderedAddMonoid H]

lemma active (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    p ⊔ f.push x = x ⊓ i := by
  refine le_antisymm (le_inf (sup_le hp hs) ?_) ?_
  · exact (sup_le_sup le_rfl (f.push_mono hb)).trans_eq h.image_eq
  · calc
      _ = p ⊔ f.push (x ⊓ i) :=
        (h.reach.recover (le_inf hp h.reach.le) inf_le_right
          (le_inf ((f.push_mono inf_le_left).trans hs)
            ((f.push_mono inf_le_right).trans h.reach.high))).symm
      _ ≤ _ := sup_le_sup le_rfl (f.push_mono inf_le_left)

/-- Fitting splitting of every stable subobject. -/
lemma axes_of_self (h : f.Fitting p b i j) (hp : p ≤ x) (hb : x ≤ b) (hs : f.push x ≤ x) :
    Axes p x (x ⊓ i) (x ⊓ j) := by
  have hd : (x ⊓ i) ⊓ (x ⊓ j) = p := by
    rw [← inf_assoc, inf_eq_left.mpr inf_le_left, inf_assoc, h.inf, inf_eq_right.mpr hp]
  refine ⟨hd,s.eq_of_le (sup_le inf_le_left inf_le_left) ?_⟩
  have hr : s.D (x ⊓ i) p = s.D x j := by
    rw [← h.active hp hb hs, s.D_join, f.rank, s.meet, s.meet,
      ← h.kernel_eq, ← inf_assoc, inf_eq_left.mpr hb]
  have hr' : s.D (x ⊓ i) (x ⊓ j) = s.D x j := by
    rw [← hr, s.meet, hd, s.gap (le_inf hp h.reach.le)]
  rw [s.join, s.meet] at hr'
  exact (sub_left_inj.mp hr').ge

lemma axes (h : f.Fitting p b i j) : Axes p b i j := by
  have hj : j ≤ b := h.kernel_eq ▸ inf_le_left
  simpa only [inf_eq_right.mpr h.i_le, inf_eq_right.mpr hj] using
    h.axes_of_self h.le le_rfl h.high

end RankAdjunction.Fitting

namespace RankAdjunction.Reaches

variable {p i x : X} {f : RankAdjunction s s}

lemma one (hle : p ≤ i) : (RankAdjunction.one s).Reaches p i :=
  ⟨le_rfl,sup_eq_right.mpr hle⟩

lemma of_comp_right (g : RankAdjunction s s)
    (hr : (f.comp g).Reaches p i)
    (h₀ : f.push p ≤ p) (h₁ : f.push i ≤ i) (h₂ : g.push i ≤ i) :
    f.Reaches p i :=
  ⟨h₀,(sup_le hr.le h₁).antisymm
    (hr.sweeps.ge.trans (sup_le_sup le_rfl (f.push_mono h₂)))⟩

/-- The actual push, even before re-adjoining the lower endpoint,
preserves the gap in this situation. -/
lemma gap_push [IsOrderedAddMonoid H] (h : f.Reaches p i) (hx : p ≤ x) (hxi : x ≤ i) :
    s.D (f.push x) (f.push p) = s.D x p := by
  refine (f.push_le ..).antisymm ?_
  rw [← h.gap hx hxi, s.D_join]
  exact s.D_anti h.low _

end RankAdjunction.Reaches

variable [IsOrderedAddMonoid H]

namespace RankAdjunction

/-- Exact gap after pull implies a push recovery formula. -/
lemma regrow (f : RankAdjunction s t) {p x : Y} (hle : p ≤ x)
    (h : s.D (f.pull x) (f.pull p) = t.D x p) :
    p ⊔ f.push (f.pull x) = x := by
  refine t.eq_of_gap (sup_le hle (f.counit _)) le_sup_left ?_
  rw [t.D_join, f.rank, h]

variable {X' : Type*} [Lattice X'] {s' : Score X' H}

/-- Transfer push equality through a commuting square when the
source pull preserves a gap. -/
lemma base_change
    (f : RankAdjunction s t) (f' : RankAdjunction s' u)
    (q : RankAdjunction s' s) (r : RankAdjunction u t)
    (hs : f.comp q = r.comp f') {p x : X} {b : Y}
    (hpx : p ≤ x) (hfb : f.push p = b)
    (hr : s'.D (q.pull x) (q.pull p) = s.D x p) :
    r.pull b ⊔ f'.push (q.pull x) = r.pull (f.push x) := by
  subst b
  symm
  conv => lhs; rw [← q.regrow hpx hr]
  rw [f.push_sup, ← comp_push, hs, comp_push, sup_comm, r.pull_proj, sup_comm]

end RankAdjunction

/-! ## Resolution: internal gap preservation from endpoint preservation -/

namespace Score

/-- Preservation from endpoints to inner subintervals in a length-
nonexpansive map. -/
lemma interior (g : X → Y) (hg : Monotone g) (hne : ∀ x y, t.D (g x) (g y) ≤ s.D x y)
    {b p : X} (hend : t.D (g b) (g p) = s.D b p)
    {i j : X} (hp : p ≤ j) (hle : j ≤ i) (hb : i ≤ b) :
    t.D (g i) (g j) = s.D i j := by
  have mono {x y : X} (h : x ≤ y) :
      s.length x - t.length (g x) ≤ s.length y - t.length (g y) := by
    have := hne y x
    rw [t.gap (hg h), s.gap h] at this
    rw [sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le] at this ⊢
    rwa [add_comm _ (t.length (g y))]
  have conv' {x y : X} (h : x ≤ y) :
      t.D (g y) (g x) = s.D y x ↔ s.length y - t.length (g y) = s.length x - t.length (g x) := by
    rw [t.gap (hg h), s.gap h, eq_comm, sub_eq_sub_iff_add_eq_add,
      sub_eq_sub_iff_add_eq_add, add_comm (s.length x)]
  exact (conv' hle).mpr (le_antisymm
    ((mono hb).trans (((conv' (hp.trans (hle.trans hb))).mp hend).le.trans (mono hp)))
    (mono hle))

end Score

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
