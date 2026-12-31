module

public import OAI.NumberTheory.Langlands.AbelLength
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.Length.LengthBipro
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-!
# Transverse extension by positive probes

Abstract descent argument. Comparing two probes, we will have a
natural mono on *some* of the positive corners, namely "pure" ones,
and its colength tends to zero pointwise there. We want such a map on
arbitrary sufficiently positive corners, even when the mono construction
isn't known to apply directly on them.

Here the positive corners are an abstract vertex set. We have pairs
of diagrams on these vertices, indexed by our asymptotic filter.
We keep track of available **paired arrows**, closed under composition.
The hypothesis includes naturality for *all* of these pairs between
pure vertices (including composites through impure vertices).

Two propagations, in opposite directions:

1. Propagate joint detection by outgoing arrows into pure vertices.
2. Propagate existence of a map compatible with the maps at pure
   vertices along all such outgoing arrows. Passthrough requires
   jointly epic families at each step; descent and naturality are
   enabled by detection.

The steps we actually use will be first/last arrows of Koszul complexes.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

set_option autoImplicit false

open Filter Topology
open scoped Ac

variable {V T : Type}

structure Scores (C : Ac.{0}) (T V : Type) where
  X : T → V → C
  Y : T → V → C
  l : Filter T
  pure : V → Prop
  plays (t : T) {a b : V} :
    Mor (X t a) (X t b) → Mor (Y t a) (Y t b) → Prop
  start (t : T) (a : V) (_ : pure a) : Mor (X t a) (Y t a)

namespace Scores

variable {C : Ac.{0}} [Abel C] [Measured C]
variable (s : Scores C T V)

def gap (a : V) (t : T) := len C (s.Y t a) - len C (s.X t a)

structure Good : Prop where
  ident (t a) : s.plays t (aid (s.X t a)) (aid (s.Y t a))
  seq {t} {a b c : V} {f : Mor (s.X t a) (s.X t b)} {g f' g'} :
    s.plays t f g → s.plays t (b := c) f' g' → s.plays t (f ≫ₐ f') (g ≫ₐ g')
  monic (t a h) : (s.start t a h).Monic
  consistent {t a b} (ha hb) {f g} :
    s.plays t f g → s.start t a ha ≫ₐ g = f ≫ₐ s.start t b hb
  limit (a) : s.pure a → Tendsto (s.gap a) s.l (𝓝 0)

structure Seen (a : V) : Prop where
  left {t} (x y : El (s.X t a)) :
    (∀ b, s.pure b → ∀ f g, s.plays t (b := b) f g → f x = f y) → x = y
  right {t} (x y : El (s.Y t a)) :
    (∀ b, s.pure b → ∀ f g, s.plays t (b := b) f g → g x = g y) → x = y

def Note {a t} (u : Mor (s.X t a) (s.Y t a)) : Prop :=
  ∀ (b : V) (h : s.pure b), ∀ f g, s.plays t f g → u ≫ₐ g = f ≫ₐ s.start t b h

structure LowLoss (a : V) : Prop where
  seen : s.Seen a
  fill (t : T) : ∃ u : Mor (s.X t a) (s.Y t a), s.Note u
  limit : Tendsto (s.gap a) s.l (𝓝 0)

/-- A jointly monic step. -/
def Up (a b : V) :=
  ∃ (ι : Type) (_ : Finite ι),
    ∀ t, ∃ (f : ι → Mor (s.X t a) (s.X t b)) (g : ι → Mor (s.Y t a) (s.Y t b)),
      (∀ i, s.plays t (f i) (g i)) ∧
      (bipro.lift f).Monic ∧ (bipro.lift g).Monic

/-- A jointly epic step, with fixed arity. -/
def Onto (a b : V) :=
  ∃ (ι : Type) (_ : Finite ι),
    ∀ t, ∃ (f : ι → Mor (s.X t a) (s.X t b)) (g : ι → Mor (s.Y t a) (s.Y t b)),
      (∀ i, s.plays t (f i) (g i)) ∧
      (bipro.desc f).Epic ∧ (bipro.desc g).Epic

variable {s} {a b : V}

def LowLoss.perform (p : s.LowLoss a) (t) := (p.fill t).choose

namespace Good

variable (h : s.Good)
include h

theorem open_at (p : s.pure a) : s.LowLoss a where
  seen := by
    constructor <;> intro t x y e <;>
      simpa using e a p _ _ (h.ident t a)
  fill t := ⟨s.start t a p, fun _ q _ _ j => h.consistent p q j⟩
  limit := h.limit _ p

theorem echoes (i : s.Up a b) (d : s.Seen b) : s.Seen a := by
  obtain ⟨_,_,k⟩ := i
  constructor
  · intro t x y e
    obtain ⟨f,g,p,hf,_⟩ := k t
    refine hf (bipro.el_ext fun j => ?_)
    rw [← Mor.seq_apply,← Mor.seq_apply,bipro.lift_proj]
    apply d.left
    intro c r f' g' p'
    simpa using e c r _ _ (h.seq (p j) p')
  · intro t x y e
    obtain ⟨f,g,p,_,hg⟩ := k t
    refine hg (bipro.el_ext fun j => ?_)
    rw [← Mor.seq_apply,← Mor.seq_apply,bipro.lift_proj]
    apply d.right
    intro c r f' g' p'
    simpa using e c r _ _ (h.seq (p j) p')

theorem injects (d : s.Seen a) {t} {u : Mor (s.X t a) (s.Y t a)}
    (n : s.Note u) : u.Monic := by
  intro x y e
  apply d.left
  intro c r f g p
  apply h.monic t c r
  rw [← Mor.seq_apply,← Mor.seq_apply, ← n c r f g p]
  simp [e]

theorem weak_loss (d : s.Seen a) {t} {u : Mor (s.X t a) (s.Y t a)}
    (n : s.Note u) : 0 ≤ s.gap a t :=
  sub_nonneg.mpr ((len C).monic_le (h.injects d n))

theorem sings (p : s.LowLoss a) (t) : (p.perform t).Monic :=
  h.injects p.seen (p.fill t).choose_spec

theorem follows (p : s.LowLoss a) (q : s.LowLoss b)
    {t} {f : Mor (s.X t a) (s.X t b)} {g}
    (w : s.plays t f g) :
    p.perform t ≫ₐ g = f ≫ₐ q.perform t := by
  refine Mor.ext fun z => q.seen.right _ _ ?_
  intro c r f' g' w'
  have u : s.Note (p.perform t) := (p.fill t).choose_spec
  have v : s.Note (q.perform t) := (q.fill t).choose_spec
  rw [← Mor.seq_apply, ← Mor.seq_apply, Mor.seq_assoc, Mor.seq_assoc _ (q.perform t),
    v _ r _ _ w', u _ r _ _ (h.seq w w'), Mor.seq_assoc]

/-- Descend along an epic family. The joint kernel of outgoing
arrows on the right detects that the putative numerator of the
map kills the kernel of the family on the left. -/
private theorem descend {t : T} (p : s.LowLoss a) (d : s.Seen b)
    {ι : Type} [Fintype ι]
    {f : ι → Mor (s.X t a) (s.X t b)} {g : ι → Mor (s.Y t a) (s.Y t b)}
    (w : ∀ i, s.plays t (f i) (g i))
    (left : (bipro.desc f).Epic) (right : (bipro.desc g).Epic) :
    (∃ u : Mor (s.X t b) (s.Y t b), s.Note u) ∧
    s.gap b t ≤ Fintype.card ι * s.gap a t := by
  have n : s.Note (p.perform t) := (p.fill t).choose_spec
  let map := bipro.map fun _ : ι => p.perform t
  let y := map ≫ₐ bipro.desc g
  have sq (c) (r : s.pure c) (f' : Mor (s.X t b) (s.X t c))
      (g') (w' : s.plays t f' g') :
      y ≫ₐ g' = bipro.desc f ≫ₐ f' ≫ₐ s.start t c r := by
    apply bipro.ext_out
    intro i
    simpa [y,map] using n c r _ _ (h.seq (w i) w')
  have ker : (bipro.desc f).ker ≤ y.ker := by
    intro z e
    rw [Mor.mem_ker] at e ⊢
    apply d.right
    intro c r f' g' w'
    rw [← Mor.seq_apply,sq c r f' g' w']
    simp [e]
  obtain ⟨u,eq⟩ := left.exists_desc _ ker
  constructor
  · refine ⟨u, fun c r f' g' w' => left.cancel.mp ?_⟩
    rw [← Mor.seq_assoc,eq,sq _ _ _ _ w']
  · have le := (len C).le_rk_seq_add map (bipro.desc g)
    have e : (len C).rk (map ≫ₐ bipro.desc g) ≤ len C (s.X t b) := by
      change (len C).rk y ≤ _
      rw [← eq, (len C).rk_epic_seq left]
      exact (len C).rk_le_src _
    rw [(len C).rk_epic right] at le
    have m := le.trans (add_le_add_left e _)
    simp only [map, Length.rk_bipro_map, (len C).rk_monic (h.sings p t),
      Length.apply_bipro, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at m
    rw [gap,gap,mul_sub]
    linarith only [m]

theorem enters (d : s.Seen b) (p : s.LowLoss a) (e : s.Onto a b) :
    s.LowLoss b := by
  obtain ⟨ι,_,e⟩ := e
  let := Fintype.ofFinite ι
  have r (t) :
      (∃ u : Mor (s.X t b) (s.Y t b), s.Note u) ∧
      s.gap b t ≤ Fintype.card ι * s.gap a t := by
    obtain ⟨_,_,w,l,r⟩ := e t
    exact h.descend p d w l r
  refine ⟨d,fun t => (r t).1,?_⟩
  have lim := p.limit.const_mul (Fintype.card ι : ℝ)
  rw [mul_zero] at lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim ?_ (fun t => (r t).2)
  intro t
  obtain ⟨_,n⟩ := (r t).1
  exact h.weak_loss d n

end Good
end Scores

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
