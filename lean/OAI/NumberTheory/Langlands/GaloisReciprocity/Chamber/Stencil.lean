module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Gliss
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Choir.Aria
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Changing palettes

Double recording slots for an n-swatch palette. Change between
two related palettes through a halfway state, using a shear-comparison
for each pivot whose slot we're changing. Always have reserve
slots holding a complete copy.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

structure Stencil (ι : Type) (n : ℕ) where
  slot : ι → Fin n
  red : Fin n → ι
  blue : Fin n → ι
  src (l) : slot (red l) = l
  dst (l) : slot (blue l) = l
  apart : Disjoint (Set.range red) (Set.range blue)

namespace Stencil

variable {ι α : Type} {n : ℕ}

lemma available [Fintype ι] (hn : 0 < n) (hk : 2*n ≤ Fintype.card ι) :
    Nonempty (Stencil ι n) := by
  obtain ⟨f⟩ := (Function.Embedding.nonempty_of_card_le
    (α := Fin 2 × Fin n) (β := ι) (by simpa using hk))
  have : Nonempty (Fin 2 × Fin n) := ⟨⟨0,0,hn⟩⟩
  refine ⟨⟨fun k => (Function.invFun f k).2, fun l => f (0,l), fun l => f (1,l),
    ?_,?_,Set.disjoint_left.mpr ?_⟩⟩
  · simp [Function.leftInverse_invFun f.injective _]
  · simp [Function.leftInverse_invFun f.injective _]
  · rintro _ ⟨l,rfl⟩ ⟨k,e⟩
    simpa using f.injective e


variable (s : Stencil ι n) {a b : Fin n → α}

abbrev play (a : Fin n → α) : ι → α := fun k => a (s.slot k)

end Stencil

/-- Single-slot change with a full guard set of source colors. -/
structure Switch {ι α : Type} {n : ℕ} (a b : Fin n → α) (u w : ι → α) (j : ι) : Prop where
  off (k) : k ≠ j → w k = u k
  pivot : ∃ l, u j = a l ∧ w j = b l
  cover (l) : ∃ k, k ≠ j ∧ u k = a l

namespace Stencil
variable {ι α : Type} {n : ℕ}
variable (s : Stencil ι n) {a b : Fin n → α}

lemma switch [DecidableEq ι] (j : ι) :
    Switch a b (s.play a) (Function.update (s.play a) j (s.play b j)) j where
  off _ h := Function.update_of_ne h ..
  pivot := ⟨_,rfl, Function.update_self ..⟩
  cover l := by
    by_cases h : s.red l = j
    · exact ⟨_,fun e => Set.disjoint_left.mp s.apart ⟨_,h⟩ ⟨l,e⟩,congrArg a (s.dst l)⟩
    · exact ⟨_,h,congrArg a (s.src l)⟩

variable [Finite ι] {β : Type} (g : (ι → α) → β)

open scoped Classical in
private lemma pass (h : ∀ u w j, Switch a b u w j → g u = g w)
    (r : Fin n → ι) (hr : ∀ l, s.slot (r l) = l)

    (t : Set ι) (ht : Disjoint (Set.range r) t) :
    g (s.play a) = g (fun k => if k ∈ t then s.play b k else s.play a k) := by
  induction t, t.toFinite using Set.Finite.induction_on with
  | empty => simp
  | @insert j t hj _ ih =>
    refine (ih (ht.mono_right (Set.subset_insert ..))).trans (h _ _ j ?_)
    refine ⟨?_,⟨s.slot j, ite_eq_right hj, ite_eq_left (Set.mem_insert ..)⟩,?_⟩
    · intro k e
      simp [e]
    · intro l
      have d := Set.disjoint_left.mp ht (Set.mem_range_self l)
      simp at d
      exact ⟨_, d.1, by simp [d.2,play,hr]⟩

lemma invariant (h : ∀ u w j, Switch a b u w j → g u = g w)
    (k : ∀ u w j, Switch b a u w j → g u = g w) :
    g (s.play a) = g (s.play b) := by
  classical
  refine (s.pass g h s.red s.src _ disjoint_compl_right).trans
    (Eq.trans ?_ (s.pass g k s.blue s.dst _ s.apart.symm).symm)
  simp only [Set.mem_compl_iff, ite_not]
  congr!

end Stencil


variable {ι : Type} [Fintype ι] [DecidableEq ι]

namespace Bank

variable {R : Type} [CommRing R] {n : ℕ} (b : Bank R ι)

lemma octave (j : ι) (A : Fin n → b.Sensor) (u : ι → b.Sensor) (l : Fin n)
    (eq : u j = A l) (src : ∀ h, ∃ k, k ≠ j ∧ u k = A h)
    (v : Fin n → b.g.S) (red : ∀ h, b.g.red (v h) = if l=h then 1 else 0) :
    ∃ c : b.Slide j, ∀ a y,
      c.v ⬝ᵥ (fun k => u k a y) = ∑ h, v h * A h a y := by
  choose k ne ok using src
  let w (h) := v h - if l=h then 1 else 0
  refine ⟨⟨Pi.single j 1 + ∑ h, Pi.single (k h) (w h),?_,?_⟩,?_⟩
  · simp [Ne.symm (ne _)]
  · intro x
    simp [Pi.single_apply,w,red,apply_ite b.g.red]
  · intro a y
    simp [add_dotProduct,sum_dotProduct,single_dotProduct,w,ok,eq,
      sub_mul,Finset.sum_sub_distrib]

end Bank


variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}

def Repeat (s : Frame U) (N : ℤ) (d e : I → ℤ) : Prop :=
  ∀ᶠ i in U.f, |(d i : ℝ)| ≤ (s i).M^72 ∧ |(e i : ℝ)| ≤ (s i).M^72 ∧ N ∣ d i - e i

lemma Repeat.symm {N d e} (h : Repeat s N d e) : Repeat s N e d :=
  h.mono fun _ ⟨a,b,c⟩ => ⟨b,a,(dvd_sub_comm ..).mp c⟩

lemma repeat_const (s : Frame U) (N d : ℤ) :
    Repeat s N (fun _ => d) (fun _ => d + N) := by
  have bound (k : ℤ) : ∀ᶠ i in U.f, |(k:ℝ)| ≤ (s i).M^72 := by growth [s.huge]
  filter_upwards [bound d,bound (d+N)] with i a b
  exact ⟨a,b,by simp⟩

namespace Choir

variable (z : Choir m s ι) (j : I → ℕ) (X : Crumb) (W : Window)

def palette (d : I → ℤ) (l : Fin z.n) :=
  z.wRow j X W (fun i => d i - l.val)

variable {j X W}

lemma gliss (hc : s.Center j) (hw : W.p ∈ z.S) {d e} (h : Repeat s (m.period z.n) d e)
    {u w k} (g : Switch (z.palette j X W d) (z.palette j X W e) u w k) :
    (z.wet j X W).b.Gliss u w k := by
  refine Rig.gliss _ k u w (fun i => Channel.broad.cost (s i)) z.error
    (z.valid.mono fun _ v => v.bound) (z.mark_mass _) g.off ?_
  obtain ⟨l,ul,wl⟩ := g.pivot

  have p : ∀ᶠ i in U.f, logPrime W.p ≤ (s i).M := by growth [s.huge]
  filter_upwards [z.valid,h,z.page_mid hc X,p] with i good hi mid pi
  obtain ⟨v,red,few⟩ := good.play.bridge W.p hw pi mid _ _ hi.2.1 hi.1 hi.2.2
  let b := (z.wet j X W).b i
  let A (t) := z.palette j X W d t i
  have cover (t) : ∃ j, j ≠ k ∧ u j i = A t := by
    obtain ⟨j,n,e⟩ := g.cover t
    exact ⟨j,n,congrFun e i⟩
  have idle (t) : b.g.red (v.val l t) = if l=t then 1 else 0 := by
    have q := congrFun (congrFun red l) t
    rw [Matrix.one_apply] at q
    exact q
  obtain ⟨c,eq⟩ := b.octave k A (fun j => u j i) l (congrFun ul i) cover _ idle
  refine ⟨c,fun a => ?_⟩
  simp_rw [wl,eq]
  exact few _ ((z.ap_sound j hw X i).attested a) l

end Choir


namespace Gala

variable [Gr.VelocityKit] {z : Choir m s ι} {j : I → ℕ} {b : I → Bins} (a : Gala z j b)
  (r : Stencil ι z.n) {X : Crumb} {w} (fit : X.mass < w)
  {W : Window} (hw : W.p ∈ z.S)

def gap (d : I → ℤ) :=
  (a.wet hw fit).voice.gap Set.univ (r.play (z.palette j X W d))

variable (tune : (a.wet hw fit).voice.Tuned m.d)
include tune

lemma gap_repeat {d e} (h : Repeat s (m.period z.n) d e) (t : Set ι) :
    a.gap r fit hw d t = a.gap r fit hw e t := by
  have := m.digit
  apply r.invariant (fun u => (a.wet hw fit).voice.gap Set.univ u t)
  · exact fun _ _ _ g => tune.gap_gliss (a.wet_ok hw fit _) (a.wet_ok hw fit _)
      (z.gliss a.center hw h g) t
  · exact fun _ _ _ g => tune.gap_gliss (a.wet_ok hw fit _) (a.wet_ok hw fit _)
      (z.gliss a.center hw h.symm g) t


include r in
lemma cycle_of_row
    (row : ∀ k (l : ℤ), (a.wet hw fit).voice.Row k (z.wRow j X W (fun _ => l)))
    (k : ι) (l : ℤ) :
    (a.wet hw fit).voice.out
      ((z.wet j X W).b.row k (z.wRow j X W (fun _ => l + m.period z.n))) =
    (a.wet hw fit).voice.out
      ((z.wet j X W).b.row k (z.wRow j X W (fun _ => l))) := by
  have := m.digit
  let v := (a.wet hw fit).voice
  let A (d : ℤ) := r.play (z.palette j X W (fun _ => d))
  let d := l + (r.slot k).val
  let e := d + m.period z.n
  let u := Function.update (A d) k (A e k)
  have sw : (z.wet j X W).b.Gliss (A d) u k :=
    z.gliss a.center hw (repeat_const s _ d) (r.switch k)
  have o (i) : v.Row i (u i) := by
    unfold u
    by_cases h : i=k
    · subst i
      rw [Function.update_self]
      exact row _ _
    · rw [Function.update_of_ne h]
      exact row _ _
  have h := tune.return_gliss (fun _ => row _ _) o sw k
  simp only [u,Function.update_self,A, Choir.palette,
    show e - (r.slot k).val = l + m.period z.n by unfold e d; abel,
    show d - (r.slot k).val = l by unfold d; abel] at h
  exact h.symm

end Gala
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
