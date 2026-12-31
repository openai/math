module

public import OAI.NumberTheory.Langlands.Search.Tile.Board

/-!
# Gaussian law on a query board

Given joint Gaussian variables realizing the available queries on a leaf,
the cell differences are white noise. Winning test readings use exactly
the corresponding target pixels. Losing readings use disjoint other noise.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile.Kits
open _root_.MeasureTheory Wald GSpace.Var

variable {g n k : ℕ} {r : Run g n k} {L : Type} [CompleteLattice L]
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
variable (K : Kits g n k) (w : World g n L) (B : Book r) (l : r.Leaf)
variable (x : Query g n L → G.Var)

/-- Target pixel variable. -/
def pixel (e) := K.diff w B l x (B.targetCell l e)

/-- Test reading variable. -/
def note (j) :=
  varPlay (fun e => K.diff w B l x (B.probeCell l j e)) (K.marker l.bin j)

def listen (ω : Ω) :=
  K.readings w B l (fun q => x q ω)

variable [Ranked L]

def gain (K : Kits g n k) (L : Type) [CompleteLattice L] [Ranked L] :=
  sand g n / (den L * K.unit)

def kernel (q q' : Query g n L) : ℝ :=
  if q.1 = q'.1 then rk (q.2 ⊓ q'.2) * K.gain L else 0

structure Hears : Prop extends K.OK w where
  cov {q q'} : q ∈ K.board w B l → q' ∈ K.board w B l →
    (x q).cov (x q') = K.kernel q q'

variable [CutOK L] {K w B l x}

namespace Hears
variable (h : K.Hears w B l x)
include h

variable {u v : Sample g n}

lemma diff_self (hu : K.On B l u) :
    (K.diff w B l x u).cov (K.diff w B l x u) = sand g n := by
  rw [diff, cov_sub_left, cov_sub_right, cov_sub_right,
    h.cov (hu.head w) (hu.head w), h.cov (hu.head w) (hu.foot w),
    h.cov (hu.foot w) (hu.head w), h.cov (hu.foot w) (hu.foot w)]
  simp only [kernel, head, foot, ↓reduceIte, inf_idem,
    inf_eq_right.mpr (K.tube w B l u).le,
    inf_eq_left.mpr (K.tube w B l u).le, sub_self, sub_zero]
  rw [← sub_mul, ← Tube.width, h.toOK.tube_width hu, gain, mul_div_cancel₀]
  exact (mul_pos h.world.den_pos h.toOK.unit_pos).ne'

omit [CutOK L] in
private lemma diff_before (hu : K.On B l u) (hv : K.On B l v) (hb :
    u.1.1 = v.1.1 → (K.tube w B l u).top ≤ (K.tube w B l v).bot) :
    (K.diff w B l x u).cov (K.diff w B l x v) = 0 := by
  rw [diff, diff, cov_sub_left, cov_sub_right, cov_sub_right,
    h.cov (hu.head w) (hv.head w), h.cov (hu.head w) (hv.foot w),
    h.cov (hu.foot w) (hv.head w), h.cov (hu.foot w) (hv.foot w)]
  dsimp only [kernel, head, foot]
  split
  next e =>
    have et := hb e
    have eb := (K.tube w B l u).le.trans et

    rw [inf_eq_left.mpr (et.trans (K.tube w B l v).le),
      inf_eq_left.mpr et,
      inf_eq_left.mpr (eb.trans (K.tube w B l v).le),
      inf_eq_left.mpr eb, sub_self, sub_self, sub_self]
  next => simp

lemma diff_zero (hu : K.On B l u) (hv : K.On B l v) (hne : u ≠ v) :
    (K.diff w B l x u).cov (K.diff w B l x v) = 0 := by
  by_cases he : u.1.1 = v.1.1
  · rcases h.toOK.tube_apart hu hv he hne with hb|hb
    · exact h.diff_before hu hv (fun _ => hb)
    rw [cov_comm]
    exact h.diff_before hv hu (fun _ => hb)
  exact h.diff_before hu hv (fun e => (he e).elim)

lemma diag : GSpace.Diagonal (K.pixel w B l x) (fun _ => sand g n) where
  self e := h.diff_self (K.on_target B l e)
  off {e e'} hne := h.diff_zero (K.on_target B l e) (K.on_target B l e')
    (fun he => hne (congrArg Prod.fst he))

end Hears

variable {j j' : Test g n k} {e : Pixel g n}

private lemma eq_target (B : Book r) (he : K.Active l.bin j e) :
    B.probeCell l j e = B.targetCell l e ↔ Hit l j := by
  rcases j with ⟨⟨a,i⟩,t⟩
  have ht : e.1.1 = t := he.1
  subst t
  rw [Hit, ← B.probe_win]
  dsimp only [Book.probeCell, Book.targetCell]
  constructor
  · intro h
    have h' := congrFun (Prod.mk.inj h).2 a
    rw [Rigs.test_self] at h'
    exact h'
  · intro h
    refine Prod.ext rfl (funext fun b => ?_)
    dsimp only
    by_cases hb : b = a
    · subst b
      rw [Rigs.test_self]
      exact h
    · exact Rigs.test_ne _ hb _ _

private lemma probe_ne {c} (h : K.Ready c) (B : Book r)
    (he : K.Active l.bin j e) (he' : K.Active l.bin j' e) (hne : j ≠ j') :
    B.probeCell l j e ≠ B.probeCell l j' e := by
  rcases j with ⟨⟨a,i⟩,t⟩
  rcases j' with ⟨⟨a',i'⟩,t'⟩
  obtain ⟨rfl : a = a', rfl : t = t'⟩ := h.agree he he'
  intro heq
  dsimp only [Book.probeCell] at heq
  have h' := congrFun (Prod.mk.inj heq).2 a
  rw [Rigs.test_self, Rigs.test_self] at h'
  have hei : i = i' := B.probe_injective l e.1 a h'
  exact hne (by rw [hei])

namespace Hears
variable (h : K.Hears w B l x)
include h

private lemma cov_note_probe (j) (he : K.Active l.bin j e) :
    (K.note w B l x j).cov (K.diff w B l x (B.probeCell l j e)) =
      K.marker l.bin j e * sand g n := by
  rw [note, varPlay, cov_sum_left, Finset.sum_eq_single_of_mem e (Finset.mem_univ _)]
  · rw [cov_smul_left, h.diff_self (K.on_probe B l he)]
  intro a _ hne
  rw [cov_smul_left]
  by_cases ha : K.Active l.bin j a
  · rw [h.diff_zero (K.on_probe B l ha) (K.on_probe B l he), mul_zero]
    exact fun eq => hne (congrArg Prod.fst eq)
  · rw [marker_zero _ _ ha, zero_mul]

lemma cov_note_self (j) :
    (K.note w B l x j).cov (K.note w B l x j) = K.var l.bin j.1.1 j.1.2 := by
  suffices _ = dot (K.marker l.bin j) (K.marker l.bin j) from
    this.trans (K.marker_self ..)
  conv_lhs => rhs; rw [note, varPlay]
  rw [cov_sum_right, dot, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [cov_smul_right]
  by_cases he : K.Active l.bin j e
  · rw [h.cov_note_probe j he]
    ring
  · rw [marker_zero _ _ he]
    ring

private lemma cov_note_diff (j) (u : Sample g n) (hu : K.On B l u)
    (hne : K.Active l.bin j u.1 → B.probeCell l j u.1 ≠ u) :
    (K.note w B l x j).cov (K.diff w B l x u) = 0 := by
  rw [note, varPlay, cov_sum_left]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [cov_smul_left]
  by_cases he : K.Active l.bin j e
  · rw [h.diff_zero (K.on_probe B l he) hu, mul_zero]
    intro eq
    have ee : e = u.1 := congrArg Prod.fst eq
    subst e
    exact hne he eq
  · rw [marker_zero _ _ he, zero_mul]

lemma note_off (hne : j ≠ j') :
    (K.note w B l x j).cov (K.note w B l x j') = 0 := by
  conv_lhs => rhs; rw [note, varPlay]
  rw [cov_sum_right]
  refine Finset.sum_eq_zero fun e _ => ?_
  rw [cov_smul_right]
  by_cases he : K.Active l.bin j' e
  · rw [h.cov_note_diff j _ (K.on_probe B l he), mul_zero]
    exact fun he' => probe_ne (c := w.c) h.kit B he' he hne
  · rw [marker_zero _ _ he, zero_mul]

lemma pixel_note (hn : ¬ Hit l j) (e) :
    (K.pixel w B l x e).cov (K.note w B l x j) = 0 := by
  rw [cov_comm]
  exact h.cov_note_diff _ _ (K.on_target B l e) (fun he eq => hn ((eq_target B he).mp eq))

end Hears

omit [Ranked L] [CutOK L] in
lemma listen_scan (ω) (s) :
    K.listen w B l x ω (.scan s) = varPlay (K.pixel w B l x) (spike s) ω := by
  rw [varPlay_eq]; rfl

/-- Actual law has exactly the required variable pattern. -/
def Hears.voice (h : K.Hears w B l x) :
    K.Voice l G (K.listen w B l x) where
  y := K.pixel w B l x
  z j := K.note w B l x j.val
  diag := h.diag
  other := ⟨fun _ => h.cov_note_self _, fun hne => h.note_off (fun e => hne (Subtype.ext e))⟩
  zero e j := h.pixel_note j.property e
  scan _ _ := rfl
  pilot _ _ := rfl
  miss ω a i t _ := by dsimp only; rw [note, varPlay_eq]; rfl
  hit ω a i t ht := by
    dsimp only [listen, readings, Book.sample, coeff, play]
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases he : K.Active l.bin ((a,i),t) e
    · rw [(eq_target B he).mpr ht]; rfl
    · rw [marker_zero _ _ he, zero_mul, zero_mul]

end OAI.NumberTheory.Langlands.Search.Tile.Kits
