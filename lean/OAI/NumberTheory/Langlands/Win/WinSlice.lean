module

public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.WinBasic
public import OAI.NumberTheory.Langlands.Sq.SqLength
public import OAI.NumberTheory.Langlands.AFSq
import OAI.NumberTheory.Langlands.Win.WinStrict

/-!
# Window slices (subquotients)

A slice `s : Win.Slice X Y` exhibits each interval of Y as a subquotient of
the corresponding interval of X, compatibly with changes of interval.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac

variable {C : Ac} [Abel C]

/-- Presentation as a subquotient. -/
structure Slice (X Y : Win C) where
  seg (a b : ℝ) : Sq (X a b) (Y a b)
  square : ∀ {a b c d}, a ≤ c → b ≤ d →
    (seg a b).Square (seg c d) (X.ch a b c d) (Y.ch a b c d)

namespace Slice

variable {X Y Z X' Y' : Win C} (s : Slice X Y)

def lo (a b : ℝ) : Sb (X a b) := (s.seg a b).lo

def hi (a b : ℝ) : Sb (X a b) := (s.seg a b).hi

@[ext]
theorem ext {s t : Slice X Y} (h : ∀ a b, s.seg a b = t.seg a b) : s = t := by
  have : s.seg = t.seg := funext fun a => funext (h a)
  cases s; cases t; cases this; rfl

def refl (X : Win C) : Slice X X where
  seg _ _ := Sq.refl _
  square _ _ := Sq.square_refl _

def seq (t : Slice Y Z) : Slice X Z where
  seg a b := (s.seg a b).seq (t.seg a b)
  square h k := (s.square h k).horiz (t.square h k)

def shift (s' : ℝ) : Slice (Win.shift C s' X) (Win.shift C s' Y) where
  seg a b := s.seg (a+s') (b+s')
  square h k := s.square (by simpa) (by simpa)

def map {D : Ac} [Abel D] {F : AF C D} (hf : F.Exact) :
    Slice (Win.map F X) (Win.map F Y) where
  seg a b := hf.sq (s.seg a b)
  square h k := hf.square (s.square h k)

def prod (t : Slice X' Y') : Slice (bip X X') (bip Y Y') where
  seg a b := (s.seg a b).prod (t.seg a b)
  square {a b c d} h k x y he := by
    obtain ⟨h₁, h₂⟩ := ((s.seg a b).prod_has _).mp he
    simp only [Win.ch_bip, Sq.prod_has]
    exact ⟨by simpa using s.square h k h₁, by simpa using t.square h k h₂⟩

theorem natural (t : Slice X' Y') (f : Mor X X') (g : ∀ a b, Mor (Y a b) (Y' a b))
    (hg : ∀ a b, (s.seg a b).Square (t.seg a b) (f.seg a b) (g a b))
    {a b c d} (h : a ≤ c) (k : b ≤ d) :
    Y.ch a b c d ≫ₐ g c d = g a b ≫ₐ Y'.ch a b c d := by
  refine ((s.square h k).seq (hg _ _)).unique ?_
  rw [f.seg_nat h k]
  exact (hg _ _).seq (t.square h k)

def ofIso (e : IsoA X Y) : Slice X Y where
  seg a b := Sq.epi (e.hom.seg a b) (e.seg a b).hom_epic
  square h k x y he := by
    erw [Sq.epi_has] at he ⊢
    rw [← Mor.seq_apply, e.hom.seg_nat h k, Mor.seq_apply, he]

theorem exists_arrow (t : Slice X' Y') (f : Mor X X')
    (h : ∀ a b, (s.seg a b).Carries (t.seg a b) (f.seg a b)) :
    ∃ g : Mor Y Y', ∀ a b, (s.seg a b).Square (t.seg a b) (f.seg a b) (g.seg a b) :=
  ⟨mkMor (fun a b => (h a b).map) (s.natural t f _ fun a b => (h a b).square),
    fun a b => (h a b).square⟩

theorem exists_iso (t : Slice X' Y') (e : IsoA X X')
    (hl : ∀ a b, (e.hom.seg a b).push (s.seg a b).lo = (t.seg a b).lo)
    (hu : ∀ a b, (e.hom.seg a b).push (s.seg a b).hi = (t.seg a b).hi) :
    ∃ g : IsoA Y Y', ∀ a b,
      (s.seg a b).Square (t.seg a b) (e.hom.seg a b) (g.hom.seg a b) := by
  let g a b := (s.seg a b).iso (t.seg a b) (e.seg a b) (hl ..) (hu ..)
  have hg a b : (s.seg a b).Square (t.seg a b) (e.hom.seg a b) (g a b).hom :=
    (s.seg a b).square_iso _ (e.seg a b) _ _
  exact ⟨mkIso g (s.natural t e.hom _ hg), hg⟩

theorem exists_interval {L H : ∀ a b, Sb (X a b)}
    (hl : IsSub X L) (hu : IsSub X H) (he : ∀ a b, L a b ≤ H a b) :
    ∃ (Y : Win C) (s : Slice X Y), s.lo = L ∧ s.hi = H := by
  let B a b := Sq.piece (L a b) (H a b)
  let q a b := Sq.interval (L a b) (H a b)
  have qc {a b c d} (h : a ≤ c) (k : b ≤ d) :
      (q a b).Carries (q c d) (X.ch a b c d) := by
    constructor
    · simpa only [q, Sq.interval_lo (he a b), Sq.interval_lo (he c d)] using hl h k
    · simpa only [q, Sq.interval_hi] using hu h k
  let Y := mkLE B (fun h k => (qc h k).map)
    (fun a b => ((qc le_rfl le_rfl).square.unique (by rw [X.ch_self]; exact (q a b).square_aid)))
    (fun h k i j => ((qc h k).square.seq (qc i j).square).unique <| by
      rw [X.ch_trans h k i j]
      exact (qc (h.trans i) (k.trans j)).square)
  let s : Slice X Y := ⟨q, fun h k => by
    rw [mkLE_ch _ _ _ _ h k]
    exact (qc h k).square⟩
  exact ⟨Y, s, funext fun a => funext fun b => Sq.interval_lo (he a b),
    funext fun _ => funext fun _ => Sq.interval_hi ..⟩

variable [Measured C] {l h : ℝ}

theorem law (hx : Exact X) (hl : Strict X s.lo l) (hu : Strict X s.hi h) :
    Law Y (h - l) := by
  apply Law.of_monic_epic
  · intro a b
    rw [(s.seg a b).len_eq, Sb.rk_eq, Sb.rk_eq, mul_sub]
    exact congrArg₂ _ (hu.len_all hx a b) (hl.len_all hx a b)
  · intro a b c hab hbc
    exact (s.square le_rfl hbc).monic (hl.pull hab hbc)
  · intro a b c hab hbc
    exact (s.square hab le_rfl).epic (hu.push hab hbc)

theorem strict (hl : Strict X s.lo l) {U : ∀ a b, Sb (X a b)}
    {V : ∀ a b, Sb (Y a b)} (he : ∀ a b, (s.seg a b).pull (V a b) = U a b)
    (hu : Strict X U h) : Strict Y V (h - l) where
  isSub := by
    intro a b c d hac hbd
    rw [(s.square hac hbd).push_le_iff, he, he]
    exact hu.isSub hac hbd
  pull {a b c} hab hbc := by
    apply (s.seg _ _).pull_injective
    rw [(s.square le_rfl hbc).pull_pull, he, hu.pull hab hbc, ← he,
      inf_eq_left.mpr ((s.seg _ _).pull_le_hi _)]
  push {a b c} hab hbc := by
    rw [(s.square hab le_rfl).push, he, hu.push hab hbc, ← he, Sq.push_pull]
  len {a b} hab := by
    rw [mul_sub, ← hu.len hab, ← hl.len hab, ← he, (s.seg _ _).sb_pull]
    rw [lo, add_sub_cancel_right]

end Slice

variable [Measured C]

namespace Clock

variable {X : Win C} (c : Clock X)

omit [Measured C] in
private theorem ch_push_chain {a b d e f g : ℝ} (had : a = d) (hbe : b = e)
    (hdf : d = f) (heg : e = g) (U : Sb (X a b)) :
    (X.ch d e f g).push ((X.ch a b d e).push U) = (X.ch a b f g).push U := by
  subst d e f g
  simp

theorem move_inv (s t : ℝ) (hst : s + t = 0) {a b} (U : Sb (X a b)) :
    (X.ch _ _ a b).push (c.move t (c.move s U)) = U := by
  have h := congrArg ((X.ch _ _ a b).push) (c.move_add s t U)
  rw [ch_push_chain (add_assoc ..) (add_assoc ..) (by rw [hst, add_zero])
    (by rw [hst, add_zero])] at h
  rw [← h, hst, c.move_zero, ch_push_chain (add_zero a).symm (add_zero b).symm
    (add_zero _) (add_zero _), Ac.Obj.ch_self, Mor.aid_push]

theorem move_le (s : ℝ) {a b} {U V : Sb (X a b)} :
    c.move s U ≤ c.move s V ↔ U ≤ V := by
  refine ⟨fun h => ?_, fun h => c.mono s h⟩
  rw [← c.move_inv s (-s) (add_neg_cancel _) U, ← c.move_inv s (-s) (add_neg_cancel _) V]
  exact Mor.push_mono _ (c.mono (-s) h)

/-- Clock shifts are order isomorphisms of subobject lattices. -/
def iso (s a b : ℝ) : Sb (X a b) ≃o Sb (X (a+s) (b+s)) where
  toFun := c.move s
  invFun V := (X.ch _ _ a b).push (c.move (-s) V)
  left_inv := c.move_inv s (-s) (add_neg_cancel _)
  right_inv V := by
    rw [c.move_push s (by simp) (by simp), c.move_inv (-s) s (neg_add_cancel _)]
  map_rel_iff' := c.move_le s

theorem move_sup (s : ℝ) {a b} (U V : Sb (X a b)) :
    c.move s (U ⊔ V) = c.move s U ⊔ c.move s V :=
  (c.iso s _ _).map_sup ..

theorem move_inf (s : ℝ) {a b} (U V : Sb (X a b)) :
    c.move s (U ⊓ V) = c.move s U ⊓ c.move s V :=
  (c.iso s _ _).map_inf ..

end Clock

namespace Slice

variable {X Y : Win C} (s : Slice X Y) (c : Clock X)

omit [Measured C] in
private theorem pull_ch {a b d e} (had : a = d) (hbe : b = e) (V : Sb (Y a b)) :
    (s.seg d e).pull ((Y.ch a b d e).push V) =
      (X.ch a b d e).push ((s.seg a b).pull V) := by
  subst d e
  simp

theorem exists_clock
    (hl : ∀ t a b, c.move t (s.seg a b).lo = (s.seg _ _).lo)
    (hu : ∀ t a b, c.move t (s.seg a b).hi = (s.seg _ _).hi) :
    ∃ d : Clock Y, ∀ t {a b} (V : Sb (Y a b)),
      (s.seg _ _).pull (d.move t V) = c.move t ((s.seg a b).pull V) := by
  let m t {a b} (V : Sb (Y a b)) :=
    (s.seg _ _).push (c.move t ((s.seg a b).pull V))
  have hm t {a b} (V : Sb (Y a b)) :
      (s.seg _ _).pull (m t V) = c.move t ((s.seg a b).pull V) :=
    (s.seg _ _).pull_push_of_mem ((hl t a b).ge.trans (c.mono t ((s.seg a b).lo_le_pull V)))
      ((c.mono t ((s.seg a b).pull_le_hi V)).trans (hu t a b).le)
  refine ⟨{
    move := m
    mono := ?_
    len_move := ?_
    move_push := ?_
    move_pull := ?_
    move_zero := ?_
    move_add := ?_
    advance := ?_
  }, hm⟩
  · intro t a b U V h
    rw [← (s.seg _ _).pull_le_pull, hm, hm]
    exact c.mono t ((s.seg _ _).pull_mono h)
  · intro t a b V
    have h := congrArg (len C).sb (hm t V)
    rw [c.len_move, Sq.sb_pull, Sq.sb_pull, ← hl t a b, c.len_move] at h
    exact add_right_cancel h
  · intro t a b d e h k V
    apply (s.seg _ _).pull_injective
    rw [hm, (s.square h k).pull_push, c.move_sup, c.move_push t h k, hl,
      (s.square (add_le_add h le_rfl) (add_le_add k le_rfl)).pull_push, hm]
  · intro t a b d e h k V
    apply (s.seg _ _).pull_injective
    rw [hm, (s.square h k).pull_pull, c.move_inf, c.move_pull t h k, hu,
      (s.square (add_le_add h le_rfl) (add_le_add k le_rfl)).pull_pull, hm]
  · intro a b V
    apply (s.seg _ _).pull_injective
    rw [hm, c.move_zero, s.pull_ch (add_zero _).symm (add_zero _).symm]
  · intro t u a b V
    apply (s.seg _ _).pull_injective
    rw [hm, c.move_add, s.pull_ch (add_assoc ..) (add_assoc ..), hm, hm]
  · intro t ht a b V
    rw [(s.square (le_add_of_nonneg_right ht) (le_add_of_nonneg_right ht)).push_le_iff,
      hm]
    exact c.advance t ht _

end Slice
end OAI.NumberTheory.Langlands.Win
