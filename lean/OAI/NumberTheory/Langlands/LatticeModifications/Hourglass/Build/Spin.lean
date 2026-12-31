module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Tick
public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Glass
import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Stretch
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Marks

/-!
# Constructing ticks

A test word `Y`, with fastest paid badge `β`. We compare all
eligible terms at once. For each term word `P`, the two lens
cases use

* `A = Y ∪ P`;
* `M` empty or the stamp word.

They share their belt and hence in the wide cell comparison have
identical beaded words.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build

open Supply Vacuum PIT Easel Dust

set_option autoImplicit false

variable {I : Type} {M : Machine I} {i : I}

structure Spin (M : Machine I) (i : I) where
  S : Scheme
  d : Draft
  T : Tray
  K : Kit
  r : RateCard
  w : Weave (M.N i) Badge
  vol : (Col → ℝ) → ℝ
  Y : Tokens
  β : Badge
  m : Marker
  dom : Tokens → Prop

namespace Spin

variable (s : Spin M i)

structure Applies (δ R : ℚ) (P : Tokens) : Prop where
  sub : P ⊆ s.K.tokens
  disj : Disjoint s.Y P
  before : s.K.Before P s.m.word
  behind : ∀ x ∈ s.S.base s.d P, s.T.slower x s.β
  width : s.Y.width s.S.col + P.width s.S.col ∈ Set.Icc δ R

structure Ready (δ R : ℚ) : Prop where
  legible : s.S.Legible s.d s.T
  rich : Rich s.S s.d s.T
  lit : Lit s.S s.K.tokens
  kit : s.K ≤ s.T.kit
  mesh : 8 * mesh s.d.n ≤ δ
  slots : s.m.slots = s.S.face.slots
  mark : s.m.word ⊆ s.K.tokens
  word : s.Y ⊆ s.K.tokens
  before : s.K.Before s.Y s.m.word
  first : First s.T (s.S.base s.d s.Y) s.β
  applies {P} : s.dom P → s.Applies δ R P

def A (P : Tokens) := s.Y ∪ P

def mark : Bool → Tokens
  | false => ∅
  | true => s.m.word

def leader : Bool → Badge
  | false => s.β
  | true => s.S.tag s.d (s.m.token s.S.col.1)

def tick (b : Belt) : Tick M i where
  S := s.S
  d := s.d
  K := s.K.tokens
  B := s.T.badges
  w := s.w
  dom := s.dom
  target P := s.vol (s.A P).widthR
  ctx a := s.mark a ∪ s.Y
  rate a := s.r.rate (s.leader a)
  n := b.n
  rx j := s.r.rate (b.bead j)
  wide a P := wide s.S s.d b (s.A P) (s.mark a)
  bead j P := beaded s.S s.d b s.β (s.A P) j
  push _ := push b
  pull a := pull s.S s.d b s.β (s.mark a)

open Finset

lemma start_eq (b : Belt) (a : Bool) (P : Tokens) :
    (s.tick b).start a P = start s.S s.d (s.A P) (s.mark a) :=
  congrArg (s.S.cell s.d) ((union_assoc ..).trans (union_comm ..))

namespace Ready

variable {s} {δ R : ℚ} (g : s.Ready δ R) {P : Tokens}

include g

lemma belt [Rim] : ∃ b, Slack s.S s.d s.T b s.β :=
  g.rich _ (Rim.actual (g.word.trans g.kit.1) g.first.mem)

lemma sub (h : s.dom P) : s.A P ⊆ s.K.tokens :=
  union_subset g.word (g.applies h).sub

lemma msub (a : Bool) : s.mark a ⊆ s.K.tokens := by
  cases a
  · exact empty_subset _
  · exact g.mark

lemma shape (h : s.dom P) (a : Bool) :
    s.K.Before (s.A P) (s.mark a) ∧ (s.mark a).Plain ∧ (s.mark a).width = 0 := by
  cases a
  · exact ⟨s.K.before_empty _, fun _ h => (notMem_empty _ h).elim, Tokens.width_empty⟩
  · exact ⟨g.before.union_left (g.applies h).before, s.m.plain, s.m.width⟩

lemma width (h : s.dom P) : (s.A P).width s.S.col ∈ Set.Icc δ R := by
  rw [A, Tokens.width_union (g.applies h).disj]
  exact (g.applies h).width

lemma original (h : s.dom P) : First s.T (s.S.base s.d (s.A P)) s.β := by
  rw [A, Scheme.base_union]
  exact ⟨mem_union_left _ g.first.mem,
    fun x hx ne => (mem_union.mp hx).elim (fun hy => g.first.wins x hy ne)
      ((g.applies h).behind x)⟩

lemma combined (h : s.dom P) (a : Bool) :
    First s.T (s.S.base s.d (s.A P ∪ s.mark a)) (s.leader a) := by
  cases a
  · rw [Spin.mark, union_empty]
    exact g.original h
  · have e : s.S.base s.d (s.mark true) = {s.leader true} := Scheme.mark_base g.slots
    have mem : s.leader true ∈ s.S.base s.d (s.mark true) := e.symm ▸ mem_singleton_self _
    rw [Scheme.base_union]
    refine ⟨mem_union_right _ mem, fun x hx ne => ?_⟩
    rcases mem_union.mp hx with hx | hx
    · have f := (Kit.before_iff g.kit (g.sub h) (g.msub true)).mp (g.shape h true).1
      exact Scheme.base_lags f hx mem
    · exact (ne (mem_singleton.mp (e ▸ hx))).elim

variable {b : Belt}

lemma glass (hb : Slack s.S s.d s.T b s.β) (h : s.dom P) (a : Bool) :
    Case s.S s.d s.T R b s.β (s.leader a) (s.A P) (s.mark a) := by
  have hs := union_subset (g.sub h) (g.msub a)
  obtain ⟨be, pl, nil⟩ := g.shape h a
  exact ⟨hb, hs.trans g.kit.1, (fun t ht => g.lit t (hs ht)), be.disjoint, pl, nil,
    g.mesh.trans (g.width h).1, Rat.cast_le.mpr (g.width h).2,
    g.original h, g.combined h a⟩

lemma says_all [Rim] (hb : Slack s.S s.d s.T b s.β) (h : s.dom P) : (s.tick b).Says P := by
  have f := fun a => Rim.frame g.legible (g.glass hb h a)
  refine ⟨fun a => ?_, fun a => ?_, fun a => (f a).fits, fun a => ?_, fun a => (f a).right⟩
  · exact disjoint_union_left.mpr
      ⟨(g.shape h a).1.disjoint.symm.mono_right subset_union_right, (g.applies h).disj⟩
  · exact union_subset (union_subset (g.msub a) g.word) (g.applies h).sub
  · rw [start_eq]
    exact (f a).left

lemma continues [Rim] (hb : Slack s.S s.d s.T b s.β)
    {D Q} (h : s.dom P) (k : s.dom Q) (cat : CatWords P D Q) :
    (s.tick b).Continues P D Q := by
  have c : CatWords (s.A P) D (s.A Q) := by
    refine ⟨disjoint_union_left.mpr
      ⟨(g.applies k).disj.mono_right cat.right, cat.disj⟩, ?_⟩
    rw [A, union_assoc, cat.eq]
    rfl
  have j := fun a =>
    (Rim.frame g.legible (g.glass hb h a)).shift (g.glass hb k a) c
  refine ⟨fun a => ?_, fun a => (j a).2.1, (j false).2.2⟩
  rw [start_eq, start_eq]
  exact (j a).1

lemma fee (hb : Slack s.S s.d s.T b s.β)
    {ℓ : Lamp (M.bench i)} {ε : ℝ} (h : s.dom P)
    (scan : Scan s.S s.d s.T R s.w s.r ℓ.cost s.vol ε) :
    (s.tick b).Fee ℓ P ε := by
  have c := fun a => scan (g.glass hb h a)
  refine ⟨fun a => ?_, fun a => (c a).wide_size, (c false).beaded_size,
    fun a => ?_, fun a => (c a).row⟩
  · rw [start_eq]; exact (c a).start_size
  · rw [start_eq]; exact (c a).single

end Ready

/-- Compact bound, uniform since `δ`, `R` bound the current widths directly. -/
def Cap (vol : (Col → ℝ) → ℝ) (R cap : ℝ) :=
  ∀ x ∈ Set.Icc 0 (fun _ => R), |vol x| ≤ cap

lemma cap_exists {vol : (Col → ℝ) → ℝ} (hv : Continuous vol) (R : ℝ) :
    ∃ cap, Cap vol R cap := by
  obtain ⟨c, hc⟩ := ((isCompact_Icc (a := 0) (b := (fun _ => R))).image hv.abs).bddAbove
  exact ⟨c, fun x hx => hc (Set.mem_image_of_mem _ hx)⟩

lemma Ready.bound {s} {δ R : ℚ} (g : Ready (M := M) (i := i) s δ R) (hδ : 0 < δ)
    {P : Tokens} {cap : ℝ} (c : Cap s.vol R cap) (h : s.dom P) :
    |s.vol (s.A P).widthR| ≤ cap := by
  apply c
  have lo := hδ.le.trans (g.width h).1
  have hi := (g.width h).2
  have w (col) : (s.A P).width col ∈ Set.Icc 0 R := by
    by_cases e : col = s.S.col
    · subst col; exact ⟨lo, hi⟩
    · rw [g.legible.width_support ((g.sub h).trans g.kit.1) e]
      exact ⟨le_rfl, lo.trans hi⟩
  exact ⟨fun col => Rat.cast_nonneg.mpr (w col).1, fun col => Rat.cast_le.mpr (w col).2⟩

private lemma no_words {t : Tick M i} {ℓ : Lamp (M.bench i)} (good : t.Good ℓ)
    (empty : ¬∃ P, t.dom P) {ε : ℝ} (hε : 0 < ε) (cap : ℝ) :
    ∃ rx, ({t with rx} : Tick M i).Valid ℓ cap ε := by
  let x := min (t.rate false) (t.rate true)
  have hn : 0 < (t.n : ℝ) := Nat.cast_pos.mpr good.pos
  have hx : 0 < x := lt_min (good.rate_pos _) (good.rate_pos _)
  have lo (a) : x ≤ t.rate a := by
    cases a
    · exact min_le_left ..
    · exact min_le_right ..
  refine ⟨fun _ => ε * x / t.n, ?_, fun h => (empty ⟨_,h⟩).elim,
    fun h => (empty ⟨_,h⟩).elim, fun a => ?_⟩
  · exact { good with
      speech := fun h => (empty ⟨_,h⟩).elim
      continues := fun h => (empty ⟨_,h⟩).elim
      rx_pos := fun _ => div_pos (mul_pos hε hx) hn }
  · change ∑ _ : Fin t.n, ε * x / t.n ≤ ε * t.rate a
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel₀ _ hn.ne']
    exact mul_le_mul_of_nonneg_left (lo a) hε.le

variable {s}

theorem Ready.run [Rim] {δ R : ℚ} (g : s.Ready δ R) (hδ : 0 < δ)
    {cap ε : ℝ} (c : Cap s.vol R cap) (hε : 0 < ε)
    {ℓ : Lamp (M.bench i)} (lamp : ℓ.Balanced)
    (supply : Spigot.Supply (M.bench i).rank)
    (valid : s.w.Valid s.T.badges)
    (support : (M.R i).On s.K.tokens)
    (agrees : Book.Agrees s.K.tokens (M.R i).book (s.S.book s.d s.w))
    (scan : Scan s.S s.d s.T R s.w s.r ℓ.cost s.vol ε) :
    ∃ t : Tick M i, t.Valid ℓ cap ε ∧ t.dom = s.dom ∧
      t.ctx false = s.Y ∧ t.ctx true = s.m.word ∪ s.Y ∧
      t.rate false = s.r.rate s.β ∧
      t.rate true = (s.S.scale s.d s.r).unit s.m := by
  obtain ⟨b, hb⟩ := g.belt
  have good : (s.tick b).Good ℓ :=
    ⟨lamp, supply, valid, agrees, support, g.says_all hb, g.continues hb, Rim.pos hb,
      fun _ => s.r.pos _, fun _ => s.r.pos _⟩
  rw [Scheme.scale_eq g.slots]
  by_cases ne : ∃ P, s.dom P
  · refine ⟨s.tick b, ⟨good, fun h => g.fee hb h scan, fun h => g.bound hδ c h,
      fun a => (scan (g.glass hb ne.choose_spec a)).ratio⟩,
      rfl, empty_union _, rfl, rfl, rfl⟩
  · obtain ⟨_, v⟩ := no_words good ne hε cap
    exact ⟨_, v, rfl, empty_union _, rfl, rfl, rfl⟩

end Spin

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Build
