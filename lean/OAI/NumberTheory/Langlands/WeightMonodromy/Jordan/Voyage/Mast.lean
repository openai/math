module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage.Cabin
public import OAI.NumberTheory.Langlands.Hoist
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Hoisting on a port

Use a sheet plus a phase-disjoint sheet to construct `Rig`.
Acceptance criterion for tilted cuts in terms of bounds on each piece jet.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage

open Arena

open Sparse Restr Incidence Real
open scoped Ac

variable {V A G : Type} {P : PhaseData G}
variable {C : Ac.{0}} [Abel C] [Measured C]
variable [Fintype A] {s : Sky C V A P} {b : Board} {h : b.High}

namespace Port

variable (p : Port s) (m : Chart P) (I : Zone)

abbrev jet (j : m.Piece) := s.loc.pieceJet p.z m.Q P j

abbrev age (t : ℝ) : Sb (I.atW p.slab) :=
  s.loc.age p.z m.Q P I.lo I.hi t

def cells : Split (I.atW p.slab) m.Cell := (p.split m I).map Prod.fst

theorem cells_part (u) :
    (p.cells m I).part u = s.loc.cells p.z m.Q P I.lo I.hi u := by
  have eq : (p.split m I).block = s.loc.piece p.z m.Q P I.lo I.hi :=
    funext (p.packs m I).pieceSplit
  rw [cells, Split.part_map, PlaceDiagram.cells, ← eq, ← Split.part_finset]
  congr 1
  ext
  simp

variable {t : ℝ}

theorem age_stable (ht : t ∈ Set.Icc 0 1) :
    (p.split m I).Stable (p.age m I t) :=
  (p.packs m I).age_stable ht (p.packs m I).pieceSplit

theorem len_age (ht : t ∈ Set.Icc 0 1) :
    (len C).sb (p.age m I t) = t * len C (I.atW p.slab) := by
  rw [age, (p.packs m I).age_len ht, p.len_at]
  unfold z Zone.size
  ring

theorem age_mono : MonotoneOn (p.age m I) (Set.Icc 0 1) := (p.packs m I).age_mono

omit [Measured C] in
private theorem sends {X Y : Win C} (f : Mor X Y) {l t u v} (lo : l ≤ u) (hi : t ≤ v) :
    (Y.ch l t u v).Sends (f.seg l t).range (f.seg u v).range := by
  rw [Mor.sends_iff_push, ← Mor.range_seq, ← f.seg_nat lo hi]
  exact Mor.range_seq_le ..

variable {I} {J : Zone}

theorem ch (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) :
    (p.slab.ch I.lo I.hi J.lo J.hi).Blockwise (p.split m I) (p.split m J) := by
  rw [Mor.blockwise_iff_block]
  intro j
  rw [block, block]
  exact sends (s.loc.pieceEmit p.z m.Q P j) lo hi

theorem ch_age (lo : I.lo ≤ J.lo) (hi : I.hi ≤ J.hi) (t) :
    (p.slab.ch I.lo I.hi J.lo J.hi).Sends (p.age m I t) (p.age m J t) := by
  rw [Mor.sends_iff_pull]
  refine Finset.sup_le (fun j hj => ?_)
  rw [← Mor.push_le_iff]
  refine le_trans ?_ (Finset.le_sup hj)
  rw [← Mor.sends_iff_push]
  exact sends (s.loc.emit ..) lo hi

section Rig
variable (m' : Chart P) (q : Dial)

/-- Opposite age flag from phase-disjoint sheet. -/
def rig (sharp : m.Sharp q p.H)
    (disj : Disjoint (P.support m.Q.S) (P.support m'.Q.S)) :
    Rig q p.slab where
  Cell := m.Cell
  cells := p.cells m
  F I i := p.age m I (q.age i)
  G I i := p.age m' I (1 - q.age i)
  len_F I _ hi := p.len_age m I (q.age_mem hi)
  mono I _ _ hi hj := p.age_mono m I (q.age_mem (hi.trans hj)) (q.age_mem hj) (q.age_mono hi)
  stable I _ hi := (p.age_stable m I (q.age_mem hi)).map _
  compl I _ hi := (s.packed p.ok).age_isCompl m.sheet m'.sheet disj I.le (q.age_mem hi)
  ch_cells lo hi := (p.ch m lo hi).map _
  ch_F lo hi _ _ := p.ch_age m lo hi _
  ch_G lo hi _ _ := p.ch_age m' lo hi _
  a i := m.alt p.H (m.Q.cell i).lo
  b i := m.alt p.H (m.Q.cell i).hi
  narrow := sharp.narrow

end Rig

variable (I)

theorem through_stable {d} (lo : I.lo ≤ d) (hi : d ≤ I.hi) :
    (p.split m I).Stable (I.through p.slab d) := by
  let J : Zone := ⟨I.lo, d, lo⟩
  have h := (p.ch m (I := J) (J := I) le_rfl hi).asRel.range
  rw [RelA.range_asRel] at h
  exact h

abbrev young (j) (t : ℝ) : Sb (I.atW (p.jet m j)) :=
  ((s.loc.send p.hub (t * m.Q.highOrd p.H) (m.Q.pieceBand P j)
    p.hub (m.Q.highOrd p.H) (m.Q.pieceBand P j)).seg I.lo I.hi).range

variable [Finite G] [Nonempty G]

theorem through_pull {d} (lo : I.lo ≤ d) (hi : d ≤ I.hi) (j) :
    (p.emit m I j).pull (I.through p.slab d) = I.through (p.jet m j) d := by
  have mono := (p.packs m ⟨d, I.hi, hi⟩).piece_mono j
  rw [Zone.through, ExactA.iff_range.mp (p.law.cut lo hi).exact, ← Mor.ker_seq, emit,
    ← (s.loc.pieceEmit p.z m.Q P j).seg_nat lo le_rfl, mono.ker_seq]
  exact (ExactA.iff_range.mp ((p.piece_law m j).cut lo hi).exact).symm

theorem age_push (ht : t ∈ Set.Icc 0 1) (j) :
    (p.emit m I j).push (p.young m I j t) = p.age m I t ⊓ (p.split m I).block j := by
  have pos := (m.high_pos p.pos).le
  rw [show (p.split m I).block j = _ from (p.packs m I).pieceSplit j, age,
    (p.packs m I).age_inf ht, emit, young, ← Mor.range_seq, ← Mor.seg_seq,
    PlaceDiagram.pieceEmit,
    s.base.basic.send_emit p.width_nonneg le_rfl p.ok.hub.ge (mul_nonneg ht.1 pos)
      (mul_le_of_le_one_left pos ht.2) le_rfl (s.piece_short m j)]
  rfl

/-- Critical tilt on a slab from piece tilts `Z`. Add the ordinary cut explicitly. -/
def tilt (d : ℝ) (Z : ∀ j, Sb (I.atW (p.jet m j))) : Sb (I.atW p.slab) :=
  I.through p.slab d ⊔ Finset.univ.sup (fun j => (p.emit m I j).push (Z j))

omit [Finite G] [Nonempty G] in
theorem push_tilt (d Z j) : (p.emit m I j).push (Z j) ≤ p.tilt m I d Z :=
  le_sup_of_le_right (Finset.le_sup (f := fun j => (p.emit m I j).push (Z j)) (Finset.mem_univ j))

/-- Piece-jet sandwich. -/
def Sandwich (d : ℝ) (Z : ∀ j, Sb (I.atW (p.jet m j))) : Prop :=
  ∀ j t, t ∈ Set.Icc 0 1 →
    let cut (s : ℝ) := I.through (p.jet m j) (d + (1 - t) * m.alt p.H s)
    p.young m I j t ⊓ cut (m.Q.cell j.1).lo ≤ Z j ∧
    Z j ≤ p.young m I j t ⊔ cut (m.Q.cell j.1).hi

theorem tilt_rig (q : Dial) (sharp : m.Sharp q p.H) (m' : Chart P)
    (disj : Disjoint (P.support m.Q.S) (P.support m'.Q.S)) {d Z}
    (lo : I.lo ≤ d) (room : d + q.maxAlt ≤ I.hi)
    (h : p.Sandwich m I d Z) :
    (p.rig m m' q sharp disj).Tilt I d (p.tilt m I d Z) := by
  have bounds {t a : ℝ} (ht : t ∈ Set.Icc 0 1) (pos : 0 ≤ a) (bd : a ≤ q.maxAlt) :
      let u := d + (1 - t) * a
      d ≤ u ∧ u ≤ I.hi :=
    ⟨le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ht.2) pos), (add_le_add le_rfl
      ((mul_le_of_le_one_left pos (sub_le_self _ ht.1)).trans bd)).trans room⟩
  constructor
  · intro c i hi
    change m.Cell at c
    have t := q.age_mem hi
    have n := sharp.narrow c
    obtain ⟨lower, upper⟩ := bounds t (n.lower_pos.le.trans n.le) n.upper
    change _ ≤ (p.cells m I).part {c}ᶜ ⊔ p.age m I (q.age i) ⊔ 
      I.through p.slab (d + (1 - q.age i) * m.alt p.H (m.Q.cell c).hi)
    refine sup_le (le_sup_of_le_right (I.through_mono _ lower upper)) (Finset.sup_le ?_)
    intro j _
    by_cases e : j.1 = c
    · subst c
      refine ((p.emit m I j).push_mono (h j _ t).2).trans ?_
      dsimp only
      rw [Mor.push_sup, p.age_push m I t, ← p.through_pull m I (lo.trans lower) upper,
        Mor.push_pull]
      exact sup_le_sup (inf_le_left.trans le_sup_right) inf_le_left
    · refine le_sup_of_le_left (le_sup_of_le_left ?_)
      refine le_trans ?_ ((p.split m I).block_le_part (i := j) (s := Prod.fst ⁻¹' {c}ᶜ) e)
      rw [block]
      exact Mor.push_le_range ..
  · intro c i hi
    change m.Cell at c
    have t := q.age_mem hi
    have n := sharp.narrow c
    obtain ⟨lower, upper⟩ := bounds t n.lower_pos.le (n.le.trans n.upper)
    let u := d + (1 - q.age i) * m.alt p.H (m.Q.cell c).lo
    let a : Set m.Piece := Prod.fst ⁻¹' {c}
    change p.age m I (q.age i) ⊓ (p.split m I).part a ⊓ I.through p.slab u ≤ _
    refine (((p.age_stable m I t).inf ((p.split m I).stable_part a)).inf
      (p.through_stable m I (lo.trans lower) upper)).le_of_block (fun j => ?_)
    by_cases e : j.1 = c
    · subst c
      refine le_trans ?_ (((p.emit m I j).push_mono (h j _ t).1).trans (p.push_tilt m I d Z j))
      dsimp only
      rw [← p.through_pull m I (lo.trans lower) upper, Mor.push_inf_pull, p.age_push m I t]
      exact le_inf (le_inf (inf_le_left.trans (inf_le_left.trans inf_le_left)) inf_le_right)
        (inf_le_left.trans inf_le_right)
    · have dis := (p.split m I).disjoint_part
        (Set.disjoint_singleton_right.mpr (show j ∉ a from e))
      exact (inf_le_inf_right _ (inf_le_left.trans inf_le_right)).trans
        (dis.eq_bot.trans_le bot_le)

end Port

namespace Hull

variable {H floor : ℝ} {z : Station A} {c : Course P b H floor} (u : Hull s z c)

theorem sharp (h) (hc : ¬ b.Late h) :
    (c.wing h).chart.Sharp c.dial u.port.H := by
  rw [show u.port.H = H from u.eqH]
  exact c.sharp h hc

def Accepts (T : ∀ I : Zone, ℝ → Sb (I.atW u.port.slab)) (r : Rig c.dial u.port.slab) : Prop :=
  (∀ l, r.wind.Trim s.full (u.low l)) ∧
  (∀ (I : Zone) d, I.lo ≤ d → d + c.dial.maxAlt ≤ I.hi → r.Tilt I d (T I d))

theorem accepts_eq {T T' : ∀ I : Zone, ℝ → Sb (I.atW u.port.slab)}
    (e : ∀ (I : Zone) d, I.lo ≤ d → d + c.dial.maxAlt ≤ I.hi → T I d = T' I d) :
    u.Accepts T = u.Accepts T' := by
  funext r; unfold Accepts
  exact propext (and_congr_right' (forall_congr' (fun I => forall_congr' (fun d =>
    forall_congr' (fun lo => forall_congr' (fun hi => by rw [e I d lo hi]))))))

variable [Finite G] [Nonempty G]

theorem accepts_tilt {h} (hc : ¬ b.Late h)
    {Z : ∀ (I : Zone), ℝ → ∀ j, Sb (I.atW (u.port.jet (c.wing h).chart j))}
    (sand : ∀ (I : Zone) d, I.lo ≤ d → d + c.dial.maxAlt ≤ I.hi →
      u.port.Sandwich (c.wing h).chart I d (Z I d)) :
    ∃ r, u.Accepts (fun I d => u.port.tilt (c.wing h).chart I d (Z I d)) r := by
  obtain ⟨m', disj, carve⟩ := u.aux h hc
  let r := u.port.rig _ m' c.dial (u.sharp h hc) disj
  refine ⟨r, fun l => r.trim _ _ (u.defect l) ?_ ?_ ?_ ?_, fun I d lo hi =>
    u.port.tilt_rig _ _ c.dial _ _ _ lo hi (sand _ _ lo hi)⟩
  · intro a
    change (u.low l).Carves _ ((u.port.cells (c.wing h).chart s.full).part a) _
    erw [Port.cells_part]
    exact u.cells h hc l a
  · exact fun _ hi => u.age h hc l (c.dial.age_mem hi)
  · exact fun _ hi => carve l _ ⟨sub_nonneg.mpr (c.dial.age_mem hi).2,
      sub_le_self _ (c.dial.age_mem hi).1⟩
  · rw [u.port.len_full, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    exact u.budget h hc

end Hull
end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Voyage
