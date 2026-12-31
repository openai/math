module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Parade.Runner
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Earn

/-! Parade cash anchor to leaf. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

namespace Parade
open PIT Rees Pane

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
variable {B : Machine I} {p : Lamps B} {d : WheelDial U p}
variable {V : Type} {E : V → V → Type} {A : Type} [GeneralizedBooleanAlgebra A]
  {μ : A → ℝ} {Ω : A}

variable {P : Parade E A d} {h : ℚ} {a : A}

namespace Marches
variable (m : P.Marches μ Ω h)

def icon : P.film.Iso P.loom where
  app v := (m.live v).stable.iso.iso
  natural e := (m.echoes e).sq

abbrev back : P.loom.Hom P.film := (backIso m.icon).hom

abbrev anchor : Display (lamp U p) P.loom where
  ratio := P.purse
  q v := (m.live v).good.sq
  natural e := Chest.earned_square (m.live _) (m.live _) (m.earns e)

lemma hi (v) : (m.back.app v).push (m.anchor.hi v) = (P.pi v).m := by
  have q : m.anchor.hi v = (m.icon.app v).hom.push (P.pi v).m :=
    (m.live v).good.sq_hi.trans (m.live v).stable.high.symm
  change (m.icon.app v).inv.push _ = _
  rw [q, ← Mor.seq_push, IsoA.hom_inv, Mor.aid_push]

lemma lo (v) :
    (m.back.app v).push (m.anchor.lo v) = (d.τ d.W _).push (P.pi v).m := by
  have q : m.anchor.lo v = (d.τ d.W _).push (m.anchor.hi v) := by
    have l := m.live v
    have k := l.good.sq_lo.trans l.stable.low.symm
    have t := l.good.sq_hi.trans l.stable.high.symm
    exact k.trans (congrArg (d.τ d.W _).push t.symm)
  rw [q, ← Mor.seq_push, d.natural, Mor.seq_push, m.hi]

omit [Serre.Available] in
private lemma ker {C : Ac} [Abel C] {X Y X' Y' : C} {s : Sq X Y} {t : Sq X' Y'}
    {f g} (h : s.Square t f g) :
    g.ker = s.push (f.pull t.lo) := by
  rw [← Mor.pull_bot, ← s.push_pull (g.pull _), h.pull_pull, ← Sq.pull_top, s.push_inf_pull,
    inf_top_eq, Sq.pull_bot]

variable [(wheel U p).U.CI]
include m

lemma stamp (j : Steps h) {l : P.lane} (hl : Leaf a j l) :
    ∃ f : P.purse.Hom l.ratio, ∀ v,
      (f.app v).Epic ∧ (f.app v).ker = (P.chest v).K0 j a := by
  have sat := light_sat U (bulbs p)
  have b : 0 ≤ ((j : ℚ) : ℝ) := Rat.cast_nonneg.mpr j.2.1.le
  have hit (v) : (m.back.app v).push (m.anchor.hi v) = l.hi v := by
    rw [m.hi, hl.high, (m.line v a).slit_zero b]
  obtain ⟨f,t⟩ := Display.exists_hom sat.full sat.faithful (fun v => (hit v).le)
    (fun v => by
      rw [m.lo, hl.low, Mor.push_le_iff]
      have r := m.line v a
      exact (r.slit_zero b).ge.trans <| (r.slit_clip b le_rfl (m.wp v)).ge.trans inf_le_right)
  refine ⟨f, fun v => ⟨sat.faithful.of_map_epic ((t v).epic (hit v)), sat.faithful.sub_injective ?_⟩⟩
  rw [sat.exact.sub_ker, ker (t v)]
  refine Eq.trans ?_ ((P.chest v).K0_image (m.live v).good j a).symm
  change (m.anchor.q v).push ((m.icon.app v).inv.pull (l.lo v)) = _
  rw [hl.low, zero_add, ← IsoA.push_eq_pull]
  rfl

end Marches
end Parade
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
