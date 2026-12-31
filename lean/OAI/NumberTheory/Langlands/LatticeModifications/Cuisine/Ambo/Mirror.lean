module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Airing
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Guardian.Visa

/-!
# Delivering through unary meals

Lift stamped probes through the watch to unary stamped probes (possibly
loading cargo), with invertible, square tapes restoring the watch.
Wage credit is either backed via any unary cover, or static within
the watch (and probe traffic has the full window).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo

open Supply PIT Cube
open scoped Ac

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable [Serre.Available.{0}] {Z : Type}

section

variable (j : Ambo M D) (e : Edict M D ι) (o : Office M D)
    (w : Wage e.st.U o.lamp Z)

abbrev StageLit (q : Sheet M.N D) :=
  j.stamp.LitAt e.st (j.face e w) q

/-- Credit alignment. -/
inductive Covers : Prop
  | aligned (send : ∀ {p q}, j.StageLit e o w p → j.StageLit e o w q → p.tag = q.tag →
      ∀ (f : Tape M p.box (j.watch.box q.box)), (mealMap e.st.U o.lamp f).IsIso →
        (mealMap e.st.U o.lamp f).push (tip e.st.U o p) = j.credit w q)
  | frozen
    (whole : ∀ {p}, j.StageLit e o w p → tip e.st.U o p = ⊤)
    (send : ∀ {p q}, j.StageLit e o w p → j.StageLit e o w q →
      ∀ (f : Tape M (j.watch.box p.box) (j.watch.box q.box)),
        (mealMap e.st.U o.lamp f).push (j.credit w p) ≤ j.credit w q)

structure Mirror (x : Context M D) where
  y : Context M D
  map (q : Sheet M.N D) : Tape M (y.sheet * q).box (j.watch.box (x.sheet * q).box)
  tag : y.sheet.tag = x.sheet.tag
  visible {q} : j.Visible e w x q → j.Visible e w y q
  iso {q} : j.Visible e w x q → (mealMap e.st.U o.lamp (map q)).IsIso
  square {p q} : j.Visible e w x p → j.Visible e w x q →
    ∀ f : MX M p.box q.box,
    mealMap e.st.U o.lamp ((f.wl y.sheet.box).tape o.mask) ≫ₐ mealMap e.st.U o.lamp (map q) =
    mealMap e.st.U o.lamp (map p) ≫ₐ j.watch.turn e.st.U o.toViewer (f.wl x.sheet.box)

end

variable {j : Ambo M D} {e : Edict M D ι} {o : Office M D}
  {w : Wage e.st.U o.lamp Z}
variable [OpenWater] [HarborCore]

lemma Covers.air (h : j.Covers e o w) (g : Guardian e o)
    (C : ∀ x, Nonempty (j.Mirror e o w x)) :
    j.Air e o w where
  pulse {x} c a z u := by
    obtain ⟨m⟩ := C x
    refine Mor.IsIso.of_seq_right ?_ (m.iso (u ⊥))
    rw [← m.square (u ⊥) (u ⊤)]
    exact (g.pulse_iso a z fun v => (m.visible (u v)).1).seq (m.iso (u ⊤))
  tip {x _ _ _ _} u v z := by
    obtain ⟨m⟩ := C x
    obtain ⟨a,b⟩ := g.tips (m.visible u).1 (m.visible v).1 z
    have tag (p : Sheet M.N D) : (m.y.sheet*p).tag = (x.sheet*p).tag :=
      congrArg (· + p.tag) m.tag
    dsimp only
    cases h with
    | aligned t =>
      rw [← t (litAt (m.visible u)) (litAt u) (tag _) _ (m.iso u),
        ← t (litAt (m.visible v)) (litAt v) (tag _) _ (m.iso v),
        ← Mor.seq_push, ← m.square u v, Mor.seq_push]
      refine ⟨Mor.push_mono _ a,fun k => ?_⟩
      rw [bot_unique (b k),Mor.push_bot]
    | frozen t c =>
      refine ⟨c (litAt u) (litAt v) _,fun k => le_trans (Mor.push_mono _ le_top) ?_⟩
      rw [← (m.iso u).epic.range, ← Mor.push_top,
        ← t (litAt (m.visible u)), ← Mor.seq_push, ← m.square u v, Mor.seq_push,
        bot_unique (b k),Mor.push_bot]

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ambo
