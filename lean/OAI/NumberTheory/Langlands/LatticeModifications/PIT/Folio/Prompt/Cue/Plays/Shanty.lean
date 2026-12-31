module
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Waltz
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Lines
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Pilot
import OAI.NumberTheory.Langlands.AcReassociation

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays
open scoped Ac
open DG Filter Bench Thread

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} {F : Folio M D ι}
variable {L : Lab ι} {m : Seal.Mode} [Serre.Available.{0}]
  {A : Ac.{0}} [Tensor A] {q : F.Prompt L m A} {e : ActionA (F.V L m) A} {b : q.Cue e}

private lemma grow_square (h : b.Plays)
    {x y} (f : Mor (F.X L m x) (F.X L m y)) (p hx hy)
    (g : Mor (q.c.F (q.wire x p hx)) (q.c.F (q.wire y p hy)))
    (r : (q.Γ p).map f ≫ₐ q.row y p hy = q.row x p hx ≫ₐ g)
    (a) :
    (q.Γ p).map (e.map f (aid a)) ≫ₐ b.grow y p hy a =
      b.grow x p hx a ≫ₐ q.c.active.wr g a := by
  unfold grow
  apply ((b.mod p).move _ _).hom_isIso.cancel_left.mp
  erw [← raₐ% (b.mod p).natural, ← h.good.active]
  simp

  erw [q.c.zip.wr_eq g a]
  rw [← raₐ% q.c.action.map_seq, ← raₐ% q.c.action.map_seq, r]

-- repeated from Pilot (private there); isolates categorical rearrangement
omit [Serre.Available] in
private lemma cube {C : Ac} {X Y X' Y' W Z W' Z' : C}
    {f : Mor X Y} {f' : Mor X' Y'} {g : Mor W Z} {g' : Mor W' Z'}
    {a : Mor X X'} {d : Mor Y Y'} {j : Mor W W'} {k : Mor Z Z'}
    {u : Mor X W} {v : Mor Y Z} {p : Mor X' W'} {r : Mor Y' Z'}
    (front : f ≫ₐ v = u ≫ₐ g)
    (left : a ≫ₐ p = u ≫ₐ j)
    (right : d ≫ₐ r = v ≫ₐ k)
    (back : f' ≫ₐ r = p ≫ₐ g')
    (base : g ≫ₐ k = j ≫ₐ g') :
    (f ≫ₐ d) ≫ₐ r = (a ≫ₐ f') ≫ₐ r := by
  rw [Mor.seq_assoc, right, ← Mor.seq_assoc, front, Mor.seq_assoc, base,
    ← Mor.seq_assoc, ← left, Mor.seq_assoc, ← back, Mor.seq_assoc]

set_option backward.isDefEq.respectTransparency.types false in
lemma waltz [Rollout.Tools] (h : b.Plays)
    (live : ∀ x, ∀ᶠ p in F.studio.test.high, F.roll.live x p) : b.Waltz := by
  refine ⟨h, live, ?_⟩
  intro x y f a
  apply (b.sit y a).inv_isIso.cancel_right.mp
  apply h.detect
  filter_upwards [live x, live y] with p hx hy
  rw [AF.map_seq]
  conv => rhs; rw [AF.map_seq]
  refine congrArg (· ≫ₐ _) ?_
  apply h.toValid.row_cancel (F.plus y a) _ hy
  erw [AF.map_seq, AF.map_seq]
  exact cube
    (h.grow_square (F.line L m f) p hx hy _ (h.line f p hx hy) (q.c.via a))
    (h.seat x a p hx) (h.seat y a p hy)
    (h.line (h.op.carriage.edge f a) p hx hy) (h.say_edge f a p hx hy)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt.Cue.Plays

end
end
