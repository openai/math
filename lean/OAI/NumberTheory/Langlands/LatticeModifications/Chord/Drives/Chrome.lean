module

public import OAI.NumberTheory.Langlands.LatticeModifications.Thrust
public import OAI.NumberTheory.Langlands.BUP.Issue
public import OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark.MarkTrace
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Cameo

/-!
# Mixed velocity and mark for the book
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Lab Collapse _root_.Filter

theorem Drives.mix [BookLaw] [Price.InitialAPI]
    {J ι : Type} {U : UFrame J} {L : Lab ι} (B : Catalog U L)
    {d : ℕ} {D : Type} [AddCommGroup D] {eff : D → Prop} {Q : Graph} {tilt : Tilt eff}
    {v : ι → ℝ} {x : ∀ i, (Q.box (PIT.relief eff)).Rep (B.C i).Obj}
    {X : (Q.box (PIT.relief eff)).Rep B.book.C.Obj}
    {m : ∀ i, Mark (B.C i)}
    (s : B.Stock d) (h : B.bup.Issues x X)
    (a : ∀ᶠ i in U.f, Drives (B.A i) tilt (x i) ((B.path i).vec v) (m i)) :
    ∃ n, Drives B.book tilt X v n ∧ Mark.Trace B.bup m n := by
  classical
  have point (i) : Nonempty (Streak (B.C i)) :=
    ⟨{ obj := fun _ => (B.C i).eta
       seg := fun _ => 𝟙 _
       half := fun _ => Category.id_comp _
       base := ⟨.refl _⟩ }⟩
  let P (i) (z : Streak (B.C i)) :=
    Runs (B.A i) z ((B.path i).vec v) ∧ tilt.Guides z (x i) ∧ z.Hits (m i)
  let S (i) := Classical.epsilon (P i)
  have w : ∀ᶠ i in U.f, P i (S i) :=
    a.mono (fun _ u => Classical.epsilon_spec u)
  choose F f using fun i => (S i).toRay.reel
  obtain ⟨T, r, p⟩ := publish B s (v := v) f (w.mono fun _ k => k.1)
  have q := s.inPrint.valid
  have g := p.guides q ((catalog_durable B).thin q) h (u := tilt) (w.mono fun _ k => k.2.1)
  refine ⟨_, ⟨T, r, g, T.hits⟩, fun z => ?_⟩
  obtain ⟨y, b, c, e⟩ := p.trace z
  refine ⟨y, b, c, ?_⟩
  filter_upwards [e, w]
  rintro i ⟨j, hj⟩ hw
  obtain ⟨k, hk⟩ := (S i).hits.backs hw.2.2 (z.1 i)
  exact ⟨j ≪≫ k, (Category.assoc ..).symm.trans (by rw [hj]; exact hk)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
