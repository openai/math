module

public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter.Fuse
public import OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Tug.Tartan
import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Crew.Pennant

/-!
# Getting a session
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory DG Kneeboard Collapse Tug

section

variable {ι E : Type} {L : Lab ι} {V : Lab.Venue L}
    {C : DGCat.{0}} [Stable C] [AddCommMonoid E]
    {p : Price V.C.triCat} {q : Price C.triCat}
    {P : V.C ⟶ C} {m : E → Mark C}
    {e f : E} {x y : Mark V.C}

omit [Stable C] in
private lemma nest (a : Mark.Law m)
    (h : x.BacksMap (m e) P) (k : y.BacksMap (m f) P)
    (z : ∀ X, (m (e+f)).arrow X = 0)
    (t : ∀ X, Nonempty ((m (e+f)).obj X ≅ X)) :
    Snug P x y := by
  refine .mk h k ?_ ?_
  · intro X
    obtain ⟨i, hi⟩ := a.add e f X
    rw [← hi, z, Limits.zero_comp]
  · exact fun X => ⟨(a.add e f X).choose.symm ≪≫ (t X).some⟩

private lemma snug (g : Gantry p q P m e f x y) : Snug P x y ∧ Snug P y x :=
  ⟨nest g.law g.backsA g.backsB g.zero g.flat,
   nest g.law g.backsB g.backsA (by rw [add_comm]; exact g.zero)
     (by rw [add_comm]; exact g.flat)⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chord

namespace OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter

open _root_.CategoryTheory DG Chord Tug PIT Wall

set_option backward.isDefEq.lazyProjDelta false

theorem wired [Price.InitialAPI] [SealLaw]
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
    {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {P : Counter S σ} {M : Machine I}
    {F : Folio M D P.ι} {q : P.E →+ D} {n : ℕ}
    {k : Bench.Cart M.bench N}
    {a : (base P F q).feasible} {t : Performance ((base P F q).scene.sec .full).C N}
    (h : Letter (base P F q) n a .full) (g : F.Patron k P.footing.cone .full t) :
    h.Wired t := by
  intro e f x y z px py _ board
  let V := (base P F q).scene.sec .full
  let X := (base P F q).scene.gen .full
  have w : Window V (look (base P F q) a .full) := fun _ hz => ⟨_, _, h.shows hz⟩
  obtain ⟨r, ⟨d⟩⟩ := Crew.pennant t (H := F.hedge) F.eff g.open'.clear X g.carnival.rides
  have b : Armed V X (Crew.crew t) :=
    ⟨berth h.ready h.tiny h.bench, g.carnival.toFestive.access⟩
  obtain ⟨s, s'⟩ := snug (V := V) board
  exact session w b d (Crew.readout t) px py s s'

end OAI.NumberTheory.Langlands.LatticeModifications.Denouement.Letter
