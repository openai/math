module

public import OAI.NumberTheory.Langlands.LatticeModifications.Console.Screen
public import OAI.NumberTheory.Langlands.GenerationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Panel
import OAI.NumberTheory.Langlands.LatticeModifications.Console.Display.Socket
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ATBasic

/-!
# Manufacture a PP screen

Include a screen for each allowed grade. Every paid packet evaluation
can also be bundled from those, so the singleton evaluations detect arrows.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Console
open scoped Ac

variable {G : Type} [AddCommGroup G] {B : Bench} {W : Heart}
variable {R : Graded B.N G} {e : B.Eye W}
variable {C : Ac.{0}} [Abel C] (j : AF (pktAc R e.active) C)

private def Reads (p : Pkt B.N G) (E : AF C W.C) : Prop :=
  E.Exact ∧ Nonempty (AI (j.seq E) (context R e p))

private theorem reads_stack (w : e.Power) (p : Pkt B.N G) (E : p.idx → AF C W.C)
    (h : ∀ i, Reads j (screenGrade B (p.term i).g) (E i)) :
    Reads j p (stack fun i => (E i).seq (w.T.right (p.term i).aux)) :=
  ⟨stack_exact _ (fun i => (h i).1.seq (w.scales _).exact),
   bundle w p (fun i => j.seq (E i))
     (fun i => (Decoder.context ..).some.pull (h i).2.some)⟩

variable [GenerationAPI]

private theorem unique (hj : j.Generates) {p E F} (h : Reads j p E)
    (k : Reads j p F) : Nonempty (AI E F) := by
  obtain ⟨u,_⟩ := (hj.naturals _).lift_iso h.1 k.1 (h.2.some.trans k.2.some.symm)
  exact ⟨u⟩

private theorem quiet (w : e.Power) (hj : j.Generates)
    {p E} (h : Reads j p E) {X Y} (f : Mor X Y)
    (q : ∀ a, ∃ F, Reads j (screenGrade B (p.term a).g) F ∧ F.map f = 0) :
    E.map f = 0 := by
  choose F hf hf0 using q
  obtain ⟨u⟩ := unique j hj h (reads_stack j w p F hf)
  apply (u.app Y).hom_monic.cancel.mp
  rw [u.natural, Mor.zero_seq]
  change _ ≫ₐ bipro.map (fun i => (w.T.right _).map ((F i).map f)) = _
  simp [hf0]

/-- Include any finite collection of evaluations, provided each involved grade
is included. -/
public theorem manufacture (R : Graded B.N G) (h : Live e)
    {ι : Type} [Fintype ι] (p : ι → Pkt B.N G)
    (cover : ∀ i a, ∃ k, p k = .atom ((p i).term a).g (tUnit B.N))
    (t : ι → ℝ) (pos : ∀ i, 0 < t i) :
    ∃ S : Screen R e, (∀ i, S.Funded (p i)) ∧ (∀ X,
      len S.H.C X = ∑ i, t i * len W.C (S.E (p i) X)) := by
  obtain ⟨w⟩ := h.power
  obtain ⟨P⟩ := Panel.make (fun i => context R e (p i)) t pos
  have runs i : Reads P.j (p i) (P.E i) := ⟨P.exact i, ⟨P.read i⟩⟩
  let allowed (v : G) := ∃ i, p i = screenGrade B v
  let fund (y : Pkt B.N G) := ∀ a, allowed (y.term a).g
  have all y : ∃ E : AF P.cat W.C, E.Exact ∧ (fund y → Reads P.j y E) := by
    by_cases hy : fund y
    · choose i hi using hy
      have k := reads_stack P.j w y (fun a => P.E (i a)) (fun a => by rw [← hi]; apply runs)
      exact ⟨_, k.1, fun _ => k⟩
    exact ⟨stack (ι := Empty) Empty.elim, stack_exact _ (fun i => i.elim), fun h => (hy h).elim⟩
  choose E exact reads using all
  let D : Display R e := {
    H := { C := P.cat }
    j := P.j
    generates := P.generates
    allowed := allowed
    E := E
    exact := exact
    read := fun y hy => (reads y hy).2.some
  }
  have detect {X Y} (f : Mor X Y) (hf : ∀ z, D.allowed z → (D.slot z).map f = 0) :
      f = 0 := by
    refine P.detect f fun i => quiet P.j w P.generates (runs i) f fun a => ?_
    exact ⟨D.slot _, reads _ (fun _ => cover i a), hf _ (cover i a)⟩
  let S : Screen R e := ⟨D, fun _ hv => (D.sockets h detect hv).some⟩
  refine ⟨S, cover, fun X => (P.cost X).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
  obtain ⟨u⟩ := unique P.j P.generates (runs i) (reads (p i) (cover i))
  exact congrArg (t i * ·) ((len _).iso (u.app X))

end OAI.NumberTheory.Langlands.LatticeModifications.Console
