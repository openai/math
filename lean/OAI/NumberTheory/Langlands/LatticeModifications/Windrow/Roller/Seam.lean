module
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Roller.Splice
public import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Meter

/-! # Uniqueness by joint detection -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Windrow
open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {A : Ac.{0}} [Tensor A]
    {I D ι : Type} [AddCommGroup D] {M : PIT.Machine I}
    {F : PIT.Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}]
    {q : F.Prompt L m A}
    {T : Test ι} {i : Link q T}

namespace Roller
variable {s : ActionA (F.V L m) A} {k : q.Cue s}
    (r : Roller i) (z : Track q) {x : F.seeds.Obj}
    {p : T.Packet} {a d : A}

local notation "X" => F.X L m

abbrev BrightIn (i : Link q T) := Bright (fun x => peek i (X x))

variable {r}

lemma dest_bright (i : Link q T) (g : Gesture k x a) :
    BrightIn i (peek i (s (X x) a)) :=
  ⟨_,⟨(peek i).iso g.hop.symm⟩⟩

lemma Ready.check (w : r.Ready) (x)
    {y y'} (l : BrightIn i y) (l' : BrightIn i y')
    {f g : Mor y y'} (h : ∀ n p, r.Joint n p → r.live x p →
      (obs q T p).map f = (obs q T p).map g) : f = g :=
  detect_bright (obs q T) (fun p => r.Shared p ∧ r.live x p)
    (fun a b e => w.detects [x] a b (fun p j k => e p ⟨j,k x (by simp)⟩)) l l'
    (by rintro p ⟨⟨n,⟨j⟩⟩,k⟩; exact h n p j k)

variable [RoofLaw]

lemma Ready.uses (w : r.Ready) (v : q.c.Good) (g : Gesture k x a) (u : Knot s z i x a)
    (h : r.Pin k u) : r.Uses g u := by
  obtain ⟨l,c⟩ := w.splice z v g
  suffices u = l from this.symm ▸ @c
  have d := dest_bright i g
  exact IsoA.ext (w.check x (d.of u.symm) d fun _ _ j p =>
    (r.grow_iso (j.model k) p _).cancel_right.mp ((h j p).trans (c.pin w.raw j p).symm))

lemma Ready.meter (w : r.Ready) (v : q.c.Good)
    (g : ∀ x a, Nonempty (Gesture k x a)) :
    ∃ e : Meter (F.gen L m) s (z.line T).action q.c.action (peek i),
      ∀ x a, r.Pin k (e.app x a) := by
  choose u c using fun x a => w.splice z v (g x a).some
  have h x a : r.Pin k (u x a) := Uses.pin w.raw (@c x a)
  refine ⟨⟨u,fun x a => ⟨_,⟨(g x a).some.hop.symm⟩⟩,?_⟩,h⟩
  intro xs _ _ l l' d
  refine w.detects xs _ _ ?_
  rintro p ⟨n,⟨j⟩⟩ b
  exact d ⟨_,z.listen T p,j.model k⟩ fun x hx a => (r.tie_fit _ _ _).mp (h x a j (b x hx))

end Roller
end OAI.NumberTheory.Langlands.LatticeModifications.Windrow
