module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.MatchCarry
import OAI.NumberTheory.Langlands.AG.GD.Transform.GDTransform
import OAI.NumberTheory.Langlands.AG.GD.SimplicialPair

/-! # Moves of pixels -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
open _root_.CategoryTheory AG Space Counter Battalion

variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City S σ T}

variable [C.Flourishes] {i j : C.Site}

namespace Road

variable (f : C.Road i j)

def eye : j.view.Map i.view := f.along.link

lemma square : (f.eye.trans i.w.gaze).Agrees (j.w.gaze.trans f.step) := f.along

lemma strict : f.eye.Strict := by
  have e := f.along.some.preimage i.X.stable
  ext x
  change ptMap i.w.f (ptMap f.ref.sp x) ∈ i.X.cap ↔ ptMap j.w.f x ∈ j.X.cap
  rw [← ptMap_comp, ← Set.mem_preimage,e, Set.mem_preimage,ptMap_comp,← Set.mem_preimage]
  have q : f.step.Strict := T.strict _
  rw [q]

variable {z : i.Q.Pixel} {t : j.Q.Pixel}

def focus (h : t ≤ f.pixel z) : (j.spot t).Map (i.spot z) :=
  ⟨_,f.toGD h,fun x hx => by
    change ptMap z.inc (ptMap (f.toSpace h) x) ∈ i.view.cap at hx
    rw [← ptMap_comp, GD.Pixel.send_inc,ptMap_comp] at hx
    exact f.eye.sub hx⟩

lemma focus_strict (h : t ≤ f.pixel z) : (f.focus h).Strict := by
  ext x
  change ptMap z.inc (ptMap (f.toSpace h) x) ∈ i.view.cap ↔ ptMap t.inc x ∈ j.view.cap
  rw [← ptMap_comp, GD.Pixel.send_inc,ptMap_comp,← f.strict]
  rfl


lemma focus_near (h : t ≤ f.pixel z) :
    (f.focus h).trans (i.near z) = (j.near t).trans f.eye := rfl

lemma focus_far (h : t ≤ f.pixel z) :
    ((f.focus h).trans (i.far z)).Agrees ((j.far t).trans f.step) :=
  ⟨f.square.some.pre t.map⟩

variable [Finite σ]

lemma focus_match (h : t ≤ f.pixel z) {x A n}
    (m : (i.spot z).Match (i.Q.value z) n x A) :
    (j.spot t).Match (j.Q.value t) n ((f.focus h).kPull x) (f.poly A) :=
  (m.pull _).remap f.vec _ (f.value h) (hom_exp f.hom n)

lemma eye_matches {x s n}
    (m : i.w.Matches s n x) :
    j.w.Matches (f.script s) n (f.step.kPull x) :=
  m.along f.along f.nice f.good j.healthy

end Road
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
