module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.PorticoFee
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Reserve

/-!
# Vertical comparisons along porticoes

Any nominal comparison on a portico respecting transported offset
arrows continues to respect deployment. Toll comparisons give
actual isomorphisms.

Includes ordinary refinement of models.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico
open AG Space _root_.CategoryTheory Shape Model

variable {R : Roster} {S S' : Shape R} {O : Layer S} {O' : Layer S'}
  {T : Trait S} {T' : Trait S'} {N : Precision S} {N' : Precision S'} {U : Space R.k}
  {M : Model O T} {M' : Model O' T'} {src : U ⟶ M.space} (P : Portico M M' src)
  {s : M.FlexLift N} {s' : M'.FlexLift N'}

structure Contest (L : VLine M.param) (L' : VLine M'.param) where
  comparison :
    (EQC.pull (M.gd.restrictMap src)).obj L.line.sheaf ≅
    (EQC.pull P.map).obj L'.line.sheaf
  frame {A} (x : U A) hx hy :
    comparison.hom.hom.app x (L.frame (src.app x) hx).vec =
      (L'.frame (P.tgt.app x) hy).vec

variable {L : VLine M.param} {L' : VLine M'.param}

lemma contest [VNearAPI R.k] (eq : P.toll L'.div = L.div) :
    Nonempty (P.Contest L L') := by
  have : (L.pull (M.gd.restrictMap src) (M.param.choicesAway src)).div =
      (L'.pull P.map P.away).div := by
    rw [← VDiv.pull_div, ← VDiv.pull_div, ← eq, P.restrict_toll]
  obtain ⟨i,hi⟩ := (VLine.div_eq_iff ..).mp this
  exact ⟨⟨i,fun x hx _ => hi x hx⟩⟩

lemma Contest.agrees {P : Portico M M' src} (c : P.Contest L L')
    (p : Pennon s L) (q : Pennon s' L')
    {A} [IsReduced (A : R.Alg)] {x y : U A} {e a d b}
    (h : s.Edge e a (src.app x) (src.app y))
    (i : s'.Edge d b (P.tgt.app x) (P.tgt.app y))
    (r : P.Reserved x y a b) (ℓ) :
    c.comparison.hom.hom.app y (p.act h ℓ) =
      q.act i (c.comparison.hom.hom.app x ℓ) :=
  P.carried p q _ c.frame h i r ℓ


section Refine

variable {O₂ : Layer S} {X : Model O₂ T} (t : X.FlexLift N)
  (f : M.Map X) (hf : f.layer.e = 1)
  (he : M.act.Equivariant X.act f.map)

private def standard : Portico M X (𝟙 _) where
  tgt := f.map
  base := shift_base _ hf
  map := (M.gd.restrictMap _).trans he.map
  cover := Parameter.ZarNear.id _

variable {A : R.Alg} {x y : M.space A}
include hf he

private lemma settled {e a} (h : s.Edge e a x y) :
    (standard f hf he).Reserved x y a (Actor.lower f.layer.le a) := by
  intro B g hx
  exact ⟨⟨_,_,_,(h.map g).special hx⟩,⟨rfl,rfl⟩,rfl,Actor.lower_map ..⟩

lemma joined (v : X.Valid) [IsReduced A] {e a} (h : s.Edge e a x y) :
    t.Edge e (Actor.lower f.layer.le a) (f.map.app x) (f.map.app y) :=
  ⟨by rw [shift_base _ hf]; exact h.fits.lower _,
    (s.equivariant _ _ t v f hf he a h.fits).symm.trans (congrArg _ h.ends)⟩

lemma portage [IsReduced A] (v : X.Valid)
    {away : M.param.Away X.param f.map} {D : VLine X.param}
    (p : Pennon s (D.pull he.map away)) (q : Pennon t D)
    {e a} (h : s.Edge e a x y) (ℓ) :
    p.act h ℓ = q.act (joined t f hf he v h) ℓ := by
  let c : (standard f hf he).Contest (D.pull he.map away) D :=
    ⟨Iso.refl _,fun _ _ _ => rfl⟩
  exact c.agrees p q h _ (settled f hf he h) ℓ

end Refine
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico
