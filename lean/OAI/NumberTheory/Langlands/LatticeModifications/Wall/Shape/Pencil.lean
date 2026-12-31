module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Basin

/-! # One slot of the basin -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)
  (m : ℕ∞) (i : R.I) {w : List (Step R.n R.E)}

def slotAs (h : (S.profile i).word = w) :
    S.uTrim m ⟶ uAtlas R.p R.k R.σ w m :=
  h ▸ S.slot m i

lemma run_slotAs {l : ℕ∞} (k : S.Fits m l) (h : (S.profile i).word = w) :
    S.run k ≫ S.slotAs m i h = S.voyage k i h := by
  subst w; rfl

lemma slotAs_split {l : ℕ∞} (k : S.Fits m l) (h : (S.profile i).word = w) :
    ∃ f, f ≫ S.slotAs m i h = 𝟙 _ := by
  classical
  subst w
  let x : S.atlas l (baseAlg R.k) := fun _ => ((fun _ => 1),1)
  let u := toPt (S.ret m i) ≫ (ptIso _).hom ≫ ofPoint x ≫ S.run k
  let g (j : R.I) : S.ret m i ⟶ S.ret m j :=
    if e : i = j then eqToHom (congrArg _ e) else u ≫ S.slot m j
  refine ⟨prod.lift (pi.lift g) (u ≫ prod.snd), ?_⟩
  change g i = _
  exact dite_eq_left rfl

namespace Rattle.Hot

variable {S} {r : S.Rattle} (z : r.Hot) (m : ℕ∞)

abbrev window := uAtlas R.p R.k R.σ (z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) m

abbrev pane : z.canal m ⟶ z.window m := uGear.fst ..

abbrev chute : S.uTrim m ⟶ z.window m :=
  S.slotAs m z.i ((r.tip z.i).src z.h)

abbrev glass := pb (z.pane m) (z.chute m)

variable {m} {l : ℕ∞}

abbrev study (k : S.Fits m l) : S.atlas l ⟶ z.window m :=
  S.run k ≫ z.chute m

abbrev optic (k : S.Fits m l) := pb (z.pane m) (z.study k)

lemma study_voyage (k : S.Fits m l) :
    z.study k = z.old k :=
  S.run_slotAs ..

abbrev paintOp (m : ℕ∞)
    [BM (Space R.k)] [Biv (Space R.k)] [Crossing R.p R.k R.n R.E] :
    Op (z.pane m) :=
  (Corr.bare ..).base (uGear.core_isPullback ..)

end Rattle.Hot
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
