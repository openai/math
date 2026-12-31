module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Dock.StaffAct
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Signal

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Profile Mosaic
variable {A B : R.Alg}
  {O : Layer S} {T : Trait S} {M : Model O T} {c : S.Center}
  {u : EStamp M.gd} {x : M.space A} {d : Dock R.p A} {k : ℕ}

private lemma sameAct {l : ℕ∞} {q r : S.inputs A} {a b : S.Actor l A}
    {ha : a.Fits q} {hb : b.Fits r} (x : S.atlas l A) (hq : q = r) (h : a = b) :
    ha.act x = hb.act x := by subst r b; rfl

lemma Sound.act (a : M.gd.arr A)
    {b : S.Actor ⊤ A} (hb : b.Fits (M.input.app a.src)) (h : Actor.lower le_top b = a.actor)
    {y} (hy : Sound M a.src y) :
    Sound M (M.gd.tgt.app a) (hb.act y) := by
  rw [Sound, hb.forget_act, hy]
  change _ = O.base.app (M.map.app (M.act.act _ _ _))
  rw [M.equivariant.act]
  refine Eq.trans ?_ (O.base_lift ..).symm
  exact sameAct _ (M.equivariant.inputs a.src).symm h

lemma key_frequency (solid : T.Solid) (j : S.Panel) :
    d.key (S.tags ⊤ (M.input.app x) j) = d.bar (frequency c M x) := by
  rw [←M.equivariant.inputs x, Shape.tags, Dock.key_tag]
  exact congrArg d.bar ((T.map_eval _ (core.proj R.p A).hom j).trans (solid.eval _ _ _))

lemma post_bat {k l : ℕ∞} (i : R.I) (le : k ≤ l) {q : S.inputs A} {b : S.Actor ⊤ A} (hb : b.Fits q)
    (f : A ⟶ B) (hf : f d.r = 0) :
    Gauge.map (JetRing.of.comp (d.special f.hom.toRingHom hf)) (d.bat i hb).close =
      post i le (Actor.map f (Actor.lower le_top b)) := by
  rw [←Actor.lower_map, post_lower]
  have he : (d.special f.hom.toRingHom hf).comp d.key = (R.unjet B).comp (R.jetMap ⊤ f) := by
    refine RingHom.ext fun x => ?_
    rw [Dock.key, RingHom.comp_apply, RingHom.comp_apply, Dock.special_pay, R.map_unjet]; rfl
  exact congrArg (fun g => Gauge.map (JetRing.of.comp g) (b i).2) he

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
