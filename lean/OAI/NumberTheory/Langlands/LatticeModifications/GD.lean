module

public import OAI.NumberTheory.Langlands.AG.GD.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.Compose
import OAI.NumberTheory.Langlands.LatticeModifications.ComposeLaws

/-! # The isomorphism-jet groupoid -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

namespace isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {l m : ℕ∞} {A : CommAlgCat.{0} k}
  (x y z : isoJet p k n E l A) (L : latSpace p k n E A)

lemma src_reverse_app :
    (src ..).app ((reverse ..).app x) = (tgt ..).app x :=
  congrArg (·.app x) reverse_src

lemma src_lower_app (h : m ≤ l) :
    (src ..).app ((lower h).app x) = (src ..).app x :=
  congrArg (·.app x) (lower_src _)

lemma tgt_reverse_app :
    (tgt ..).app ((reverse ..).app x) = (src ..).app x :=
  congrArg (·.app x) reverse_tgt

lemma tgt_lower_app (h : m ≤ l) :
    (tgt ..).app ((lower h).app x) = (tgt ..).app x :=
  congrArg (·.app x) (lower_tgt _)

variable [Finite E]

lemma src_refl_app :
    (src ..).app ((refl p k n E l).app L) = L :=
  congrArg (·.app L) refl_src

lemma src_follow (e) : (src ..).app (follow x y e) = (src ..).app x :=
  congrArg (·.app ⟨(x,y),e⟩) joint_src

lemma tgt_refl_app :
    (tgt ..).app ((refl p k n E l).app L) = L :=
  congrArg (·.app L) refl_tgt

lemma tgt_follow (e) : (tgt ..).app (follow x y e) = (tgt ..).app y :=
  congrArg (·.app ⟨(x,y),e⟩) joint_tgt

omit [Finite E] in
private lemma link (e : (tgt ..).app x = (src ..).app y) :
    ofPoint x ≫ tgt .. = ofPoint y ≫ src .. := by rw [ofPoint_comp, ofPoint_comp, e]

set_option backward.isDefEq.respectTransparency.types false in
lemma follow_refl (e) : follow x ((refl ..).app L) e = x := by
  have h : ofPoint x ≫ tgt .. = (ofPoint L ≫ refl p k n E l) ≫ src .. := by
    rw [ofPoint_comp, ofPoint_comp, ofPoint_comp, e]
  simpa [-comp_refl] using congrArg (·.app (𝟙 A)) (comp_refl (ofPoint x) (ofPoint L) h)

set_option backward.isDefEq.respectTransparency.types false in
lemma refl_follow (e) : follow ((refl ..).app L) x e = x := by
  have h : (ofPoint L ≫ refl p k n E l) ≫ tgt .. = ofPoint x ≫ src .. := by
    rw [ofPoint_comp, ofPoint_comp, ofPoint_comp, e]
  simpa [-refl_comp] using congrArg (·.app (𝟙 A)) (refl_comp (ofPoint x) (ofPoint L) h)

set_option backward.isDefEq.respectTransparency.types false in
lemma follow_reverse (e) : follow x ((reverse ..).app x) e =
    (refl ..).app ((src ..).app x) := by
  simpa using congrArg (·.app (𝟙 A)) (comp_reverse (ofPoint x))

set_option backward.isDefEq.respectTransparency.types false in
lemma reverse_follow (e) : follow ((reverse ..).app x) x e =
    (refl ..).app ((tgt ..).app x) := by
  simpa using congrArg (·.app (𝟙 A)) (reverse_comp (ofPoint x))

set_option backward.isDefEq.respectTransparency.types false in
lemma assoc_follow (e : (tgt ..).app x = (src ..).app y)
    (e' : (tgt ..).app y = (src ..).app z) :
    follow (follow x y e) z (by rw [tgt_follow, e']) =
    follow x (follow y z e') (by rw [src_follow, e]) := by
  simpa using congrArg (·.app (𝟙 A)) (assoc (ofPoint x) (ofPoint y) (ofPoint z)
    (link _ _ e) (link _ _ e'))

set_option backward.isDefEq.respectTransparency.types false in
lemma lower_follow (e) (h : m ≤ l) :
    (lower h).app (follow x y e) =
    follow ((lower h).app x) ((lower h).app y)
      (by rw [tgt_lower_app, src_lower_app, e]) := by
  simpa using congrArg (·.app (𝟙 A)) (comp_lower (ofPoint x) (ofPoint y)
    (link _ _ e) h)


variable (p k n E l) in
def gd : GD (latSpace p k n E) where
  arr := isoJet p k n E l
  src := src ..
  tgt := tgt ..
  id := refl ..
  inv := reverse ..
  comp := follow
  map_comp := map_follow
  src_id _ := src_refl_app _
  tgt_id _ := tgt_refl_app _
  src_inv := src_reverse_app
  tgt_inv := tgt_reverse_app
  src_comp _ _ _ := src_follow _ _ _
  tgt_comp _ _ _ := tgt_follow _ _ _
  id_comp _ _ := refl_follow _ _
  comp_id _ _ := follow_refl _ _
  comp_inv _ _ := follow_reverse _ _
  inv_comp _ _ := reverse_follow _ _
  assoc _ _ _ i j := assoc_follow _ _ _ i ((tgt_follow _ _ i).symm.trans j)

def lowerMap (h : m ≤ l) :
    (gd p k n E l).Map (gd p k n E m) (𝟙 _) where
  arr := lower h
  src _ := src_lower_app _ _
  tgt _ := tgt_lower_app _ _
  comp _ _ _ := lower_follow _ _ _ _

end isoJet
end OAI.NumberTheory.Langlands.LatticeModifications
