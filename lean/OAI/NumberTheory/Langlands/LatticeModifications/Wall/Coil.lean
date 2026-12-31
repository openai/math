module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Over
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Twist
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallScan

/-!
# Projection to twisted bare special fibre
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {A : Ordnance S}
  {l : ℕ} {O P : Layer S} {M : Model (.plain S l) A.T}

namespace Ordnance.Cell.Over

variable {X : A.Cell O} {Y : A.Cell P} (q : X.Over M)

/-- Special-fibre leg (with the source written as the special fibre of the `Farm`
and the target as that of the `Model`). -/
abbrev toBase : Special.Map q.map.layer X.farm.special M.special := q.map.special

section
variable (r : Reed S) (g : O.reed.Map r) (h : l ≤ r.level)

/-- Projection of the special fibre into the twist of the bare model by a reed. -/
def projToTwist : X.farm.special.space ⟶ (M.lug.twist r h).space :=
  pb.lift q.toBase.map (X.farm.special.map ≫ g.f) (by
    rw [Category.assoc,g.focus q.le]
    exact q.toBase.base)

@[reassoc] lemma proj_fst :
    q.projToTwist r g h ≫ M.lug.twistMap h = q.toBase.map := rfl

@[reassoc] lemma proj_snd :
    q.projToTwist r g h ≫ (M.lug.twist r h).map = X.farm.special.map ≫ g.f := rfl

lemma projToTwist_equivariant :
    X.farm.special.act.Equivariant (M.lug.twist r h).act (q.projToTwist r g h) :=
  M.lug.equivariant_twist h q.toBase.equivariant (X.farm.special.equivariant.trans g.eqv)

end

abbrev proj := q.projToTwist O.reed (.refl _) q.le

lemma proj_equivariant :
    X.farm.special.act.Equivariant (M.lug.twist O.reed q.le).act q.proj :=
  q.projToTwist_equivariant _ _ _

variable {r r' : Reed S}

lemma projToTwist_swivel (g : O.reed.Map r) (h : l ≤ r.level) :
    q.proj ≫ M.lug.swivel g q.le h = q.projToTwist _ g h := by
  apply (M.lug.twist_pullback h).hom_ext <;> rfl

lemma projToTwist_trans (a : X.Arrow Y) (h : l ≤ r.level) (h' : l ≤ r'.level)
    (g : O.reed.Map r) (g' : P.reed.Map r') (t : r'.Map r)
    (e : a.farmMap.layer.sp ≫ g.f = g'.f ≫ t.f) :
    a.farmMap.special.map ≫ q.projToTwist _ g h =
      (q.trans a).projToTwist _ g' h' ≫ M.lug.swivel t h' h := by
  apply (M.lug.twist_pullback h).hom_ext
  · rfl
  · rw [Category.assoc,q.proj_snd,← Category.assoc,a.farmMap.special.over,Category.assoc,e]
    rfl

lemma proj_trans (a : X.Arrow Y) :
    a.farmMap.special.map ≫ q.proj =
      (q.trans a).proj ≫ M.lug.swivel a.layer.reed (q.trans a).le q.le :=
  q.projToTwist_trans _ _ _ _ _ _ rfl

end Ordnance.Cell.Over

namespace Reframe.Equivariant

variable {U V W : Space R.k} {u v w : ℕ∞}
  {qu : U ⟶ S.inputs} {qv : V ⟶ S.inputs} {qw : W ⟶ S.inputs}
  {G : Reframe u qu} {H : Reframe v qv} {K : Reframe w qw}

lemma pull_stamp {f : U ⟶ V} {g : V ⟶ W} {k : U ⟶ W}
    (af : G.Equivariant H f) (ag : H.Equivariant K g)
    (ak : G.Equivariant K k) (e : EStamp K.gd) (he : f ≫ g = k) :
    (e.pull ag.map).pull af.map = e.pull ak.map := by
  subst k
  rw [af.gd_trans ag]
  rfl

end Reframe.Equivariant

namespace Drape

open Langlands

variable {r r' : Reed S}

section

variable {T : Trait S} {M' : Model (.plain S l) T} (D : Drape M')

def spiral (r : Reed S) (h : l ≤ r.level) : EStamp (M'.lug.twist r h).gd :=
  D.stamp.pull (M'.lug.twist_equivariant h).map

lemma spiral_pull (t : r'.Map r) (h : l ≤ r.level) (h' : l ≤ r'.level) :
    (D.spiral r h).pull (M'.lug.swivel_equivariant t h' h).map = D.spiral r' h' :=
  Reframe.Equivariant.pull_stamp _ _ _ _ (M'.lug.swivel_twistMap t h' h)

lemma twist_range (h : l ≤ r.level) :
    Set.range (ptMap (D.qHom.twist r h)) = (D.spiral r h).supp := by
  rw [(D.qHom.twist_pullback r h).range_ptMap,spiral,EStamp.pull_supp]
  exact congrArg _ D.range

end

variable (D : Drape M) {X : A.Cell O} (q : X.Over M)

lemma projToTwist_stamp (g : O.reed.Map r) (h : l ≤ r.level) :
    (D.spiral r h).pull (q.projToTwist_equivariant r g h).map =
      (D.total q).pull X.farm.gdSp := by
  rw [D.total_sp]
  exact Reframe.Equivariant.pull_stamp _ _ q.toBase.equivariant _ rfl

lemma proj_stamp :
    (D.spiral O.reed q.le).pull q.proj_equivariant.map = (D.total q).pull X.farm.gdSp :=
  D.projToTwist_stamp q _ _

end Drape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
