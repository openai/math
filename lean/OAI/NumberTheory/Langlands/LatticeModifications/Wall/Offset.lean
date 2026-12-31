module
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Refine
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flex
import OAI.NumberTheory.Langlands.AG.PointEq
import OAI.NumberTheory.Langlands.AG.SpaceResidue
import OAI.NumberTheory.Langlands.AG.IntegralChart
import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Offset action
On models allowing perturbation of the exterior tags, frame changes with
the perturbed parameters still act. We record the action law on perfect
tests. On the special fibre the action is unchanged (`FlexLift.special`).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Shape
variable {R : Roster} {S : Shape R} {O P : Layer S} {T : Trait S}
  {M : Model O T} {X : Model P T} {N : Precision S}

set_option backward.isDefEq.respectTransparency.types false in
public lemma offset_ext {A : R.Alg} [IsReduced A] (h : M.Valid)
    {x y : M.space A} (eq : M.map.app x = M.map.app y)
    (sp : ∀ {B : R.Alg} (f : A ⟶ B), R.line.map f (M.flexBase.app x) = (0 : R.Coord B) →
      M.space.map f x = M.space.map f y) : x = y := by
  let z : pb M.map M.map A := ⟨(x,y),eq⟩
  let d := Space.diagonal M.map
  have hit {B : R.Alg} (f : A ⟶ B) (q : PrimeSpectrum B)
      (e : M.space.map f x = M.space.map f y) :
      ptMap (ofPoint z) (point f q) ∈ Set.range (ptMap d) :=
    ⟨point _ q, congrArg (point · q) (Subtype.ext (Prod.ext rfl e))⟩
  have s : Set.range (ptMap (ofPoint z)) ⊆ Set.range (ptMap d) := by
    rintro _ ⟨p,rfl⟩
    induction p using Pt.inductionField with
    | point K f =>
      by_cases hv : point (R.line.map f (M.flexBase.app x)) ⊥ ∈ R.generic
      · refine hit _ _ (h.iso.unique_app ?_ (by rw [M.map.naturality, M.map.naturality,eq]))
        intro p
        rwa [Subsingleton.elim p ⊥, Layer.generic, Set.mem_preimage, ptMap_point,
          ← comp_app, Hom.naturality]
      rw [Ground.generic,Set.notMem_compl_iff] at hv
      obtain ⟨⟨C,t,q⟩,e⟩ := hv
      obtain ⟨D,a,b,r,hr,-,ht⟩ := (point_eq_iff ..).mp e.symm
      rw [← hr, ← point_map]
      exact hit (f ≫ a) _ (sp _ (by rw [map_comp,ht]; exact map_zero (core.map _ b).hom))
  obtain ⟨g,he⟩ := h.proper.separated.diagonal.exists_lift (reduced_spec A) _ s
  have e : d.app (g.app (𝟙 A)) = z := by rw [← comp_app,he,ofPoint_id]
  exact (congrArg (·.val.1) e).symm.trans (congrArg (·.val.2) e)

namespace Model.FlexLift

variable {A : R.Alg} (s : M.FlexLift N) (x : M.space A) (e : S.inputs A)

public lemma t (a h) :
    M.flexBase.app (s.lift x e a h) = M.flexBase.app x := by
  simp [flexBase,s.over]

omit s in
private lemma sp_fits {a : S.Actor O.level A}
    (ha : a.Fits (T.adjust N (M.flexBase.app x) e))
    {B} (f : A ⟶ B) (hs : M.flexBase.app (M.space.map f x) = (0 : R.Coord B)) :
    (Actor.map f a).Fits (M.input.app (M.space.map f x)) := by
  have h := ha.map f
  erw [Trait.map_adjust,← M.flexBase.naturality,hs,Trait.adjust_at_zero] at h
  rwa [M.input_eq,hs,Trait.input_zero]

variable [IsReduced A]

set_option backward.isDefEq.respectTransparency.types false in
public lemma one (v : M.Valid) :
    s.lift x e 1 (Actor.fits_one _) = x := by
  refine offset_ext v (by simp [s.over]) ?_
  intro B f hs
  rw [t, ← M.flexBase.naturality] at hs
  rw [s.natural,s.special _ _ _ _ hs]
  simp

public lemma mul (v : M.Valid) (a b : S.Actor O.level A)
    (ha : a.Fits (T.adjust N (M.flexBase.app x) e)) (hb : b.Fits (T.adjust N (M.flexBase.app x) e)) :
    s.lift x e (a*b) (ha.mul hb) = s.lift (s.lift x e b hb) e a (by rwa [t]) := by
  apply offset_ext v
  · erw [s.over,s.over,O.lift_mul _ _ _ _ ha hb]
    exact O.lift_congr (by rw [t]) rfl (s.over ..).symm
  intro B f hs
  rw [t, ← M.flexBase.naturality] at hs
  rw [s.natural,s.natural,s.special _ _ _ _ hs]
  rw [s.special _ _ _ _ (by rw [M.flexBase.naturality,t,← M.flexBase.naturality,hs])]
  have e' := (s.natural f _ _ _ hb).trans (s.special _ _ _ _ hs)
  have ea := M.act.act_mul _ _ _ (sp_fits _ _ ha f hs) (sp_fits _ _ hb f hs)
  exact (M.act.act_congr (map_mul ..) rfl).trans (ea.trans (M.act.act_congr rfl e'.symm))


set_option backward.isDefEq.respectTransparency.types false in
omit [IsReduced A] in
public lemma ht (u : M.Map X) (hu : u.layer.e = 1) {B} (y : M.space B) : X.flexBase.app (u.map.app y) = M.flexBase.app y := by
  rw [flexBase,comp_app, ← comp_app u.map, u.over,comp_app,u.layer.t,hu,Ground.ram_one]; rfl

public lemma equivariant (r : X.FlexLift N) (v : X.Valid)
    (u : M.Map X) (hu : u.layer.e = 1) (eq : M.act.Equivariant X.act u.map)
    (a h) :
    u.map.app (s.lift x e a h) =
      r.lift (u.map.app x) e (Actor.lower u.layer.le a) (by rw [ht u hu]; exact h.lower _) := by

  apply offset_ext v
  · erw [r.over, ← comp_app u.map,u.over,comp_app,s.over,u.layer.lift]
    exact P.lift_congr (by rw [ht u hu]) rfl (by rw [← comp_app u.map,u.over,comp_app])
  intro B f hs
  rw [ht u hu,t,← M.flexBase.naturality] at hs
  rw [← u.map.naturality,s.natural,r.natural,s.special _ _ _ _ hs]
  rw [r.special _ _ _ _ (by rw [← u.map.naturality,ht u hu,hs])]
  rw [eq.action]
  exact X.act.act_congr (Actor.lower_map ..) (u.map.naturality ..)

end Model.FlexLift
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
