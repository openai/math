module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Pennon
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Outside
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Model maps and the space of deployed arrows

Allows change of parameter by a root power and change of tags,
when there is universal offset alignment. Since the arrow space
is reduced with dense generic fiber, equivariance to layer implies
equivariance. This works even before restricting to perfect tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model

open _root_.CategoryTheory AG Space Shape

variable {R : Roster} {S : Shape R} {O P : Layer S} {T T' : Trait S}
  {M : Model O T} {X : Model P T'} {N N' : Precision S}
  {A : R.Alg}

namespace Stream
variable (M N)

def adjusted : M.space ×ₛ S.inputs ⟶ S.inputs where
  app x := T.adjust N (M.flexBase.app x.1) x.2
  naturality f x := by
    erw [Trait.map_adjust,← M.flexBase.naturality]; rfl

abbrev arrows := Reframe.arrows O.level (adjusted M N)

def start : arrows M N ⟶ M.space where
  app x := x.src.1
  naturality _ _ := rfl

def error : arrows M N ⟶ S.inputs where
  app x := x.src.2
  naturality _ _ := rfl

def finish {M : Model O T} {N} (s : M.FlexLift N) : arrows M N ⟶ M.space where
  app x := s.lift x.src.1 x.src.2 _ x.fits
  naturality _ _ := (s.natural ..).symm

variable {M N}

lemma edge (s : M.FlexLift N) (x : arrows M N A) :
    s.Edge ((error M N).app x) x.actor ((start M N).app x) ((finish s).app x) := ⟨_,rfl⟩

lemma deep [LandAPI S] [ChartedAPI R.k] (v : M.Valid) :
    Reduced (arrows M N) ∧ Dense (ptMap (start M N) ⁻¹' M.generic) := by
  let p : Reframe O.level (adjusted M N) :=
    ⟨fun _ x _ => x, fun _ _ _ => rfl, fun _ _ _ _ => rfl,
      fun _ => rfl, fun _ _ _ _ _ => rfl⟩
  obtain ⟨c,g,-⟩ := LandAPI.wind (S := S) v.charted
  obtain ⟨d,h⟩ := (LandAPI.fresh p).arr c
  refine ⟨d.reduced,v.dense.preimage ?_⟩
  change IsOpenMap (ptMap (p.gd.src ≫ prod.fst))
  rw [funext (ptMap_comp _ _)]
  exact g.comp h

end Stream

namespace Map

variable (u : M.Map X)

lemma travel (x : M.space A) :
    X.flexBase.app (u.map.app x) = (show R.Coord A from M.flexBase.app x) ^ (u.layer.e : ℕ) := by
  change P.t.app ((u.map ≫ X.map).app x) = _
  rw [u.over,comp_app,u.layer.t]
  rfl

lemma far : M.param.Away X.param u.map := by
  intro A x h
  change IsUnit ((core.proj R.p A).hom (X.flexBase.app (u.map.app x)))
  rw [travel,map_pow]
  exact h.pow _

open _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.Stream

/-- Natural alignment, given on the space of arrows. -/
structure Pairing (u : M.Map X) (N N' : Precision S) where
  second : arrows M N ⟶ S.inputs
  agrees {A : _} (x : arrows M N A) :
    T.adjust N (M.flexBase.app x.src.1) x.src.2 =
      T'.adjust N' (X.flexBase.app (u.map.app x.src.1)) (second.app x)

namespace Pairing

variable {u} (p : u.Pairing N N') (s : M.FlexLift N) (r : X.FlexLift N')

lemma fitted (x : arrows M N A) :
    (Actor.lower u.layer.le x.actor).Fits
      (T'.adjust N' (X.flexBase.app (u.map.app x.src.1)) (p.second.app x)) := by
  rw [← p.agrees]; exact x.fits.lower _

private lemma congrue {x y z t e d h k} (a : x = y) (b : z = t) (c : e = d) :
    r.lift (A := A) x e z h = r.lift y d t k := by subst y t d; rfl

def lift : arrows M N ⟶ X.space where
  app x := r.lift _ _ _ (p.fitted x)
  naturality f _ := by
    rw [r.natural]
    exact congrue _ (u.map.naturality ..) (Actor.lower_map ..) (p.second.naturality ..)

lemma over :
    ((finish s ≫ u.map) ≫ X.map) = (p.lift r ≫ X.map) := by
  ext A x
  have eq (y : M.space A) : X.map.app (u.map.app y) = u.layer.map.app (M.map.app y) :=
    congrArg (fun g => g.app y) u.over
  rw [comp_app,comp_app,comp_app,eq]
  change u.layer.map.app (M.map.app (s.lift _ _ _ x.fits)) = X.map.app (r.lift _ _ _ (p.fitted x))
  erw [s.over,u.layer.lift,r.over]
  exact P.lift_congr (p.agrees _) rfl (eq _).symm

private lemma pointEq {Z : Space R.k} {a b : Z ⟶ X.space}
    (w : X.Valid) (eq : a ≫ X.map = b ≫ X.map) (d : Reduced Z)
    (h : Dense (ptMap a ⁻¹' X.generic)) : a = b := by
  let c := pb.lift a b eq
  have hd : Dense (ptMap c ⁻¹' Set.range (ptMap (Space.diagonal X.map))) := by
    refine h.mono ?_
    intro t
    induction t using Pt.inductionField with
    | point K x =>
      intro hx
      have e : a.app x = b.app x := w.iso.unique_app
        (fun q => by rw [Subsingleton.elim q ⊥]; exact hx)
        (congrArg (fun g => g.app x) eq)
      exact ⟨point (a.app x) ⊥,congrArg (point · ⊥) (Subtype.ext (Prod.ext rfl e))⟩
  obtain ⟨f,hf⟩ := w.proper.separated.diagonal.exists_lift_of_dense d c hd
  change c ≫ pb.fst .. = c ≫ pb.snd ..
  rw [← hf]; rfl

lemma field_generic {K : Type} [Field K] [Algebra R.k K] (x : X.space (.of R.k K)) :
    point x ⊥ ∈ X.generic ↔ IsUnit (X.param.val x) := by
  rw [generic_eq,Set.mem_compl_iff,QC.Sec.zeroSet_field]
  exact (isUnit_iff_ne_zero (G₀ := K)).symm

lemma jumps [LandAPI S] [ChartedAPI R.k] (v : M.Valid) (w : X.Valid)
    (x : arrows M N A) :
    r.Edge (p.second.app x) (Actor.lower u.layer.le x.actor)
      (u.map.app ((start M N).app x)) (u.map.app ((finish s).app x)) := by
  have e : (finish s ≫ u.map) = p.lift r := by
    refine pointEq w (p.over ..) (deep v).1 ((deep (N := N) v).2.mono ?_)
    intro t
    induction t using Pt.inductionField with
    | point K y =>
      rw [Set.mem_preimage, Set.mem_preimage, ptMap_point, ptMap_point, comp_app,
        field_generic, field_generic]
      exact fun h => u.far _ (by rwa [(edge s y).val])
  exact ⟨p.fitted x,congrArg (fun g => g.app x) e.symm⟩

end Pairing
end Map

namespace FlexLift

lemma equivariant_any {X : Model P T} [LandAPI S] [ChartedAPI R.k]
    (s : M.FlexLift N) (r : X.FlexLift N) (u : M.Map X)
    (v : M.Valid) (vx : X.Valid)
    (hu : u.layer.e = 1) (x : M.space A) (e a h) :
    u.map.app (s.lift x e a h) =
      r.lift (u.map.app x) e (Actor.lower u.layer.le a) (by rw [ht u hu]; exact h.lower _) :=
  let p : u.Pairing N N := ⟨Stream.error M N, fun _ => by rw [ht u hu]; rfl⟩
  (p.jumps s r v vx ⟨(x,e),a,h⟩).ends.symm

end FlexLift
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model
