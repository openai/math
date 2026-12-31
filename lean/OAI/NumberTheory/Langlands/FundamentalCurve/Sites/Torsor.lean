module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Torsor.TorsorCalc
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Continuous
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue

/-!
# More on continuous torsors

Restriction along site maps; realization of transports; [M] is a sheaf.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}


variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [IsSite D]

namespace Torsor

variable [IsSite E]

/-- Restrict along a site map. -/
def pull (P : Torsor E G) (F : DisplayMap D E) [IsSiteMap F] : Torsor D G where
  presheaf := F.functor.op ⋙ P.presheaf
  isSheaf := F.isSheaf P.isSheaf
  act := P.act
  act_one := P.act_one
  act_mul := P.act_mul
  natural f p g := by
    have := P.natural (F.map f) p g
    rw [locMap_map] at this
    exact this
  regular := P.regular
  inhabit _ := (P.inhabit _).comap F

variable {P Q : Torsor E G} (F : DisplayMap D E) [IsSiteMap F]

theorem pull_coord (p q : (P.pull F).obj X) :
    (P.pull F).coord p q = P.coord p q :=
  (P.act_eq_iff ..).mp ((P.pull F).act_coord ..)

/-- Restrict a frame. -/
def Frame.pull {T : TransLaw E G} (p : P.Frame T) :
    (P.pull F).Frame (T.pull F) where
  val X := p.val (F.obj X)
  natural f := p.natural (F.map f)

/-- Restrict a morphism. -/
def Hom.pull (a : P.Hom Q) : (P.pull F).Hom (Q.pull F) where
  app := a.app
  natural f := a.natural (F.map f)
  eqvt := a.eqvt

end Torsor

namespace TransLaw

variable {M : Type} [TopologicalSpace M] (T : TransLaw D G)

theorem isSheaf_assoc (A : ActOn G M) :
    Presheaf.IsSheaf D.J (T.assoc A) := by
  rw [isSheaf_iff_basic]
  intro X c s hs
  change ∀ i, ULift C((c.Y i).base.space, M) at s
  let r (i) : C((c.Y i).base.space, M) :=
    ⟨fun x => A.ap (T.trans (c.f i) x)⁻¹ ((s i).down x),
      A.continuous.comp ((T.trans _).continuous.inv.prodMk (s i).down.continuous)⟩
  have pull (i) (Y : D.Test) (p : Y ⟶ c.Y i) (y) :
      r i (spaceMap (baseMap p) y) =
        A.ap (T.trans (p ≫ c.f i) y)⁻¹ (T.twist A p (s i).down y) := by
    rw [trans_comp, mul_inv_rev, A.ap_mul, twist_apply, A.inv_ap_ap]
    rfl
  obtain ⟨t, ht, hu⟩ := c.glue_space r (by
    intro i j Y p q e y
    have ee : T.twist A p (s i).down = T.twist A q (s j).down :=
      congrArg ULift.down (hs i j _ _ _ e)
    rw [pull, pull, e, ee])
  change ∀ i x, t (locMap (c.f i) x) = A.ap _ _ at ht
  refine ⟨⟨t⟩, fun i => ULift.ext _ _ (ContinuousMap.ext fun x => ?_), ?_⟩
  · change T.twist A (c.f i) t x = _
    rw [twist_apply, ht, A.ap_inv_ap]
  · rintro ⟨u⟩ h
    refine ULift.ext _ _ (hu _ fun i x => ?_)
    have e : T.twist A (c.f i) u = (s i).down := congrArg ULift.down (h i)
    change u _ = A.ap _ ((s i).down x)
    rw [← e, twist_apply, A.inv_ap_ap]
    rfl

/-- Realize transport by the standard torsor (associated to left multiplication). -/
def torsor : Torsor D G where
  presheaf := T.assoc (.left G)
  isSheaf := T.isSheaf_assoc _
  act p g := ⟨p.down * g⟩
  act_one _ := ULift.ext _ _ (mul_one _)
  act_mul _ _ _ := ULift.ext _ _ (mul_assoc _ _ _).symm
  natural _ _ _ := ULift.ext _ _ (ContinuousMap.ext fun _ => (mul_assoc _ _ _).symm)
  regular p :=
    ⟨fun _ _ h => mul_left_cancel (congrArg ULift.down h),
     fun q => ⟨p.down⁻¹ * q.down, ULift.ext _ _ (mul_inv_cancel_left ..)⟩⟩
  inhabit _ := Locally.all fun _ _ => ⟨⟨1⟩⟩

/-- Canonical frame of the standard torsor. -/
def frame : T.torsor.Frame T where
  val _ := ⟨1⟩
  natural _ := ULift.ext _ _ (ContinuousMap.ext fun _ => mul_one _ |>.trans (one_mul _).symm)

end TransLaw

theorem isSheaf_bracket (D : Display k) [IsSite D] (M : Type) [TopologicalSpace M] :
    Presheaf.IsSheaf D.J (bracket D M) :=
  (TransLaw.trivial D Unit).isSheaf_assoc (.trivial _ _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
