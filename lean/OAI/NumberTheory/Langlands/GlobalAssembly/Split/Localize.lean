module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Absolute
public import OAI.NumberTheory.Langlands.GlobalAssembly.Spot
public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger.Lift
import OAI.NumberTheory.Langlands.TraceNormProperties

/-!
# Existence of localizations
-/

public section
noncomputable section

open Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open CFT WeilAtlas

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

variable [GlobalFormation] [LocalFormation] [LocalReciprocity]
  {T : Root} (S : Split T K) (a : Spot ℚ)

theorem Split.lift_spot :
    ∃ u : a.W →ₜ* TimeGroup K, a.ledger.Respects (ledger S.family) u := by
  refine Ledger.lift (target S.base) a.coherent (.inl a.full) ?_
  intro F f
  obtain ⟨b,⟨s⟩⟩ := a.extend f.toClosureHom
  obtain ⟨R,c,e,-⟩ := s.relative (f := f)
  refine Ledger.exists_approx (target S.base) R (decompGal f.gal s.over)
    (IdeleClass.single b.v).toMonoidHom (class_single_equivariant f.gal s.over)
    (decompGal_injective ..) (s.proj_eqn (f := f)) ?_ ?_
  · intro x hx
    obtain ⟨y,rfl⟩ := (s.proj_one (f := f) _).mp hx
    rw [e,a.mark f.toArrow s rfl]
    rfl
  rw [c,S.absolute]
  exact (GlobalFormation.loc f.gal s.over).symm

theorem Split.localize {F : Type} [Field F] [NumberField F]
    (i : ClosureHom ℚ F) (v : Place F) (j : ClosureHom F v.Comp)
    (hj : j.base = algebraMap F v.Comp) :
    ∃ l, S.family.IsLoc i v j l := by
  let b : Spot F := ⟨v,j,hj⟩
  obtain ⟨a,⟨s⟩⟩ := b.under i
  obtain ⟨u,h⟩ := S.lift_spot a
  have e (x) : TimeGroup.gal K (u (s.incl x)) = i.galMap (b.gal x) :=
    (h.gal _).trans (s.gal _)
  let l := ContinuousMonoidHom.liftAlong (ZF.subtype K i) (u.comp s.incl)
    (ZF.subtype_isOpenEmbedding K i).isEmbedding (by
      rintro _ ⟨x,rfl⟩
      exact (ZF.mem_range_subtype_iff ..).mpr ⟨_,(e _).symm⟩)
  have el (x) : ZF.subtype K i (l x) = u (s.incl x) := ContinuousMonoidHom.liftAlong_apply ..
  refine ⟨l,hj,fun x => i.injective_galMap i.finite ?_,?_⟩
  · exact (ZF.galMap_gal ..).trans ((congrArg _ (el x)).trans (e x))
  intro N _ _ k A w r hr g cg sq y x hx
  let c : Spot N := ⟨w,r,hr⟩
  let t : Square b c A.f := ⟨g,cg,sq⟩
  let d := A.f.comp i
  let D : MotionArc K d k := ⟨.id N,A.k,A.eq⟩
  have m : inc K (arrow d) (D.map x) = u ((t.comp s).incl y) :=
    calc
      _ = ZF.subtype K i (A.map x) := (D.subtype_map x).trans (A.subtype_map x).symm
      _ = ZF.subtype K i (l (t.incl y)) := congrArg _ hx
      _ = _ := (el _).trans (congrArg u (Square.incl_comp s t y).symm)
  have n : S.family.cl d (D.map x) = S.family.cl k x :=
    (S.base.cl_map D x).trans (IdeleClass.norm_id _)
  calc
    _ = (ledger S.family).mark (arrow d) (inc K (arrow d) (D.map x)) :=
      n.symm.trans (mark S.family (arrow d) _).symm
    _ = c.cl y := by
      rw [m,h.mark trivial,a.mark (arrow d) (t.comp s) rfl]
      exact ((t.comp s).mem _).mpr ⟨_,rfl⟩

end OAI.NumberTheory.Langlands.GlobalAssembly
