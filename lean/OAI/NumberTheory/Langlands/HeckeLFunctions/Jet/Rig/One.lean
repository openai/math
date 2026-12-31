module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Cast
public import OAI.NumberTheory.Langlands.LevelRegular
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig.Optic
import OAI.NumberTheory.Langlands.ResolutionLift
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedRecognition
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProductBasic
import OAI.NumberTheory.Langlands.AF.Faithful.AFFullSub
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.NeutralSat

/-!
# Geometry on a single axis
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]

variable [T.ProductLaws] [HorizontalAPI] [B.Valid] [T.Valid]
  (D : Rig A)

abbrev starAxis : Unit := ()

local notation "P" => tint (apex T)

/-- Lens at the unary paint booth. -/
def eye := (T.axis starAxis).comp ((slit T).inv (slit_full T))

omit [Serre.Available] [T.ProductLaws] [B.Valid] [T.Valid] in
theorem eye_slit {X} (p : T.unary.pred X) : eye (slit T p) = T.axis starAxis p :=
  congrArg _ ((slit T).inv_app _ p)

omit [Serre.Available] in
theorem tint_hue {X} (p : (booth (apex T)).Cut X) :
    (P).hue p = T.d starAxis (eye p) := by
  obtain ⟨p,rfl⟩ := slit_full T p
  rw [eye_slit, T.d_axis]
  exact ((apex T).horiz_good false).toValid.d_eq p

omit [T.ProductLaws] [HorizontalAPI] [B.Valid] [T.Valid] in
theorem full {I : Type} [Finite I] (x : I) : (D.scene x).emb.Surjective :=
  (Screen.shows_full _).mp (D.ok x).shows

local notation "Z" => D.scene starAxis

/-- Lift paint to the scene at the single axis.
To see capacity is preserved, compose with the strong functor into
an active realization. This composite coincides up to iso with a
composite of strong maps through base arithmetic. -/
theorem one [BasedLifts] [BasedUniqueAPI] (h : SurfaceTheorem T) :
    ∃ a : D.Aim starAxis P, a.lens = eye := by
  have g := (apex T).horiz_good false
  obtain ⟨m,c⟩ : ∃ m : BasedMap (P).F (Z).F, ∀ ⦃X⦄ (p : (booth (apex T)).Cut X),
      (Z).see (m.cut p) = eye p := by
    let i : ((apex T).H.wireOver (P).F).Emb ((Z).R.wireOver (Z).F) :=
      ((Z).emb.inv (D.full _)).comp eye
    have z {X} (p : (booth (apex T)).Cut X) : (Z).see (i p) = eye p :=
      (Z).emb.app_inv (D.full _) _
    obtain ⟨m,c⟩ := (BasedLifts.api false).map _ _ i g.generates (by simp)
      (fun _ p _ => ((D.ok _).degree _).trans
        ((congrArg _ (z p)).trans (tint_hue p).symm))
    exact ⟨m, fun _ p => (congrArg _ (c p)).trans (z p)⟩

  have whole : (eye (T := T)).Surjective := by
    intro X p
    obtain ⟨q,rfl⟩ := T.axis_surjective starAxis p
    exact ⟨slit T q, eye_slit q⟩
  refine ⟨⟨m, ?_, eye, whole, @c, tint_hue⟩,rfl⟩
  obtain ⟨e,d,_,_⟩ := h.2 starAxis
  obtain ⟨v,w⟩ := (D.good.scene starAxis .full .loss).witness d
  let b : BasedMap B.R.nInclT e.F := e.m.based (.refl _)
  let r := ((apex T).horiz false).realize
  obtain ⟨i⟩ : Nonempty ((m.seq v).toBasedTMap.Iso (r.seq b).toBasedTMap) := by
    apply (BasedTMap.nonempty_iso_iff _ _ g.generates (by simp) (by simp)).mpr
    intro X p
    obtain ⟨p,rfl⟩ := slit_full T p
    refine (m.toBasedAddMap.seq_cut v.toBasedAddMap _).trans (.trans ?_
      (r.toBasedAddMap.seq_cut b.toBasedAddMap _).symm)
    rw [w.cut, c, eye_slit, e.axis]
    erw [g.realize_cut p]
    change _ = (e.R.gen.map (aid (e.F X))).push (e.m.g.sub p.val)
    rw [AF.map_aid, Mor.aid_push]
  intro t X
  have := g.coherent
  have := (D.ok starAxis).coherent
  erw [← cap_strong w.strong, ← cap_strong (R' := B.R) g.strong, ← cap_strong e.strong t (r.c X)]
  exact e.R.capacity_iso _ (i.c.app X)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
open scoped Ac

private theorem equiv {C D : Ac} [Abel C] [Abel D] (F : AF C D) (d : F.SubquotDense)
    (ex : F.Exact) (ff : F.Faithful) (sub : ∀ X, Function.Surjective (F.sub (X := X))) :
    F.IsEquiv := by
  refine ⟨ff.full_of_sub_surjective sub, ff, fun Y => ?_⟩
  obtain ⟨X,Z,i,p,m,e⟩ := d Y
  obtain ⟨U,h⟩ := sub X i.range
  let f := (ex.map_monic U.incl_monic).iso m h
  have epi := f.hom_epic.seq e
  obtain ⟨V,h⟩ := sub U.obj (f.hom ≫ₐ p).ker
  refine ⟨V.quot, ⟨(ex.map_epic V.proj_epic).iso epi ?_⟩⟩
  rwa [← ex.sub_ker, V.ker_proj]


open scoped Ac
open ArithmeticIntersections Arith FundamentalCurve Vertical Tower
variable [Serre.Available.{0}]
  {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas} [A.Valid]

variable [T.ProductLaws] (D : Rig A)
local notation "Z" => D.scene starAxis

omit [Serre.Available] [T.ProductLaws] in
private theorem image_clear {X} (p : T.unary.pred X)
    (h : (B.R.ofN X).Clear p.val) :
    ∃ (Y : B.R.N) (f : Mor Y X), p = T.unary.map f ⊤ := by
  let Y := (h.sat_neutral (B.R.neutral_ofN X)).inN
  let f : Mor Y X := ((B.R.ofN X).sat p.val).incl
  refine ⟨Y, f, (T.D.sub.incl.injective) ?_⟩
  change p.val = ((B.R.ofN Y).map (B.R.ofN X) _).push ⊤
  erw [Mor.push_top, ← Bundle.fiber_range, Sb.range_incl, h.asRat.fiber_sat]

theorem wires : (Z).seat.wire.IsEquiv := by
  have g := D.ok starAxis
  refine equiv _ g.seat.dense g.scales.exact g.scales.faithful_one (fun X b => ?_)
  obtain ⟨p,h⟩ := T.axis_surjective starAxis (D.horizon _ b)
  have c := T.d_eq_zero.mpr (D.constant b)
  rw [← h, T.d_axis] at c
  obtain ⟨Y,f,rfl⟩ := image_clear p c
  refine ⟨f.range, ?_⟩
  rw [g.scales.exact.sub_range, ← Mor.push_top]
  apply (D.horizon starAxis).injective
  change D.horizon _ ((Z).seat.wire.wireSys.map f ⊤) = _
  rw [← h, (D.horizon starAxis).app_map, (T.axis starAxis).app_map,
    (D.horizon starAxis).app_top, (T.axis starAxis).app_top]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Rig
