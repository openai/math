module

public import OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology.EtaleKunneth
public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.Cospecialization.LerayHirsch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.LocalSurj
import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Smooth
public import OAI.NumberTheory.Transcendence.Deep.Et.LocalSpec
import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent
import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion
import OAI.NumberTheory.Transcendence.Geo.Topos.Cohomology
import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology

open AlgebraicGeometry CategoryTheory
open Function (Bijective)

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

namespace SchemeKU

variable {X Y Z S : Scheme.{0}}
variable {ℓ : ℕ}

/-! ### Universal surjectivity -/

structure Uni (ℓ : ℕ) (f : X ⟶ S) : Prop where
  surj : ∀ {T W : Scheme.{0}} {g : T ⟶ S} [QuasiCompact g] [QuasiSeparated g]
    {p : W ⟶ X} {q : W ⟶ T}, IsPullback p q f g →
    ∀ i, Function.Surjective ((Et.pull (ZMod ℓ) q).H i)

lemma Uni.comp {f : X ⟶ Y} {g : Y ⟶ S}
    (hf : Uni ℓ f) (hg : Uni ℓ g) : Uni ℓ (f ≫ g) := by
  constructor
  intro T W h _ _ p q sq i
  have pb := IsPullback.of_hasPullback g h
  obtain ⟨r,e,e'⟩ := pb.exists_lift (p ≫ f) q (by rw [Category.assoc, sq.w])
  have sm := IsPullback.of_bot (by rw [e']; exact sq) e.symm pb
  rw [← e', Et.pull_comp, Cx.Hom.comp_H]
  exact (hf.surj sm i).comp (hg.surj pb i)

lemma Uni.iso (f : X ⟶ S) [IsIso f] : Uni ℓ f := by
  constructor
  intro T W g _ _ p q sq i x
  have := sq.isIso_snd_of_isIso
  refine ⟨(Et.pull _ (inv q)).H i x, ?_⟩
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← Et.pull_comp,
      IsIso.hom_inv_id, Et.pull_id, Cx.Hom.id_H]
  rfl

lemma Uni.cancel {f : X ⟶ Y} {g : Y ⟶ S} [IsIso f]
    (h : Uni ℓ (f ≫ g)) : Uni ℓ g := by
  simpa only [IsIso.inv_hom_id_assoc] using (Uni.iso (inv f)).comp h

/-! ### Projective line -/

open AlgebraicGeometry.ProjectiveLine

variable [Fact ℓ.Prime] [EtLineLocalSurj]

lemma line_base (z : KummerRoot.On ℓ S)
    (x : X ⟶ ProjectiveLine S) [StrictUniqueLift x] {p : X}
    (hp : IsStrictCenter p) (hs : IsStrictCenter ((x ≫ π S) p)) :
    Uni ℓ (x ≫ π S) := by
  obtain ⟨j,hj⟩ := exists_mem_chart (x p)
  have hx : Lands x j := fun a _ => (hp.specializes a).mem_open
    (x ⁻¹ᵁ chart S j).isOpen hj
  constructor
  intro T W g _ _ a b sq i
  have pb := isPullback_map g
  obtain ⟨r,e,e'⟩ := pb.exists_lift (a ≫ x) b (by rw [Category.assoc, sq.w])
  have sm := IsPullback.of_bot (by rw [e']; exact sq) e.symm pb
  rw [← e']
  exact EtLineLocalSurj.surj z hx hp hs sm.flip i

lemma line (z : KummerRoot.On ℓ S) (p : (ProjectiveLine S).GeomPt) :
    Uni ℓ (p.mapLoc (π S)) := by
  let q := p.push (π S)
  have pb := isPullback_map q.locMap
  obtain ⟨x,hx,e⟩ := pb.exists_lift _ _ (p.mapLoc_locMap (π S)).symm
  have := StrictUniqueLift.base_change pb.flip
  have : StrictUniqueLift (x ≫ map q.locMap) := by rw [hx]; infer_instance
  have := StrictUniqueLift.of_comp x (map q.locMap)
  rw [← e]
  refine line_base (z.pull q.locMap) x p.strict_loc ?_
  rw [e, ← OverPoint.center_push, p.push_mapLoc]
  exact q.strict_loc

/-! ### Smooth by dimension induction -/

omit [Fact ℓ.Prime] [EtLineLocalSurj] in
lemma shrink {f : X ⟶ S} {p : X.GeomPt}
    (U : X.Opens) (hp : p.center ∈ U)
    (hu : ∀ q : U.toScheme.GeomPt, U.ι q.center = p.center →
      Uni ℓ (q.mapLoc (U.ι ≫ f))) :
    Uni ℓ (p.mapLoc f) := by
  obtain ⟨t⟩ := (p.nonempty_lift_iff U.ι).mpr (by rw [U.range_ι]; exact hp)
  rw [← t.push_up]
  apply Uni.cancel (f := t.up.mapLoc U.ι)
  have e := hu t.up t.apply_center_up
  rw [OverPoint.mapLoc_comp] at e
  exact e

lemma smooth (z : KummerRoot.On ℓ S) (f : X ⟶ S) [Smooth f]
    (p : X.GeomPt) : Uni ℓ (p.mapLoc f) := by
  induction e : f.rdim p.center generalizing X S with
  | zero =>
    obtain ⟨U,hp,_⟩ := ((f.smoothAt p.center).etaleAt e).nhds
    exact shrink U hp fun _ _ => Uni.iso _
  | succ n ih =>
    obtain ⟨_,h⟩ := (f.smoothAt p.center).exists_chart
    obtain ⟨U,hp,a,_,w,-⟩ :=
      (h.coord.restrict (e := fun _ : Unit => ⟨0, by omega⟩)
        (fun _ _ _ => rfl)).exists_affineSpace
    refine shrink U hp fun q hq => ?_
    have v : U.ι ≫ f = (a ≫ ofAffine S 0) ≫ π S := by
      rw [Category.assoc, ofAffine_π, w]
    rw [v, OverPoint.mapLoc_comp]
    refine (ih (z.pull (π S)) (a ≫ ofAffine S 0) q ?_).comp (line z _)
    rw [Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale (ofAffine S 0), add_zero]
    have d : (a ≫ 𝔸(Unit; S) ↘ S).rdim q.center = n+1 := by
      rw [w, Scheme.Hom.rdim_comp, Scheme.Hom.rdim_of_etale, zero_add, hq]
      exact e
    rw [Scheme.Hom.rdim_comp, AffineSpace.rdim, show Nat.card Unit = 1 by simp] at d
    exact Nat.succ.inj d

/-! ### Product stalks -/

open Et Et.Hirsch

variable {k : Type} [Field k] [IsAlgClosed k] {f : X ⟶ Sp k} [Smooth f]
variable {g : Y ⟶ Sp k} [QuasiCompact g] [QuasiSeparated g]

lemma strict_prod (z : KummerRoot.On ℓ (Sp k))
    (x : Sp k ⟶ X) (hx : x ≫ f = 𝟙 _)
    {p : Z ⟶ (Scheme.GeomPt.of x).loc} {q : Z ⟶ Y}
    (sq : IsPullback p q ((Scheme.GeomPt.of x).locMap ≫ f) g) :
    (pull (ZMod ℓ) q).Qiso := by
  let a := Scheme.GeomPt.of x
  have h : Uni ℓ (a.locMap ≫ f) := by
    rw [← a.mapLoc_locMap f]
    have := (a.push f).locMap_isIso (isStrictCenter_field _)
    exact (smooth z f a).comp (Uni.iso _)
  have w : a.locPt.hom ≫ a.locMap ≫ f = 𝟙 (Sp k) := by
    rw [← Category.assoc, a.locPt_locMap]
    exact hx
  obtain ⟨r,-,hr⟩ := sq.exists_lift (g ≫ a.locPt.hom) (𝟙 Y)
    (by rw [Category.assoc, w, Category.comp_id, Category.id_comp])
  intro i
  refine ⟨Function.Injective.of_comp (f := (pull (ZMod ℓ) r).H i) ?_, h.surj sq i⟩
  change Function.Injective ⇑(((pull (ZMod ℓ) r).H i).comp ((pull (ZMod ℓ) q).H i))
  rw [← Cx.Hom.comp_H, ← pull_comp, hr, pull_id, Cx.Hom.id_H]
  exact Function.injective_id

variable [EtLocalBC.{0}] {p : Z ⟶ X} {q : Z ⟶ Y}

lemma closed_stalk (sq : IsPullback p q f g)
    (z : KummerRoot.On ℓ (Sp k))
    (x : Sp k ⟶ X) (hx : x ≫ f = 𝟙 _) :
    ((alpha p (pull (ZMod ℓ) q)).app (Scheme.GeomPt.of x)).Qiso := by
  let a := Scheme.GeomPt.of x
  have pb := IsPullback.of_hasPullback p a.locMap
  have h := strict_prod z x hx ((pb.paste_horiz sq.flip).flip)
  rw [pull_comp] at h
  have e := ((EtSite.map (Limits.pullback.snd p a.locMap)).toStalk_qiso
    (coeff (ZMod ℓ) _) a.strict_loc.etCenter).comp h
  rw [← Cx.Hom.comp_assoc, pull, ← CxSh.Arrow.toStalk _ (EtSite.cart pb),
    Cx.Hom.comp_assoc] at e
  have : QuasiCompact p :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) sq.flip inferInstance
  have : QuasiSeparated p :=
    MorphismProperty.of_isPullback (P := @QuasiSeparated) sq.flip inferInstance
  have bc := EtLocalBC.bc pb (coeff_isGE (ZMod ℓ) _).boundedBelow
  change ((alpha p _).app a).Qiso
  rw [← a.push_locPt, alpha_app]
  exact (bc.arrow _ rfl (CxSh.Arrow.isPull_const_id _ _) _).cancel_left e

lemma bijective_send (sq : IsPullback p q f g)
    (good : (ℓ : k) ≠ 0) (i : ℤ) :
    Bijective (send p (pull (ZMod ℓ) q) i) := by
  obtain ⟨z⟩ := KummerRoot.nonempty_of_sepClosed good
  have h := closed_stalk sq z.sp
  -- As in Deep/Artin/Curve's EtSite.qiso_of_kpt (avoid importing
  -- analytic comparison). Closed points detect.
  refine bijective_send_of_stalk _ _ (fun a _ => ?_) i
  let u := alpha p (pull (ZMod ℓ) q)
  change (u.app a).Qiso
  refine Cx.fiber.acyclic_iff.mp fun i => ?_
  let C := (CxSh.fiber u).H i
  suffices ∀ v : C.stalk a, v = 0 from ⟨fun b c => (this b).trans (this c).symm⟩
  intro v
  obtain ⟨x,hx,r,w,rfl⟩ := EtSite.act_from_closed f C.sheets a v
  have hw : w = 0 := ((Cx.fiber.acyclic_iff.mpr (h x hx)) i).elim w 0
  rw [hw]
  exact r.act_global C.additive.zero

/-! ### Künneth -/

end SchemeKU

public theorem SchemeKU.assemblyStep :
    EtLineLocalSurj → EtLocalBC.{0} → FinitePlaces.EtaleRealization.Finiteness → SchemeKU := by
  intro _ _ _
  constructor
  intro k _ _ X Y Z p q f g _ _ _ _ sq ℓ _ good
  exact FinitePlaces.Cospecialization.Compact.kunneth_of_send
    (FinitePlaces.EtaleRealization.Finiteness.smooth g good) (SchemeKU.bijective_send sq good)

end OAI.NumberTheory.Transcendence.PeriodRelations.IntegralCohomology
