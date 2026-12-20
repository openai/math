module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Support
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Transgression

/-!
# Exponential connecting classes in degree one

On any plot space X regular for singular-to-sheaf comparison, for any
nowhere zero holomorphic function g, the negative of its exponential
connecting class is the winding class of g (positive period).

Method: deck transgression across comparison zigzag as in
Deep.ProjectiveLine.Arch. We use the universal example equal to
projection on ℂ*×ℂ, to which we can apply the endomorphism variant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard

open Analytic Support

/-! ## Rows on plot spaces -/

@[implicit_reducible]
def expRow (X : Type) [TopologicalSpace X] [Plots X] : Row ℤ where
  site := TopSite X
  B := (HolSheaf X).toAbSh
  C := (HolSheaf X).unitsAb
  i := intHom _
  g := expHom _
  ses := expExact _

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [Plots X] [Plots Y] [Plots Z]

def expMap (f : C(X,Y)) (hf : ∀ x, HolAt f x) : (expRow Y).Map (expRow X) where
  base := TopSite.map f
  b := ringArr (HolSheaf.map f hf)
  c := unitsArr (HolSheaf.map f hf)
  sqLeft := (intHom_natural _).symm
  sqRight := (expHom_natural _ (HolSheaf.map_isHol _ _)).symm

section
variable (f : C(X,Y)) (hf : ∀ x, HolAt f x) (g : C(Y,Z)) (hg : ∀ y, HolAt g y)

theorem expMap_comp_b {k : C(X,Z)} (hk : ∀ x, HolAt k x) (e : g.comp f = k) :
    (expMap f hf).b.comp (expMap g hg).b = (expMap k hk).b := by
  subst k
  exact AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) fun x =>
    heq_of_eq (AddMonoidHom.ext fun a => (HolOs.pull_comp f (hf x) g (hg _) a).symm)

theorem expMap_comp_c {k : C(X,Z)} (hk : ∀ x, HolAt k x) (e : g.comp f = k) :
    (expMap f hf).c.comp (expMap g hg).c = (expMap k hk).c := by
  subst k
  refine AbSh.Arrow.ext (TopSite.geom_ext fun _ => rfl) fun x =>
    heq_of_eq (AddMonoidHom.ext fun a => ?_)
  have h := (HolOs.pull_comp f (hf x) g (hg _))
  change Additive.ofMul _ = Additive.ofMul _
  exact congrArg Additive.ofMul (Units.ext (h _).symm)

end

namespace Winding
open Cx

/-! ## Jump calculation -/

theorem jump_ses {A B C : Cx} {i : A ⟶ₖ B} {g : B ⟶ₖ C} (s : ShortExact i g)
    {f t : A ⟶ₖ A} {f' t' : B ⟶ₖ B} {f'' : C ⟶ₖ C}
    (fi : f'.comp i = i.comp f) (ti : t'.comp i = i.comp t)
    (fg : f''.comp g = g.comp f') (deck : t'.comp f' = f')
    {x : C.E 0} (hx : C.Cycle x)
    {b : B.E 0} (hb : B.Cycle b) (e : g.f 0 b = f''.f 0 x)
    {m : A.E 0} (hm : A.Cycle m) (jump : t'.f 0 b - b = i.f 0 m) :
    HasJump f t (-s.δ d01 (C.cl x)) (A.cl m) := by
  obtain ⟨y,rfl⟩ := s.surj 0 x
  obtain ⟨a,ha⟩ := (s.exact 1 (B.d d01 y)).mp (by rw [← Hom.comm, hx.d_zero])
  obtain ⟨d,hd⟩ := (s.exact 0 (b - f'.f 0 y)).mp (by
    rw [map_sub, e, sub_eq_zero]
    exact congrArg (fun v => v.f 0 y) fg)
  have h : t.f 0 d - d = m := by
    apply s.inj 0
    rw [map_sub, ← jump]
    rw [show i.f 0 (t.f 0 d) = t'.f 0 (i.f 0 d) from congrArg (fun v => v.f 0 d) ti.symm,
      hd, map_sub, show t'.f 0 (f'.f 0 y) = f'.f 0 y from congrArg (fun v => v.f 0 y) deck]
    abel
  have za := s.cycle_of_lift d01 ha
  rw [s.δ_cl d01 ha]
  refine ⟨-a,d,za.neg,cl_neg za,?_,h.symm ▸ hm,congrArg A.cl h⟩
  apply s.inj 1
  rw [← Hom.comm, hd, map_sub, hb.d_zero, zero_sub, Hom.comm, ← ha, map_neg, map_neg]
  exact congrArg (fun v => -(v.f 1 a)) fi

omit [Plots X] in
theorem cycle_mk0 {A : AbSh (TopSite X)} {s : A.D0}
    (h : ∀ x, A.sheets.RegAt x s) :
    (Support.cochains A).Cycle (mk0 s) := by
  rw [cycle_iff d01, d_mk0, show A.δ0 s = 0 from
    funext fun x => (δ0_eq_zero _ _ _).mpr (h x), map_zero]

open Betti Constant

omit [Plots X] in
theorem cycle_const {M : Type} [AddCommGroup M] (a : M) :
    (Support.cochains (sheaf (TopSite X) M)).Cycle (mk0 (fun _ => a)) :=
  cycle_mk0 (fun x => (Sheets.global_const _ a).regAt x)

omit [Plots X] in
theorem abBet_cl0_const {M : Type} [AddCommGroup M] (hx : BettiRegular X) (a : M) :
    abBet X M 0 (cl0 (fun _ => a)) = constClass X a := by
  rw [abBet_apply, hx.shBet_eq]
  convert classZig_const (X := X) a using 1
  change (AbSh.single.toConst _ _ M).rg.H 0 ((Support.cochains _).cl (mk0 (fun _ => a))) =
    (coeffUnit (TopSite X) _).H 0 ((single 0 M).cl ((single.mk 0) a))
  rw [Hom.H_cl _ (cycle_const a), Hom.H_cl _ (single.cycle _)]
  refine congrArg _ ((AbSh.constantAsSingle _ _ _).low0.injective ?_)
  rw [((sheaf (TopSite X) M).asSingle 0).low0_hom _ _ (.id _) (AbSh.Hom.ext (by rfl)),
    mk0, AddEquiv.apply_symm_apply, coeffUnit, Hom.comp_f, AddMonoidHom.comp_apply,
    CxSh.AsSingle.low0_front, CxSh.front_into]
  rfl

/-- The exponential class sent to Betti cohomology. -/
def winding (u : (expRow X).C.D0) : cohom ℤ X 1 :=
  abBet X ℤ 1 (-(expRow X).ses.conn d01 (cl0 u))

theorem arr_H {S : Site} {T : Site} {A : AbSh S} {B : AbSh T} (f : A.Arrow B) (i) :
    (arr f).H i = f.H i := rfl

attribute [local irreducible]
  CxSh.AsSingle.low0 CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg arr

theorem winding_pull (hx : BettiRegular X) (hy : BettiRegular Y)
    (f : C(X,Y)) (hf : ∀ x, HolAt f x) {u : (expRow Y).C.D0}
    (hu : (Support.cochains _).Cycle (mk0 u)) :
    winding ((expMap f hf).c.d0 u) = pullH ℤ f 1 (winding u) := by
  let p := expMap f hf
  unfold winding
  rw [pullH_apply, ← abBet_pull ℤ 1 f hx hy, map_neg ((Constant.arrow ..).H 1)]
  refine congrArg _ (congrArg Neg.neg ?_)
  have nat := (expRow Y).ses.conn_arrow (expRow X).ses p.k p.b p.c
    p.sqLeft.symm p.sqRight.symm d01 (cl0 u)
  refine Eq.trans ?_ nat
  refine congrArg _ ?_
  rw [← arr_H]
  change cl0 _ = (arr p.c).H 0 ((Support.cochains _).cl (mk0 u))
  rw [Hom.H_cl _ hu, mk0_map]

open CategoryTheory in
omit [Plots X] in
/-- Transport jumps to singular cohomology. As in Deep.ProjectiveLine.Arch. -/
theorem jump_abBet (hx : BettiRegular X)
    {M : Type} [AddCommGroup M] {f t : C(X,X)} (w : f.comp t = f)
    {x y} (h : HasJump (arr (karr M (TopSite.map f))) (arr (karr M (TopSite.map t))) x y) :
    HasJump (pull M f) (pull M t) (abBet X M 1 x) (abBet X M 0 y) := by
  let z (g : C(X,X)) := (TopCat.ofHom g).op
  have hz : z f ≫ z t = z f := congrArg z w
  refine (hasJump_map_iff _ hx.qiso_toMiddle
    ((toMiddle M).naturality (z f)) ((toMiddle M).naturality (z t))
    (((Betti.cochains M).map_comp ..).symm.trans (congrArg _ hz))
    (((middle M).map_comp ..).symm.trans (congrArg _ hz))).mp ?_
  have h₁ := zig_abBet M 1 hx x
  have h₀ := zig_abBet M 0 hx y
  unfold ClassZig at h₁ h₀
  rw [h₁,h₀]
  exact (h.map _ (into_sq M _) (into_sq M _)).map _
    ((constToMiddle M).naturality (z f)) ((constToMiddle M).naturality (z t))

def unit {u : C(X,ℂˣ)} (hu : ∀ x, HolAt (fun y => (u y : ℂ)) x) : (expRow X).C.D0 :=
  fun x : X =>
    have h : IsUnit (holGerm x (fun y => (u y : ℂ))) :=
      HolRing.isUnit_iff.mpr (by rw [value_holGerm (hu x)]; exact (u x).ne_zero)
    Additive.ofMul h.unit

theorem cycle_unit {u : C(X,ℂˣ)} (hu : ∀ x, HolAt (fun y => (u y : ℂ)) x) :
    (Support.cochains _).Cycle (mk0 (unit hu)) :=
  cycle_mk0 (A := (expRow X).C) (s := unit hu) (fun x => HolSheaf.regAt_germ (hu x))

abbrev valUnit (x : X) (u : (expRow X).C.stalk x) : HolOs x :=
  ((Additive.toMul (α := (HolOs x)ˣ)) u).val

theorem valUnit_inj (x : X) : Function.Injective (valUnit x) :=
  fun _ _ h => Additive.toMul.injective (Units.ext h)

theorem jump
    (hx : BettiRegular X) (f t : C(X,X)) (w : f.comp t = f)
    (hf : ∀ x, HolAt f x) (ht : ∀ x, HolAt t x)
    {u : C(X,ℂˣ)} (hu : ∀ x, HolAt (fun y => (u y : ℂ)) x)
    (b : X → ℂ) (hb : ∀ x, HolAt b x) (he : ∀ x, en (b x) = (u (f x) : ℂ))
    (hj : ∀ x, b (t x) = b x + 1) :
    HasJump (pull ℤ f) (pull ℤ t) (winding (unit hu)) (constClass X 1) := by
  let R := expRow X
  let p := expMap f hf
  let q := expMap t ht
  let y : R.B.D0 := fun x : X => holGerm x b
  have hy : (Support.cochains _).Cycle (mk0 y) :=
    cycle_mk0 (A := R.B) (s := y) (fun x => HolSheaf.regAt_germ (hb x))
  rw [← abBet_cl0_const hx, winding]
  apply jump_abBet hx w
  rw [← Row.short_conn]
  refine jump_ses R.short p.commL q.commL p.commR ?_ (cycle_unit hu) hy ?_ (cycle_const _) ?_
  · rw [← arr_comp]
    exact congrArg _ (expMap_comp_b _ ht _ hf hf w)
  · rw [Row.right, ← arr_hom, mk0_map, mk0_map]
    refine congrArg (mk0 (A := R.C)) (funext fun (x : X) => valUnit_inj x ?_)
    change unary en (holGerm x b) =
      HolOs.pull f (hf x) (holGerm (f x) (fun z => (u z : ℂ)))
    rw [HolOs.pull_holGerm _ _ (hu _), unary, op_holGerm (fun _ => hb x) (fun z => en (z ()))
      ((en_analytic _).comp (HolRing.analyticAt_coord ()))]
    exact congrArg _ (funext he)
  · erw [Row.left, ← arr_hom, mk0_map, mk0_map, ← map_sub]
    refine congrArg (mk0 (A := R.B)) (funext fun (x : X) => ?_)
    change HolOs.pull t (ht x) (holGerm (t x) b) - holGerm x b = ↑(1:ℤ)
    rw [HolOs.pull_holGerm _ _ (hb _),
        show b ∘ t = _ from funext hj,
        holGerm_add (hb x) regAt_const, add_sub_cancel_left, holGerm_const, map_one, Int.cast_one]

/-- The calibration of winding. -/
theorem winding_unit (hx : BettiRegular X) {u : C(X,ℂˣ)}
    (hu : ∀ x, HolAt (fun y => (u y : ℂ)) x) :
    winding (unit hu) = pullH ℤ u 1 (windClass 1) := by
  let B := ℂˣ × ℂ
  have hB : BettiRegular B :=
    ((BettiRegular.normed.isOpen isOpen_compl_singleton).homeomorph
      unitsHomeomorphNeZero.symm).prod BettiRegular.normed
  let f : C(B,B) := ⟨fun z => (cexp (z.2 * period),0), by fun_prop⟩
  let t : C(B,B) := ⟨fun z => (z.1,z.2 + 1), by fun_prop⟩
  have ft : f.comp t = f := by
    refine ContinuousMap.ext fun z => Prod.ext (Units.ext ?_) rfl
    change en (z.2 + 1) = en z.2
    rw [en_add, show en 1 = 1 by simpa using en_intCast 1, mul_one]
  let v : C(B,ℂˣ) := ContinuousMap.fst
  have hv : ∀ z, HolAt (fun y => (v y : ℂ)) z :=
    fun _ => (regAt_complexUnits_val _).comp regAt_fst
  have j := jump hB f t ft
    (fun _ => (regAt_complexUnits_iff.mpr
      ((holAt_of_analyticAt (en_analytic _)).comp regAt_snd)).prodMk regAt_const)
    (fun _ => regAt_fst.prodMk (regAt_snd.add regAt_const))
    hv Prod.snd (fun _ => regAt_snd) (fun _ => rfl) (fun _ => rfl)
  let i : C(ℂˣ,B) := ⟨fun z => (z,0), by fun_prop⟩
  have h : pullH ℤ i 1 (winding (unit hv)) = windClass 1 := by
    let q : Path (i 1) (t (i 1)) := {
      toFun s := (1,((s:ℝ):ℂ))
      continuous_toFun := by fun_prop
      source' := Prod.ext rfl (by change Complex.ofReal 0 = 0; simp)
      target' := Prod.ext rfl (by change Complex.ofReal 1 = 0 + 1; simp) }
    apply loopValue_genLoop_bijective.1
    rw [pullH_apply, loopValue_pull, genLoop_windClass,
      loopValue_of_jump _ _ j _ q, value_constClass]
    intro s
    change (cexp (((s:ℝ):ℂ) * period),0) = (genLoop s,0)
    rw [genLoop_apply, mul_comm]; rfl
  have hi : ∀ x, HolAt (i.comp u) x :=
    fun x => (regAt_complexUnits_iff.mpr (hu x)).prodMk regAt_const
  rw [← h, ← pullH_comp_apply, ← winding_pull hx hB _ hi (cycle_unit hv)]
  exact congrArg winding (funext fun (x : X) => valUnit_inj x
    (HolOs.pull_holGerm _ (hi x) (hv _)).symm)

end Winding
end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
