module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Winding
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI

/-!
# c₁ of a smooth divisor

We work first on any plot space with a section of a line bundle,
with support a pure support in the sense of the topological Thom
theorem. Taking a relative class with this support, locally we
apply the formula for a trivialized bundle. When the local equation
is a normal coordinate, this exhibits the class as the theta class
of this support, by the winding calculation. We apply this to a
Thom pair.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard
open Cx Betti Analytic

variable {X U Y V : Type} [TopologicalSpace X] [TopologicalSpace U]
  [TopologicalSpace Y] [TopologicalSpace V]

/-! ## Relative comparison by functorial zigzag -/

namespace Rel

variable (p : C(U,X)) (q : C(V,Y)) (f : C(Y,X)) (g : C(V,U))
  (w : f.comp q = p.comp g)

section

variable {F G : TopCat.{0}ᵒᵖ ⥤ Cx.{0}}

abbrev rmap (t : NatX F G) :=
  fiber.map _ _ (t.naturality (TopCat.ofHom p).op)

include w in
theorem square (F : TopCat.{0}ᵒᵖ ⥤ Cx.{0}) :
    Hom.comp (F.map (TopCat.ofHom q).op) (F.map (TopCat.ofHom f).op) =
      Hom.comp (F.map (TopCat.ofHom g).op) (F.map (TopCat.ofHom p).op) :=
  (F.map_comp (TopCat.ofHom f).op (TopCat.ofHom q).op).symm.trans ((congrArg (fun a => F.map (TopCat.ofHom a).op) w).trans
    (F.map_comp (TopCat.ofHom p).op (TopCat.ofHom g).op))

theorem rmap_natural (t : NatX F G) :
    (fiber.map _ _ (square p q f g w G)).comp (rmap p t) =
      (rmap q t).comp (fiber.map _ _ (square p q f g w F)) := by
  rw [rmap, rmap, fiber.map_comp, fiber.map_comp]
  congr 1 <;> exact t.naturality _

end

variable {M : Type} [AddCommGroup M] {n : ℤ}

abbrev sh := fiber (sheafPull M p)

def Zig (x : relCohom M p n) (y : (sh (M:=M) p).H n) : Prop :=
  (rmap p (toMiddle M)).H n x = (rmap p (constToMiddle M)).H n y

variable {p} {x x' : relCohom M p n} {y : (sh (M:=M) p).H n}

theorem qiso (hX : BettiRegular X) (hU : BettiRegular U) :
    (rmap p (toMiddle M)).Qiso :=
  fiber.qiso_map _ hX.qiso_toMiddle hU.qiso_toMiddle

theorem exists_zig (hX : BettiRegular X) (hU : BettiRegular U) (z : (sh (M:=M) p).H n) :
    ∃ x, Zig p x z := (qiso hX hU n).surjective _

theorem Zig.unique (hX : BettiRegular X) (hU : BettiRegular U)
    (h : Zig p x y) (h' : Zig p x' y) : x = x' :=
  (qiso hX hU _).injective (h.trans h'.symm)

theorem Zig.pull (h : Zig p x y) :
    Zig q ((relPull M q p f g w).H n x)
      ((fiber.map _ _ (square p q f g w (sheafTheory M))).H n y) :=
  (Hom.H_square (rmap_natural p q f g w (toMiddle M)) n x).symm.trans
    ((congrArg ((fiber.map _ _ (square p q f g w (middle M))).H n) h).trans
      (Hom.H_square (rmap_natural p q f g w (constToMiddle M)) n y))

theorem Zig.π (h : Zig p x y) :
    ClassZig ((fiber.π _).H n x) ((fiber.π _).H n y) :=
  (Hom.H_square (fiber.π_map _ _ ((toMiddle M).naturality (TopCat.ofHom p).op)) n x).symm.trans
    ((congrArg ((fiber.π _).H n) h).trans
      (Hom.H_square (fiber.π_map _ _ ((constToMiddle M).naturality (TopCat.ofHom p).op)) n y))

theorem δ {i : ℤ} (e : i+1=n) {a : cohom M U i} {b : sheafCohom M U i}
    (h : ClassZig a b) :
    Zig p (fiber.δ _ e a) (fiber.δ _ e b) :=
  (fiber.naturality _ _ ((toMiddle M).naturality (TopCat.ofHom p).op) e a).symm.trans
    ((congrArg (fiber.δ _ e) h).trans
      (fiber.naturality _ _ ((constToMiddle M).naturality (TopCat.ofHom p).op) e b))

end Rel

namespace Thom

open Support

variable [Plots X] [Plots U] [Plots Y] [Plots V]

section

variable (p : C(U,X)) (q : C(V,Y)) (f : C(Y,X)) (g : C(V,U))
  (hp : ∀ x, HolAt p x) (hq : ∀ x, HolAt q x)
  (hf : ∀ x, HolAt f x) (hg : ∀ x, HolAt g x)
  (w : f.comp q = p.comp g)

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg Hom.H

theorem restrict
    (hY : BettiRegular Y) (hV : BettiRegular V)
    {z : (expRow X).C.D1} {t : (expRow U).C.D0}
    (hz : (expRow X).C.δ1 z = 0)
    (ht : (expMap p hp).c.d1 z = (expRow U).C.δ0 t)
    {ξ} (hξ : Rel.Zig p ξ ((expMap p hp).supported z t))
    {v : (expRow Y).C.D0} (hv : (expMap f hf).c.d1 z = (expRow Y).C.δ0 v)
    {u : C(V,ℂˣ)} (hu : ∀ x, HolAt (fun y => (u y : ℂ)) x)
    (e : (expMap g hg).c.d0 t - (expMap q hq).c.d0 v = Winding.unit hu) :
    relPullH ℤ q p f g w 2 ξ =
      δH ℤ q d12 (pullH ℤ u 1 (windClass 1)) := by
  have hc : ∀ x, HolAt (p.comp g) x := fun x => (hp _).comp (hg x)
  have e' := (expMap p hp).pull_supported (expMap q hq) (expMap f hf) (expMap g hg)
    (TopSite.geom_ext (fun x => DFunLike.congr_fun w x))
    ((expMap_comp_b _ hq _ hf hc w).trans (expMap_comp_b _ hg _ hp hc rfl).symm)
    ((expMap_comp_c _ hq _ hf hc w).trans (expMap_comp_c _ hg _ hp hc rfl).symm)
    (Rel.square p q f g w (sheafTheory ℤ))
    hz ht v hv
  rw [e, ← map_neg] at e'
  rw [← Winding.winding_unit hV hu]
  refine (hξ.pull q f g w).unique hY hV ?_
  exact e'.symm ▸ Rel.δ d12 (zig_abBet ℤ 1 hV _)

end

theorem existsTriv (p : C(U,X)) (hp : ∀ x, HolAt p x)
    {L : HolLine X} {s : (HolSheaf X).Raw}
    (hs : ∀ x, L.RegAt (p x) s)
    (hne : ∀ x, IsUnit (s (p x))) :
    ∃ t : (expRow U).C.D0,
      (expMap p hp).c.d1 (frameCo L) = (expRow U).C.δ0 t ∧
      ∀ (x : U), Winding.valUnit x (t x) = HolOs.pull p (hp x) (s (p x)) := by
  let φ := HolSheaf.map p hp
  have h : IsUnit (φ.rawMap s) :=
    Pi.isUnit_iff.mpr fun x => (hne x).map (φ.stalk x)
  refine ⟨frameZero _ h.unit, (frameCo_map φ L).trans (funext fun x => ?_), fun _ => rfl⟩
  exact (frame_criterion.mp (show (φ.lineMap L).RegAt x h.unit from
    φ.regAt_lineMap (hs x))).symm

open Set HolRing

def coef (s : (HolSheaf X).Raw) (a : (HolSheaf X).Rawˣ) := (a⁻¹).val * s
theorem coef_eq (s : (HolSheaf X).Raw) (a : (HolSheaf X).Rawˣ) (x : X) :
    coef s a x * a.val x = s x := by
  change (coef s a * a.val) x = _
  rw [coef, mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

def coord (s : (HolSheaf X).Raw) (a : (HolSheaf X).Rawˣ)
    (x : X) (_ : Fin 1) : ℂ := value (coef s a x)

section

variable {S : Set X} {L : HolLine X} {s : (HolSheaf X).Raw}

theorem thetaAt
    (hX : BettiRegular X) (hS : IsClosed S)
    (hs : L.Reg s) (hne : ∀ x ∈ Sᶜ, IsUnit (s x))
    {t : (expRow (↥(Sᶜ))).C.D0}
    (ht : (expMap (subVal Sᶜ) (fun _ => regAt_subtype_val)).c.d1 (frameCo L) = (expRow _).C.δ0 t)
    (pt : ∀ (y : ↥(Sᶜ)), Winding.valUnit y (t y) =
      HolOs.pull _ regAt_subtype_val (s y.val))
    {ξ : subH ℤ Sᶜ 2}
    (hξ : Rel.Zig (subVal Sᶜ) ξ
      ((expMap _ (fun _ => regAt_subtype_val)).supported (frameCo L) t))
    {x : X} {a : (HolSheaf X).Rawˣ} (ha : L.RegAt x a) :
    ThetaAt ξ x (coord s a) := by
  obtain ⟨N,hN,oN,hx⟩ := mem_nhds_iff.mp ha.eventually
  have hc (y : N) := HolSheaf.regAt_values (s := coef s a)
    ((hN y.property).frame_iff.mp (hs y))
  let k : C(N, Fin 1 → ℂ) := ⟨fun y => coord s a y.1, continuous_pi fun _ =>
    continuous_iff_continuousAt.mpr (fun y =>
      (hc y).1.continuousAt.comp continuous_subtype_val.continuousAt)⟩
  let P := subVal N ⁻¹' Sᶜ
  have hk : MapsTo k P {0}ᶜ := by
    intro y hy h0
    have h := isUnit_iff.mp (hne y hy)
    rw [← coef_eq s a, map_mul,
      show value (coef s a y) = 0 from congrFun (show k y = 0 from h0) 0, zero_mul] at h
    exact h rfl
  refine ⟨N,oN,hx,k,fun _ => rfl,hk,?_⟩
  obtain ⟨v,hv,pv⟩ := existsTriv (L := L) (s := a.val) (subVal N)
    (fun _ => regAt_subtype_val) (fun y => hN y.property)
    (fun y => a.isUnit.map (Pi.evalRingHom _ _))
  let g : C(P, ↥(Sᶜ)) := subMap (subVal N) (mapsTo_preimage _ Sᶜ)
  have hg : ∀ z, HolAt g z := fun _ =>
    (regAt_subtype_val.comp regAt_subtype_val).subtype_mk _
  let u := StdTheta.first.comp (subMap k hk)
  have hu : ∀ z, HolAt (fun y => (u y : ℂ)) z := fun z =>
    ((hc z.val).1.comp regAt_subtype_val).comp regAt_subtype_val
  refine Eq.trans (restrict (subVal Sᶜ) (subVal P) (subVal N) g
    (fun _ => regAt_subtype_val) (fun _ => regAt_subtype_val)
    (fun _ => regAt_subtype_val) hg rfl
    (hX.isOpen oN) ((hX.isOpen oN).isOpen (hS.isOpen_compl.preimage (subVal N).continuous))
    (δ1_frameCo L) ht hξ hv hu ?_)
    (relPull_stdTheta_one ℤ (subVal P) k (subMap k hk) rfl).symm
  refine sub_eq_iff_eq_add.mpr (funext fun (z : P) => Winding.valUnit_inj z ?_)
  change HolOs.pull g (hg z) (Winding.valUnit (g z) (t (g z))) =
    holGerm z (fun w => (u w : ℂ)) *
    HolOs.pull Subtype.val regAt_subtype_val (Winding.valUnit z.val (v z.val))
  rw [pt, pv, ← HolOs.pull_comp]
  rw [← HolOs.pull_comp (x := z) Subtype.val regAt_subtype_val (subVal N) regAt_subtype_val]
  let f (w : P) : X := w.val
  have hf : HolAt f z := regAt_subtype_val.comp regAt_subtype_val
  change HolOs.pull f hf (s (f z)) = _ * HolOs.pull f hf (a.val (f z))
  rw [← coef_eq s a (f z), map_mul]
  refine congrArg (· * _) ?_
  rw [show coef s a (f z) = holGerm _ _ from (hc z.val).2.symm]
  exact HolOs.pull_holGerm f hf (hc z.val).1

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg Hom.H

theorem hol_eq [ThetaPurity] (p : PureSupport 1 S)
    (hs : L.Reg s) (hne : ∀ x ∈ Sᶜ, IsUnit (s x))
    (hn : ∀ x ∈ S, ∃ a : (HolSheaf X).Rawˣ, L.RegAt x a ∧ NormalCoord S x (coord s a)) :
    c1Hol L = πH ℤ _ _ (theta ℤ 1 S) := by
  have hol : ∀ x, HolAt (subVal Sᶜ) x := fun _ => regAt_subtype_val
  obtain ⟨t,ht,pt⟩ := existsTriv (L := L) (s := s) _ hol
    (fun _ => hs _) (fun x => hne x x.property)
  let m := expMap _ hol
  obtain ⟨ξ,hξ⟩ := Rel.exists_zig p.regular (p.regular.isOpen p.closed.isOpen_compl)
    (m.supported (frameCo L) t)
  have et : ξ = theta ℤ 1 S := by
    apply p.eq_theta
    intro x hx
    obtain ⟨a,ha,ca⟩ := hn x hx
    exact ⟨_,ca, thetaAt p.regular p.closed hs hne ht pt hξ ha⟩
  rw [← et]
  have e := hξ.π
  erw [m.π_supported (δ1_frameCo L) ht, ← map_neg] at e
  rw [c1Hol_eq_abBet, abBet_apply, p.regular.shBet_eq]
  exact e

end

/-! ## Application to smooth divisors -/

end Thom

open AlgebraicGeometry Thom Set

theorem c1_eq_theta [AnRegular] [ThetaPurity]
    {S : Scheme.{0}} {T D A : SFT S} {i : D ⟶ T} {j : A ⟶ T}
    (h : SFT.ThomPair i j 1) (s : S.pt ℂ) {L : T.X.Line} {r : T.X.Raw}
    (hr : L.Reg r) (he : ∀ x, i.hom.ker.stalk x = Ideal.span {r x}) :
    T.c1 s L = πH ℤ _ _ (h.theta s ℤ) := by
  let φ := T.π.anHolMap s
  rw [h.πH_theta]
  refine hol_eq (h.pureSupport s) (φ.reg_lineMap hr) ?_ ?_
  · intro x hx
    have := h.closed
    rw [SFT.range_an_support] at hx
    have hx' : x.val.support ∉ i.hom.ker.support := hx
    rw [Scheme.IdealSheafData.mem_support_iff_stalk_le, he,
      Ideal.span_singleton_le_iff_mem] at hx'
    have hu : IsUnit (r x.val.support) := not_not.mp hx'
    exact hu.map (φ.stalk x)
  · intro x hx
    obtain ⟨a,ha⟩ := L.exists_frame x.val.support
    obtain ⟨N,hxN,hN⟩ := ha.exists_regOn
    let a' := Units.map φ.rawMap.toMonoidHom a
    refine ⟨a', φ.regAt_lineMap ha, ?_⟩
    let f : T.X.Raw := (show T.X.Raw from (a⁻¹).val) * r
    have cut : i.hom.ker.CutsOn (fun _ : Fin 1 => f) N := by
      refine ⟨fun _ y hy => T.X.regAt_𝒪.mp ((hN hy).frame_iff.mp (hr y)), fun y _ => ?_⟩
      rw [he, range_const]
      exact (Ideal.span_singleton_mul_left_unit
        ((a⁻¹).isUnit.map (Pi.evalRingHom _ y)) (r y)).symm
    obtain ⟨n,e,ex,ef,he'⟩ := h.exists_chart cut hx hxN
    refine ⟨_,_,_,e,ex,he'.mono fun y hy => ?_⟩
    have c : coef (φ.rawMap r) a' = φ.rawMap f := (map_mul φ.rawMap _ _).symm
    have z : coord (φ.rawMap r) a' y = (e y).1 := by
      rw [ef]
      funext m
      rw [coord, c]
      exact T.π.value_anHolMap y (f _)
    exact ⟨z.symm, z.symm ▸ hy⟩

theorem ChernThom.assemblyStep [AnRegular] [ThetaPurity] : ChernThom where
  c1_eq_theta h s _ _ hr he := Picard.c1_eq_theta h s hr he

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard
