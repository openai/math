module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.CReflection
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DrCmp
import OAI.NumberTheory.Transcendence.Geo.Analytic.HolChart
import OAI.NumberTheory.Transcendence.MixedTate.Modular.HolOne
import OAI.NumberTheory.Transcendence.Geo.Kahler.Purity
import OAI.NumberTheory.Transcendence.Geo.Kahler.Surface

/-!
# Surjectivity in Eichler–Shimura

Proved by dimension: the space of harmonic 1-forms on the compactified
curve is isomorphic to singular cohomology, hence to parabolic classes.
It injects into two copies of cusp forms via the (1,0) piece and the
conjugate (0,1) piece; each is a holomorphic differential and pulls
back to a cusp form.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Completeness

open Analytic Form Kahler
open UpperHalfPlane ModularForm MixedTate.Modular
open Filter Topology

variable [Model] {m : Lvl}

def up (m : Lvl) : Form (Surface m) →ₗ[ℂ] GLAd → ℍ → ℂ :=
  LinearMap.pi fun g => upstairs (point m g)

variable {α : Form (Surface m)}

lemma slash (h : HolOne α) (a : GLQr) (g) :
    up m α (GLQr.ad a * g) = up m α g ∣[(2:ℤ)] adj a.val := by
  have e : up m α (GLQr.ad a * g) ∣[(2:ℤ)] a.val = up m α g :=
    (h.slash (hol_point m _) a.property).trans
      (by rw [← GLQr.real_eq_toReal,funext (fun z => point_ad m g z a)]; rfl)
  rw [← e, ← SlashAction.slash_mul]
  have eq := adj_self (adj a.val)
  rw [adj_adj,adj_det] at eq
  rw [eq,slash_Z a.val.det.ne_zero]
  simp

lemma level (g) {k} (hk : k ∈ K m) :
    up m α (g*k) = up m α g :=
  congrArg (fun u => upstairs u α) (funext fun _ => point_right _ _ hk)

lemma integral (h : HolOne α) (g : GLAd.K) : Global 2 (up m α g.val) :=
  h.global (hol_point m g.val)
    (fun a ha z => ((fibers m g _ _).mpr ⟨a,ha,rfl⟩).symm)
    (fun a => ⟨m.val, Nat.cast_pos.mpr m.pos, _, (disk_chart m ((GLQr.adSl a)⁻¹ * g)).holAt,
      fun z => (disk_q ..).trans (by rw [Subgroup.coe_mul, Subgroup.coe_inv,GLQr.val_adSl,
        ← map_inv,point_reduce,inv_inv,real_sl])⟩)

lemma form (h : HolOne α) : up m α ∈ A 2 := by
  refine ⟨fun g => ?_,slash h, (IsLocallyConstant.iff_exists_open _).mpr ?_⟩
  · obtain ⟨a,k,rfl⟩ := ad_decomp g
    rw [slash h]
    exact (integral h _).slash _
  · intro g
    exact ⟨_, (K_co m).isOpen.preimage (continuous_const.mul continuous_id),
      show g⁻¹*g ∈ K m by simp,
      fun z hz => by simpa using level (α:=α) g (show g⁻¹*z ∈ K m from hz)⟩

open MixedTate.Elliptic MixedTate.Elliptic.CurveModel in
lemma detects (h : HolOne α) (hu : up m α = 0) : α = 0 := by
  have e (g z) : α.ZeroAt (point m g z) := by
    let p := point m g ∘ ofComplex
    have e : point m g z = p z := by simp [p]
    rw [e]
    apply eqAt_iso ((chart m g _).comp (chart_ofComplex z.im_pos).iso)
    have : upstairs (point m g) α z = 0 := congrFun (congrFun hu g) z
    rw [h.eval (hol_point m g),this,mul_zero,zero_smul,eval_zero]
  refine ext_of_eqAt fun x _ => ?_
  by_cases hx : x.support ∈ Y m
  · obtain ⟨g,z,rfl⟩ := point_surj hx
    exact e _ _
  obtain ⟨g,rfl⟩ := cusp_surj hx
  rw [← disk_zero]
  have t := qParam_tendsto_atImInfty (Nat.cast_pos.mpr m.pos)
  refine eqAt_iso (disk_chart m g) ?_
  rw [eval_zero]
  exact tendsto_nhds_unique ((α.smoothAt_eval
    ⟨(disk_chart m g).holAt.smoothAt,trivial⟩).continuousAt.tendsto.comp t)
    (tendsto_const_nhds.congr fun z => by
      have v : α.ZeroAt (disk m g (MCurve.q m z)) := (disk_q ..).symm ▸ e _ _
      exact (v.eval.trans (eval_zero ..)).symm)

/-! ## Two components -/

variable (τ : KForm (Surface m))

def first : τ.harm 1 →ₗ[ℂ] Form (Surface m) :=
  hproj 1 ∘ₗ (τ.harm 1).subtype

def second : τ.harm 1 →ₗ⋆[ℂ] Form (Surface m) where
  toFun x := bar (hproj 0 x.val)
  map_add' x y := by rw [Submodule.coe_add,map_add,map_add]
  map_smul' c x := by rw [Submodule.coe_smul_of_tower,map_smul,bar_smul]

omit [Model] in
lemma is_hol (ht : α.HasType 1 0) (ha : α ∈ τ.harmonic) : HolOne α := by
  have hc : dbar α = 0 := by rw [ht.hdeg.dbar_eq, τ.d_harmonic ha,map_zero]
  apply HolOne.of_raw
  intro x
  rw [Form.raw_of_mem α trivial]
  exact Form.exists_ofHol ht hc trivial

omit [Model] in
lemma first_hol (x) : HolOne (first τ x) :=
  is_hol τ ((τ.harm_deg x).type_hproj 1) (τ.harmonic_hproj _ (τ.harm_mem x))

omit [Model] in
lemma second_hol (x) : HolOne (second τ x) :=
  is_hol τ ((τ.harm_deg x).type_hproj 0).bar
    (τ.harmonic_bar (τ.harmonic_hproj _ (τ.harm_mem x)))

lemma fixed (h : HolOne α) :
    (⟨_,form h⟩ : A.rep 2) ∈ Eichler.Fixed m :=
  (A.rep 2).mem_Fixed.mpr fun _ hk => Subtype.ext (funext fun g => level g hk)

def positive : τ.harm 1 →ₗ[ℂ] Eichler.Fixed m :=
  ((up m ∘ₗ first τ).codRestrict (A 2) (fun x => form (first_hol τ x))).codRestrict _
    (fun x => fixed (first_hol τ x))

def negative : τ.harm 1 →ₗ[ℂ] Eichler.Fixed m :=
  LinearMap.codRestrict _ (A.bar.comp (((up m).comp (second τ)).codRestrict
    (A 2) (fun x => form (second_hol τ x)))) (fun x =>
      (A.rep 2).mem_Fixed.mpr fun k hk => by
        exact (A.bar_ρ _ _).symm.trans (congrArg _ ((A.rep 2).mem_Fixed.mp (fixed (second_hol τ x)) k hk)))

def both : τ.harm 1 →ₗ[ℂ] Eichler.Twin m :=
  LinearMap.pi ![positive τ, negative τ]

lemma injective : Function.Injective (both τ) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  have h₁ : hproj 1 x.val = 0 :=
    detects (first_hol τ x) (congrArg (fun f => f.val.val) (congrFun hx 0))
  have e : A.bar (⟨_,form (second_hol τ x)⟩ : A.rep 2) = 0 :=
    congrArg Subtype.val (congrFun hx 1)
  apply_fun A.bar at e
  rw [A.bar_bar,map_zero] at e
  have h₀ : bar (hproj 0 x.val) = 0 :=
    detects (second_hol τ x) (congrArg Subtype.val e)
  apply_fun bar at h₀
  rw [bar_bar,map_zero] at h₀
  apply Subtype.ext
  rw [← (τ.harm_deg x).sum_hproj]
  simp [show Finset.Icc (0:ℤ) 1 = {0,1} by decide,h₀,h₁]

public theorem assemblyStepComplete [DrCmp] [Betti.AnRegular] : Eichler.Complete where
  surj m := by
    have := (betti m).1.metrizable
    let τ := surface (dim m)
    let e := (τ.classIso 1).trans ((drIso _ 1).trans (periods m ℂ))
    let f := e.symm.toLinearMap ∘ₗ Eichler.embed m ∘ₗ both τ
    have hs : Function.Surjective f :=
      f.injective_iff_surjective.mp
        (e.symm.injective.comp ((Eichler.embed_injective _).comp (injective τ)))
    intro x
    obtain ⟨y,hy⟩ := hs (e.symm x)
    exact ⟨_,e.symm.injective hy⟩

end OAI.NumberTheory.Transcendence.Modularity.LLC.Uniformization.Completeness
