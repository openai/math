module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.HodgePolar
public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarFromWeil
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
public import OAI.NumberTheory.Transcendence.Geo.Analytic.SmoothBridge
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilteredComparison
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Geo.Kahler.PureHol
import OAI.NumberTheory.Transcendence.Geo.PD.GaugeTheta
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action

/-!
# Polarization for the Hodge gauge

First check the torus action on smooth projective cohomology: classes
represented by forms of type (p,q) are indeed acted on by the (p,q)
character. This combines the holomorphic description of the abstract
Hodge filtration with smooth-form comparison, and the definition of
Deligne's action.

Then apply the polarization criterion.
-/

public section

namespace OAI.NumberTheory.Transcendence

open TopologicalSpace Matrix AlgebraicGeometry
open Analytic Betti Geo Groups MumfordTate Cell

attribute [local irreducible]
  CxSh.god CxSh.Hom.rg CxSh.Arrow.rg Cx.Hom.H

variable {i p q : ℤ}

namespace Analytic.Form

variable {X : Type} [TopologicalSpace X] [Plots X]
  [CManifold X] [MetrizableSpace X] [SmoothResolution] [FilteredComparison]

private lemma hol_fil {x : cohom ℂ X i} {y} (h : ClassZig x y)
    {α : Form X} (hα : α.IsFil p) (hc : d α = 0)
    (hx : (restrictSmooth ℂ X).H i x = integralClass i α) :
    ∃ z, ((holDiff X).cdga.cx.cut p).ι.rg.H i z =
      (DiffSh.hol_over (holLog X)).constMap.single.rg.H i y := by
  let a : (cxFil X p).cx.E i := ⟨term i α, by
    change (val (term i α)).IsFil p
    rw [val_term]
    exact hα.proj _⟩
  have ha : (cxFil X p).cx.Cycle a := Subtype.ext (cycle_term _ hc)
  refine ⟨Kahler.filCompare X p i ((cxFil X p).cx.cl a), ?_⟩
  apply ((FilteredComparison.full X).rg i).injective
  have e : derivedOfHol X = (shOfHol X).cxHom.rg :=
    CxSh.Hom.rg_arrow (shOfHol X).cxHom
  rw [Kahler.filCompare_commutes, Cx.Hom.H_cl _ ha, ← e,
    ← AddMonoidHom.comp_apply ((derivedOfHol X).H i), ← Cx.Hom.comp_H,
    derivedOfHol_augment, integration_classZig h]
  exact (integration_cls i hc).trans hx.symm

end Analytic.Form

variable {k : Type} [Field k] {s : k →+* ℂ} {X : SchFT k}
variable {n : Type} [DecidableEq n] [Fintype n]

namespace Cell.Frames

omit [DecidableEq n] in
private lemma singleB_B_star (r : (single X).Frames s i n) (v) :
    singleB (Sp.pt s) ℂ i X (r.B (star v)) =
      conjH _ _ (singleB (Sp.pt s) ℂ i X (r.B v)) := by
  simp only [B_apply, bc, map_sum, map_smul, singleB_castB, map_smulₛₗ,
    conjH_extendH_rat]
  rfl

private lemma actB_B_hodge [ArchTheory] {A : Cell (SchFT k)} (r : A.Frames s i n)
    (v) (t : HT) :
    (hodgeGauge s t).actB A i (r.B v) = r.B ((r.hod t).val *ᵥ v) := by
  obtain ⟨y,rfl⟩ := r.bcBasis.equivFun.surjective v
  rw [B_eq,B_eq,LinearEquiv.symm_apply_apply, ← r.gl_hodgeGauge]
  apply (r.bcBasis.equivFun.eq_symm_apply).mpr
  change _ = (hodgeGauge s t).matrix A i r.b *ᵥ _
  rw [← BaseGauge.matrix_actB]
  exact (LinearMap.toMatrix_mulVec_repr r.bcBasis r.bcBasis ((hodgeGauge s t).actB A i) y).symm

end Cell.Frames

section

open Form
variable [Mixed] [SmoothResolution] [FilteredComparison] [AnRegular]
  [Smooth X.π] [IsProjective X.π]

theorem Cell.mem_F_of_integralClass [CManifold (X.pt (Sp.pt s))]
    {α : Form (X.pt (Sp.pt s))} (hα : α.IsFil p) (hc : Form.d α = 0) {x}
    (hx : (restrictSmooth ℂ _).H i (singleB (Sp.pt s) ℂ i X x) = integralClass i α) :
    x ∈ (single X).F s i p := by
  have r := X.bettiRegular (Sp.pt s)
  have : MetrizableSpace ((SFT.anPlotFunctor (Sp.pt s)).obj (Opposite.unop (Opposite.op X))) :=
    r.metrizable
  have : CManifold ((SFT.anPlotFunctor (Sp.pt s)).obj (Opposite.unop (Opposite.op X))) :=
    inferInstanceAs (CManifold (X.pt (Sp.pt s)))
  exact (projective_mem_F s i p X (r.zig_betSh _)).mpr
    (hol_fil (r.zig_betSh _) hα hc hx)

variable [ArchTheory]

theorem Cell.Frames.hod_of_integralClass [CManifold (X.pt (Sp.pt s))]
    (r : (single X).Frames s (p+q) n)
    {α : Form (X.pt (Sp.pt s))} (hα : α.HasType p q) (hc : Form.d α = 0) {v : n → ℂ}
    (hx : (restrictSmooth ℂ _).H (p+q) (singleB (Sp.pt s) ℂ _ X (r.B v)) =
      integralClass (p+q) α) (t : HT) :
    (r.hod t).val *ᵥ v = hodgeChar (p,q) t • v := by
  apply r.mhs.action_mulVec
  refine inf_le_delignePiece r.W r.F (fun j => conjSub (r.F j)) (p,q) ⟨⟨?_,?_⟩,?_⟩
  · change v ∈ r.W (p+q)
    rw [r.mem_W, projective_W_top s ℂ X le_rfl]
    trivial
  · exact mem_F_of_integralClass hα.isFil hc hx
  · change v ∈ conjSub (r.F q)
    rw [mem_conjSub,r.mem_F]
    apply mem_F_of_integralClass hα.bar.isFil (by rw [d_bar,hc,map_zero])
    rw [r.singleB_B_star, integralClass_bar _ hc, ← hx]
    exact Cx.square_H_apply (restrictSmooth_post _) _

theorem MumfordTate.hodgeGauge_of_integralClass [CManifold (X.pt (Sp.pt s))]
    {α : Form (X.pt (Sp.pt s))} (hα : α.HasType p q) (hc : Form.d α = 0) {x}
    (hx : (restrictSmooth ℂ _).H (p+q) x = integralClass (p+q) α) (t : HT) :
    (hodgeGauge s t).ordinary X (p+q) x = hodgeChar (p,q) t • x := by
  let r := (single X).frames s (p+q)
  obtain ⟨x,rfl⟩ := (singleB (Sp.pt s) ℂ (p+q) X).surjective x
  obtain ⟨v,rfl⟩ := r.bijective_B.surjective x
  rw [BaseGauge.ordinary_singleB, r.actB_B_hodge,
    r.hod_of_integralClass hα hc hx, map_smul, map_smul]

theorem MumfordTate.hodgeGauge_isWeil :
    IsWeil (X.pt (Sp.pt s)) ((hodgeGauge s weilParam).ordinary X) := by
  intro _ p q α hα hc x hx
  rw [hodgeGauge_of_integralClass hα hc hx, hodgeChar_apply]
  have h : (-Complex.I) ^ q = Complex.I ^ (-q) := by
    rw [← Complex.inv_I, _root_.inv_zpow, _root_.zpow_neg]
  rw [sub_eq_add_neg, zpow_add₀ Complex.I_ne_zero, ← h]
  rfl

end

theorem MumfordTate.HodgePolar.assemblyStep [Mixed] [SmoothResolution] [FilteredComparison]
    [AnRegular] [ArchTheory] (hp : PolarFromWeil) (hr : ProjectiveRanks) :
    HodgePolar where
  polarizes s :=
    { scale := fun g => g.projective_of_line (hr _) g.ordinary_pline
      projective := hp (Sp.pt s) _ (fun _ _ _ => hodgeGauge_isWeil) }

theorem Betti.RichRestriction.assemblyStep [HodgePolar] [HBFinite] : RichRestriction :=
  fun s => (HodgePolar.polarizes s).richImage

end OAI.NumberTheory.Transcendence
