module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Petal
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.Engine
public import OAI.NumberTheory.Langlands.LieAlg.LieTangent
public import OAI.GroupTheory.Langlands.IdealLift.IdealAPI
import OAI.NumberTheory.Langlands.LieUnits
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Rose and cuts

Lifting a simple ideal across the diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Langlands

open Kernel Set Filter Topology Langlands.LieAlg
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius

variable {G : Type} [Group G] [TopologicalSpace G]
variable {c b : Cut G} {X : UDual G} {S : UDual G → Prop}

structure Fac (b c : Cut G) where
  f : b.H →ₜ* c.H
  eq : ∀ g, f (b.q g) = c.q g

def Fac.pull (f : Fac b c) (o : OnCut c X) : OnCut b X :=
  ⟨o.ρ.comp f.f.toMonoidHom, o.continuous.comp f.f.continuous, fun g => by
    change o.ρ (f.f _) = _
    rw [f.eq,o.eq]⟩

lemma Fac.detect (f : Fac b c) (hc : c.Detected S) (g)
    (h : ∀ X, S X → ∀ o : OnCut b X, o.ρ g = 1) : f.f g = 1 :=
  hc _ (fun X hx o => h X hx (f.pull o))

variable [CompactSpace G]

private lemma image_cut {A : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [IsLie A] (f : G →ₜ* A) :
    ∃ (c : Cut G) (p : c.H →ₜ* A), Function.Injective p ∧ ∀ g, p (c.q g) = f g := by
  let K := f.toMonoidHom.range
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_range f.continuous)
  have : IsCompactLie K := IsLie.isCompactLie _
  let c : Cut G := {
    H := K
    q := f.codRestrict K (fun g => ⟨g,rfl⟩)
    onto := by rintro ⟨_,g,rfl⟩; exact ⟨g,rfl⟩ }
  exact ⟨c,K.subtypeₜ,Subtype.val_injective,fun _ => rfl⟩

lemma exists_cut (hx : S X) :
    ∃ c : Cut G, c.Detected S ∧ Nonempty (OnCut c X) := by
  let q : G →ₜ* Units X.Mat :=
    ⟨X.ρ.toHomUnits, Units.isOpenEmbedding_val.isInducing.continuous_iff.mpr X.urep.continuous_ρ⟩
  obtain ⟨c,p,i,e⟩ := image_cut q
  let o : OnCut c X :=
    ⟨(Units.coeHom _).comp p.toMonoidHom, Units.continuous_val.comp p.continuous,
      fun g => congrArg Units.val (e g)⟩
  refine ⟨c, fun g h => i ?_,⟨o⟩⟩
  rw [map_one]
  exact Units.ext (h X hx o)

lemma with_cut (hc : c.Detected S) (hx : S X) :
    ∃ b : Cut G, b.Detected S ∧ Nonempty (Fac b c) ∧ Nonempty (OnCut b X) := by
  obtain ⟨d,hd,⟨o⟩⟩ := exists_cut hx
  obtain ⟨b,p,i,e⟩ := image_cut (c.q.prod d.q)
  let f : Fac b c := ⟨(ContinuousMonoidHom.fst ..).comp p, fun g => congrArg Prod.fst (e g)⟩
  let k : Fac b d := ⟨(ContinuousMonoidHom.snd ..).comp p, fun g => congrArg Prod.snd (e g)⟩
  refine ⟨b,fun g h => i ?_,⟨f⟩,⟨k.pull o⟩⟩
  rw [map_one]
  exact Prod.ext (f.detect hc g h) (k.detect hd g h)

variable [IsTopologicalGroup G] [T2Space G]

lemma cut_comp (c : Cut G) (x : c.H) (hx : x ∈ connectedComponent (1:c.H)) :
    ∃ g ∈ connectedComponent (1:G), c.q g = x := by
  suffices (c.q ⁻¹' {x} ∩ connectedComponent (1:G)).Nonempty by
    obtain ⟨g,h,k⟩ := this
    exact ⟨g,k,h⟩
  rw [connectedComponent_eq_iInter_isClopen]
  refine (isClosed_singleton.preimage c.q.continuous).isCompact.inter_iInter_nonempty _
    (fun i => i.property.1.isClosed) (fun s => ?_)
  let W := ⋂ i ∈ s, i.val
  have cw : IsClopen W := isClopen_biInter_finset (fun i _ => i.property.1)
  have m : (1:G) ∈ W := mem_iInter₂.mpr (fun i _ => i.property.2)
  have cp : IsClopen (c.q '' W) :=
    ⟨(cw.isClosed.isCompact.image c.q.continuous).isClosed,
      c.q.toMonoidHom.isOpenMap_of_sigmaCompact c.onto c.q.continuous W cw.isOpen⟩
  obtain ⟨g,a,h⟩ := cp.connectedComponent_subset (x:=1) ⟨1,m,map_one _⟩ hx
  exact ⟨g,h,a⟩

variable (G) in
structure Rose where
  A : Type
  [group : Group A]
  [top : TopologicalSpace A]
  [compactLie : IsCompactLie A]
  [conn : ConnectedSpace A]
  [simple : LieAlgebra.IsSimple ℝ (LieAlg A)]
  a : A →ₜ* G
  inj : Function.Injective a
  normal : ∀ g ∈ connectedComponent (1:G), ∃ u : A →ₜ* A,
    ∀ x, a (u x) = g * a x * g⁻¹

attribute [instance] Rose.group Rose.top Rose.compactLie Rose.conn Rose.simple

namespace Rose

open GroupTheory.Langlands

variable (R : Rose G)

def Moving (H : Set G) : Prop := ∃ x, R.a x ∉ H

def toCut (c : Cut G) := c.q.comp R.a

abbrev inc (c : Cut G) := LieAlg.map (R.toCut c)

def Visible (c : Cut G) : Prop := Function.Injective (R.inc c)

lemma stable (c : Cut G) : Stable (LinearMap.range (R.inc c).toLinearMap) := by
  let U := LinearMap.range (R.inc c).toLinearMap
  intro x y hy
  obtain ⟨z,rfl⟩ := hy
  change ⁅x,R.inc c z⁆ ∈ U
  have mem (h : c.H) (hh : h ∈ connectedComponent (1:c.H)) :
      Ad h (R.inc c z) ∈ U := by
    obtain ⟨g,hg,rfl⟩ := cut_comp c h hh
    obtain ⟨u,e⟩ := R.normal g hg
    refine ⟨LieAlg.map u z, ?_⟩
    change R.inc c _ = _
    refine eq_of_exp_smul (fun t => ?_)
    rw [← map_smul,← map_smul,exp_map,exp_map, ← map_smul,exp_Ad,← map_smul,exp_map]
    change c.q (R.a (u _)) = _
    rw [e,map_mul,map_mul,map_inv]
    rfl
  apply U.closed_of_finiteDimensional.mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_Ad_exp x (R.inc c z)))
  filter_upwards with t
  rw [slope_def_module]
  exact U.smul_mem _ (U.sub_mem (mem _ (exp_mem_connectedComponentOfOne _))
    (mem _ (exp_mem_connectedComponentOfOne _)))
omit [CompactSpace G] [IsTopologicalGroup G] [T2Space G] in
lemma inc_natural (f : Fac b c) (x) :
    LieAlg.map f.f (R.inc b x) = R.inc c x := by
  have : f.f.comp (R.toCut b) = R.toCut c := by ext x; exact f.eq _
  rw [inc, inc, ← this,map_comp]
  rfl

variable {R}

def Visible.p (v : R.Visible c) : Petal c.H R.A :=
  ⟨R.inc c,v,R.stable c⟩

omit [CompactSpace G] [IsTopologicalGroup G] [T2Space G] in
lemma Visible.finer (v : R.Visible c) (f : Fac b c) : R.Visible b := by
  intro x y h
  apply v
  rw [← R.inc_natural f, ← R.inc_natural f,h]

lemma bud [IdealLift.{0,0}] {U} (h : Bud U) :
    ∃ (R : Rose G) (v : R.Visible c), v.p.bed = U := by
  obtain ⟨A,cl,d,n,i,e⟩ := IdealLift.exists_simple_lift c.q c.onto _ h.simple_ideal
  have : LieAlgebra.IsSimple ℝ (LieAlg A) := h.simple _ i e
  let R : Rose G := {
    A := A
    a := A.subtypeₜ
    inj := Subtype.val_injective
    normal := by
      intro g hg
      let f : G →ₜ* G := ⟨(MulAut.conj g).toMonoidHom,
        (continuous_const.mul continuous_id).mul continuous_const⟩
      exact ⟨(f.comp A.subtypeₜ).codRestrict A (fun x =>
        ((Subgroup.mem_normalizer_iff.mp (n hg)) _).mp x.property),fun _ => rfl⟩ }
  exact ⟨R,i,SetLike.coe_injective e⟩

lemma cover [IdealLift.{0,0}] (N : Submodule ℝ (LieAlg c.H)) (z)
    (hc : ∀ x, Central x → ⟪x,z⟫ = 0)
    (h : ∀ (B : Rose G) (v : B.Visible c), (∀ x, v.p.up x ∈ N) ∨ v.p.down z = 0) :
    z ∈ N := by
  apply bud_cover N z hc
  intro U hu
  obtain ⟨B,v,rfl⟩ := bud hu
  rcases h B v with k|k
  · exact Or.inl (by rintro _ ⟨x,rfl⟩; exact k x)
  · exact Or.inr (v.p.down_zero.mp k)

lemma bed_map (v : R.Visible c) (f : Fac b c) :
    (v.finer f).p.bed.map (LieAlg.map f.f).toLinearMap = v.p.bed := by
  apply le_antisymm
  · rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨x,(R.inc_natural f x).symm⟩
  · rintro _ ⟨x,rfl⟩
    exact ⟨_, (v.finer f).p.mem x,R.inc_natural f x⟩

end Rose

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
