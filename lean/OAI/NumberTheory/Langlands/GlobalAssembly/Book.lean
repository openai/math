module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
public import OAI.NumberTheory.Langlands.GlobalBasic
public import OAI.NumberTheory.Langlands.Hom

import OAI.NumberTheory.Langlands.TraceNormProperties
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower

/-!
# Motion ledgers
-/

public section
noncomputable section

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

theorem continuous_extend {D W C : Type} [TopologicalSpace D] [TopologicalSpace W]
    [TopologicalSpace C] [Group D] [Group W] [IsTopologicalGroup W]
    {f : D →ₜ* W} (h : IsOpenEmbedding f) {g : D → C} (c : Continuous g) (z : C) :
    Continuous (Function.extend f g (fun _ => z)) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y,rfl⟩ := hx
    rw [← h.continuousAt_iff, show _ ∘ _ = _ from funext (h.injective.extend_apply _ _)]
    exact c.continuousAt
  · have cp : IsClosed (Set.range f) :=
      f.toMonoidHom.range.isClosed_of_isOpen h.isOpen_range
    exact continuousAt_const.congr (eventually_of_mem (cp.isOpen_compl.mem_nhds hx) fun _ hy =>
      (Function.extend_apply' g (fun _ => z) _ hy).symm)

/-- A class family with a choice of wanted levels. -/
structure Book (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    extends ClassFamily K where
  wants {F : GObj} : Posn F → Prop
  high {F : GObj} (f : High F) : wants f.toArrow

abbrev inc (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] (i : Posn F) :=
  ZF.subtype K i.toClosureHom

theorem over_iff (i : Posn F) (x : TimeGroup K) :
    x ∈ overAt (TimeGroup.gal K) i ↔ x ∈ Set.range (inc K i) :=
  (ZF.mem_range_subtype_iff K _ _).symm

variable (C : Book K)

@[expose] def Book.ledger : Ledger (TimeGroup K) where
  gal := TimeGroup.gal K
  mark i := Function.extend (inc K i) (C.cl i.toClosureHom) (fun _ => 1)
  continuous i := continuous_extend (ZF.subtype_isOpenEmbedding K _) (C.cl _).continuous 1
  mul := by
    intro F i x y hx hy
    obtain ⟨x,rfl⟩ := (over_iff _ _).mp hx
    obtain ⟨y,rfl⟩ := (over_iff _ _).mp hy
    have inj : Function.Injective (inc K i) := ZF.subtype_injective K _
    rw [← map_mul,inj.extend_apply,inj.extend_apply,inj.extend_apply,map_mul]
  wants := C.wants
  high := C.high

theorem Book.over_iff (i : Posn F) (x) :
    x ∈ C.ledger.over i ↔ x ∈ Set.range (inc K i) := GlobalAssembly.over_iff i x

theorem Book.mark (i : Posn F) (x) :
    C.ledger.mark i (inc K i x) = C.cl i.toClosureHom x :=
  (ZF.subtype_injective K i.toClosureHom).extend_apply (C.cl _) (fun _ => 1) x

@[expose] def Book.Norm : Prop :=
  ∀ {F E : GObj} {i : Posn F} {j : Posn E}, C.wants i → C.wants j →
    ∀ (a : MotionArc K i.toClosureHom j.toClosureHom) (x),
      C.cl _ (a.map x) = IdeleClass.norm a.f.base (C.cl _ x)

theorem subtype_incl {i : Posn F} {j : Posn E} (g : ClosureHom F E)
    (h : g.comp i.toClosureHom = j.toClosureHom) (x) :
    inc K i ((MotionArc.incl K g h).map x) = inc K j x := by
  refine ((MotionArc.incl K g h).subtype_map x).trans ?_
  change 1 * _ * 1⁻¹ = _
  rw [one_mul, inv_one, mul_one]

variable {C}

theorem Book.Norm.coherent (h : C.Norm) : C.ledger.Coherent := by
  intro F E i j wi wj g eq x hx
  obtain ⟨y,rfl⟩ := (C.over_iff ..).mp hx
  rw [C.mark,← subtype_incl g.toClosureHom (i := i) (congrArg Arrow.toClosureHom eq), C.mark]
  exact h wi wj _ _

theorem twist (f : High F) (σ : AbsGal ℚ) :
    ∃ j : ClosureHom F F, (j.comp f.toClosureHom).comp (.auto σ) = f.toClosureHom ∧
      j.base.comp (f.q σ).toRingHom = .id F := by
  let g := f.toClosureHom.comp (.auto σ⁻¹)
  obtain ⟨j,hj⟩ := f.exists_factor f.fin g (by
    rintro _ ⟨τ,rfl⟩
    rw [← f.one_iff]
    change f.q (g.galMap τ) = 1
    rw [ClosureHom.comp_galMap_apply,ClosureHom.auto_galMap_apply,map_mul,map_mul,
      (f.one_iff _).mpr (show f.galMap τ ∈ f.range from ⟨_,rfl⟩),mul_one,map_inv,
      inv_mul_cancel])
  refine ⟨j,?_,?_⟩
  · rw [hj,ClosureHom.comp_assoc,← ClosureHom.auto_mul,inv_mul_cancel]
    rfl
  ext x
  change j.base (f.q σ x) = x
  apply (g.emb g.finite).injective
  rw [f.emb_of_comp f.fin _ _ _ hj]
  change f.emb _ (f.res _ _ _ _) = _
  rw [f.emb_res]
  apply g.bar.injective
  rw [g.bar_emb,ClosureHom.comp_bar,RingHom.comp_apply,ClosureHom.auto_bar_apply]
  rw [show σ⁻¹ (σ (f.emb f.fin x)) = _ from σ.symm_apply_apply _, f.bar_emb]

theorem Book.Norm.rich (h : C.Norm) : C.ledger.Rich where
  onto f := f.onto.comp (TimeGroup.gal_surjective K)
  conj := by
    intro F f x y hy
    obtain ⟨z,rfl⟩ := (C.over_iff ..).mp hy
    let σ := TimeGroup.gal K x
    let g := (f.q σ).toRingHom
    obtain ⟨j,hj,hg⟩ := twist f σ
    let a : MotionArc K f.toClosureHom f.toClosureHom := ⟨j,x.2,hj⟩
    have eq : inc K f.toArrow (a.map z) = x * inc K f.toArrow z / x :=
      (a.subtype_map z).trans (by
        rw [div_eq_mul_inv]
        refine Prod.ext ?_ rfl
        change 1 * z.1 * 1⁻¹ = x.1 * z.1 * x.1⁻¹
        rw [mul_comm x.1,mul_assoc _ x.1,mul_inv_cancel,one_mul,inv_one])
    rw [← eq,C.mark,C.mark,h (C.high f) (C.high f),classAct_apply]
    change IdeleClass.norm j.base _ = IdeleClass.map g _
    have e : j.base.degree = 1 :=
      RingHom.degree_eq_one_iff.mpr (fun y => ⟨g y, DFunLike.congr_fun hg y⟩)
    generalize C.cl _ z = c
    have m : IdeleClass.map j.base (IdeleClass.map g c) = c := by
      rw [← IdeleClass.map_comp, hg, IdeleClass.map_id]
    exact (congrArg (IdeleClass.norm j.base) m).symm.trans
      ((IdeleClass.norm_map _ _).trans (by rw [e,pow_one]))

end OAI.NumberTheory.Langlands.GlobalAssembly
