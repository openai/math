module

public import OAI.NumberTheory.Langlands.PointQuotient
public import OAI.NumberTheory.Langlands.PointSpectrum
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid

/-!
# Spectrum API for Lie motions and towers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith
open scoped Ac

namespace FundamentalCurve

variable {B : Base} [B.R.NeutralTensor]

namespace Tower

namespace Level
variable {T : Tower B} {L M : T.Level}

/-- Restriction of points down the tower. -/
def restrictSpec (_h : L ≤ M) (x : M.Spec) : L.Spec :=
  L.D.sub.restrictSpec M.D.sub x

@[fun_prop] theorem continuous_restrictSpec (h : L ≤ M) :
    Continuous (restrictSpec h) :=
  WireSys.Sub.continuous_restrictSpec ..

end Level

/-- From full level to all Lie level spectra at once. -/
def lieSpecs (T : Tower B) (x : (Level.full (T := T)).Spec) (q : LieQuotient T.K) :
    (Level.lie q).Spec :=
  Level.restrictSpec (Level.le_full _) x

/-- The inverse limit predicate on Lie level spectra. -/
def CompatibleSpecs (T : Tower B)
    (y : (q : LieQuotient T.K) → (Level.lie q).Spec) : Prop :=
  ∀ ⦃q r : LieQuotient T.K⦄ (h : q ≤ r),
    Level.restrictSpec (show Level.lie q ≤ Level.lie r from h) (y r) = y q

/-- Full spectrum homeomorphic to inverse limit via restriction. -/
structure SpecLimit (T : Tower B) : Prop where
  embedding : Topology.IsEmbedding T.lieSpecs
  range : Set.range T.lieSpecs = {y | T.CompatibleSpecs y}

end Tower

/-- Spectrum API for Lie levels, including skew transitions. -/
class HaveLieSpectrum : Prop extends HavePointCore, HaveRestricts where
  structureLie {B : Base} [B.R.NeutralTensor] [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} :
    m.IsLevel → m.D.Structured
  quotient {B : Base} [B.R.NeutralTensor] [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      [BorelSpace H] [IsCompactLie H]
      {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}
      {f : TimeGroup G →ₜ* TimeGroup H} :
    m.IsLevel → n.IsLevel → m.Transition n f →
      m.D.QuotientPoints n.D f.toMonoidHom

/-- Spectrum API also for towers. No second countability assumptions. -/
class HaveSpectrum : Prop extends HaveLieSpectrum where
  structured {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.Valid] (L : T.Level) :
    L.D.Structured
  of_le {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.Valid] {L M : T.Level} (h : L ≤ M) :
    M.D.QuotientPoints L.D (TimeGroup.map (Tower.Level.projOfLE h)).toMonoidHom
  proj {B : Base} [B.R.NeutralTensor] [B.Valid]
      {T : Tower B} [T.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G} :
    m.IsLevel → T.Proj m f → T.D.QuotientPoints m.D f.toMonoidHom
  limit {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid] :
    T.SpecLimit

end FundamentalCurve

open FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] [B.Valid]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
variable {m : PrimeMotion B.P G}

namespace ArithmeticIntersections.PrimeMotion

variable [HaveLieSpectrum]

theorem IsLevel.structured (hm : m.IsLevel) :
    m.D.Structured :=
  HaveLieSpectrum.structureLie hm

theorem Transition.quotientPoints
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      [BorelSpace H] [IsCompactLie H]
    {n : PrimeMotion B.P H} {f : TimeGroup G →ₜ* TimeGroup H}
    (hf : m.Transition n f) (hm : m.IsLevel) (hn : n.IsLevel) :
    m.D.QuotientPoints n.D f.toMonoidHom :=
  HaveLieSpectrum.quotient hm hn hf

end ArithmeticIntersections.PrimeMotion

namespace FundamentalCurve.Tower
variable [HaveSpectrum]

theorem specLimit (T : Tower B) [T.Valid] : T.SpecLimit := HaveSpectrum.limit T

variable {T : Tower B} [T.Valid]

theorem Proj.quotientPoints {f : T.Z →ₜ* TimeGroup G}
    (hf : T.Proj m f) (hm : m.IsLevel) :
    T.D.QuotientPoints m.D f.toMonoidHom :=
  HaveSpectrum.proj hm hf

namespace Level

theorem structured (L : T.Level) : L.D.Structured := HaveSpectrum.structured L

variable {L M N : T.Level}

theorem quotientPoints (h : L ≤ M) :
    M.D.QuotientPoints L.D (TimeGroup.map (projOfLE h)).toMonoidHom :=
  HaveSpectrum.of_le h

omit [B.Valid] [T.Valid] in
@[simp] theorem restrictSpec_refl (L : T.Level) :
    restrictSpec (L := L) le_rfl = id := HaveRestricts.refl _

theorem restrictSpec_trans (h : L ≤ M) (k : M ≤ N) (x : N.Spec) :
    restrictSpec h (restrictSpec k x) = restrictSpec (h.trans k) x :=
  HaveRestricts.trans (quotientPoints h).le (quotientPoints k).le x

/-- Restriction of nongeneric points. -/
def restrictPt (h : L ≤ M) (x : M.Pt) : L.Pt := (quotientPoints h).restrict x

theorem toPoint_restrictPt (h : L ≤ M) (x : M.Pt) :
    (restrictPt h x).toPoint = restrictSpec h x := rfl

@[fun_prop] theorem continuous_restrictPt (h : L ≤ M) :
    Continuous (restrictPt h) :=
  (quotientPoints h).continuous_restrict

theorem surjective_restrictPt (h : L ≤ M) :
    Function.Surjective (restrictPt h) :=
  (quotientPoints h).surjective_restrict

theorem restrictPt_smul (h : L ≤ M) (z : M.Z) (x : M.Pt) :
    restrictPt h (z • x) = TimeGroup.map (projOfLE h) z • restrictPt h x :=
  (quotientPoints h).smul z x

theorem restrictPt_fiber {h : L ≤ M} {x y : M.Pt} (e : restrictPt h x = restrictPt h y) :
    ∃ z, TimeGroup.map (projOfLE h) z = 1 ∧ z • x = y :=
  (quotientPoints h).fiber_restrict e

@[simp] theorem restrictPt_refl (L : T.Level) :
    restrictPt (L := L) le_rfl = id := by
  ext x X
  exact congrArg (fun y : L.Spec => y X) (congrFun (L.restrictSpec_refl) x)

theorem restrictPt_trans (h : L ≤ M) (k : M ≤ N) (x : N.Pt) :
    restrictPt h (restrictPt k x) = restrictPt (h.trans k) x :=
  WireSys.SubRightAct.Pt.injective (restrictSpec_trans h k x)

theorem wsp_restrictPt (h : L ≤ M) (x : M.Pt) {X} {p : B.R.wires.pred X} (hp : L.D.sub.mem p) :
    L.D.wsp (restrictPt h x) p = M.D.wsp x p :=
  M.structured.wsp_restrict L.structured (quotientPoints h).le rfl hp

theorem wspGap_restrictSpec (h : L ≤ M) (x : M.Spec) {X} {p q : B.R.wires.pred X}
    (hp : L.D.sub.mem p) (hq : L.D.sub.mem q) :
    L.D.wspGap (restrictSpec h x) p q = M.D.wspGap x p q :=
  M.structured.wspGap_restrictSpec L.structured (quotientPoints h).le x hp hq

open Filter

theorem restrictSpec_disjoint {S U : Set (full (T := T)).Spec}
    (hs : IsCompact S) (hu : IsCompact U) (d : Disjoint S U) :
    ∀ᶠ q : LieQuotient T.K in atTop,
      Disjoint (restrictSpec (le_full (lie q)) '' S) (restrictSpec (le_full (lie q)) '' U) := by
  let F (q : LieQuotient T.K) := restrictSpec (le_full (lie q))
  let V (q : LieQuotient T.K) := {p : _ × _ | F q p.1 ≠ F q p.2}
  have op q : IsOpen (V q) := isOpen_ne_fun ((continuous_restrictSpec _).comp continuous_fst)
    ((continuous_restrictSpec _).comp continuous_snd)
  have mo : Monotone V := by
    intro i j le p h e
    let l : lie i ≤ lie j := le
    apply h
    simp only [F,← restrictSpec_trans l (le_full (lie j))]
    exact congrArg _ e
  have sub : S ×ˢ U ⊆ ⋃ q, V q := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply Set.mem_iUnion.mpr
    change ∃ q, T.lieSpecs x q ≠ T.lieSpecs y q
    by_contra! e
    exact (Set.disjoint_left.mp d hx) ((T.specLimit.embedding.injective (funext e)).symm ▸ hy)
  obtain ⟨q,hq⟩ := (hs.prod hu).elim_directed_cover V op sub (directed_of_isDirected_le mo)
  filter_upwards [eventually_ge_atTop q] with r hr
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact mo hr (hq (show (x,y) ∈ S ×ˢ U from ⟨hx,hy⟩)) e.symm

open WireSys.SubRightAct.Pt in
theorem restrictPt_disjoint {S U : Set (full (T := T)).Pt}
    (hs : IsCompact S) (hu : IsCompact U) (d : Disjoint S U) :
    ∀ᶠ q : LieQuotient T.K in atTop,
      Disjoint (restrictPt (le_full (lie q)) '' S) (restrictPt (le_full (lie q)) '' U) := by
  have d' : Disjoint (toPoint '' S) (toPoint '' U) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact Set.disjoint_left.mp d hx ((injective e) ▸ hy)
  filter_upwards [restrictSpec_disjoint (hs.image continuous_toPoint)
    (hu.image continuous_toPoint) d'] with q hq
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
  exact Set.disjoint_left.mp hq ⟨x,⟨_,hx,rfl⟩,rfl⟩ ⟨y,⟨_,hy,rfl⟩,congrArg toPoint e⟩

end Level
end FundamentalCurve.Tower
end OAI.NumberTheory.Langlands
