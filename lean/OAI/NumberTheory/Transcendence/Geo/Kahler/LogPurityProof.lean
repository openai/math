module

import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
import OAI.NumberTheory.Transcendence.Geo.Kahler.LogModel
import OAI.NumberTheory.Transcendence.Geo.Kahler.Scheme
import OAI.NumberTheory.Transcendence.Geo.Topos.Radjoint
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Geo.Log.ResidueSpec
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FilteredComparison
public import OAI.NumberTheory.Transcendence.Geo.Kahler.LogPurity
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Punctured

/-!
# Purity of the logarithmic complex

The last step: analytic normal crossings charts, then put together
log purity from residue isomorphisms, the punctured formula, and
filtered comparison, via Kähler purity on the closed strata.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open AlgebraicGeometry CategoryTheory
open Function Set Filter Topology

namespace LogOpen

open LogModel

lemma chart_for_coord {S T : Scheme.{0}} (f : T ⟶ S) {s : S.pt ℂ} {x : f.An s}
    {J : Type} (z : J → T.Raw)
    (h : f.Coord x.val.support (fun i => z i x.val.support))
    (hz : ∀ i, T.RegAt x.val.support (z i)) :
    ∃ (ι : Type) (_ : Finite ι) (e : Chart (f.An s) (ι → ℂ)) (g : J → ι),
      Injective g ∧ x ∈ e.source ∧ ∀ i p, e p (g i) = p.val.eval (z i) := by
  have := h.finite
  obtain ⟨t,ht,hc⟩ := h.exists_chart_raw
  have hw : ∀ i, T.RegAt x.val.support (Sum.elim z t i)
    | .inl i => hz i
    | .inr i => ht i
  have hc' : f.Chart x.val.support (fun i => Sum.elim z t i x.val.support) := by
    convert hc using 1
    funext i
    cases i <;> rfl
  obtain ⟨e,he,eq⟩ := hc'.exists_anChart (x := x) _ hw
  refine ⟨_,inferInstance,e,Sum.inl,Sum.inl_injective,he,fun i p => ?_⟩
  rw [eq]
  rfl

variable {K : Type} [Field K] (X : SNC K) (s : (Sp K).pt ℂ)

abbrev P : Logs (X.bar.pt s) := (X.analysis s).log
abbrev J : C(X.U.pt s,X.bar.pt s) := X.j.an s

lemma hol_j (y : X.U.pt s) : HolAt (J X s) y :=
  X.j.hom.regAt_an X.j.over y

abbrev φ : (P X s).Map (holLog (X.U.pt s)) (HolSheaf.map _ (hol_j X s)) :=
  (X.holJ s).arrow.toMap.log

lemma open_J : LogModel.IsOpen (J X s) := by
  intro h
  exact ⟨X.j.hom.anOpenChart X.j.over,X.j.hom.anOpenChart_source X.j.over,
    X.j.hom.coe_anOpenChart X.j.over⟩

variable {X s}

lemma support_iff {T : Scheme.{0}} (I : T.IdealSheafData) (p : T.pt ℂ) (z : T.Raw)
    (h : I.stalk p.support = Ideal.span {z p.support}) :
    p.support ∉ I.support ↔ p.eval z ≠ 0 := by
  rw [I.mem_support_iff_stalk_ne_top,h,not_ne_iff,Ideal.span_singleton_eq_top]
  exact (isUnit_map_iff p.evalOs _).symm.trans isUnit_iff_ne_zero

abbrev point (x : X.bar.pt s) := x.val.support
abbrev indices (x : X.bar.pt s) := X.active (point x)

abbrev alg (x : X.bar.pt s) := X.Label → X.family.total.M (point x)

def lift (x : X.bar.pt s) (u : alg x) (i : X.Label) : (P X s).M x :=
  (X.analysis s).unit.map x (u i)

lemma lift_alpha (x : X.bar.pt s) (u : alg x) (i) {z : X.bar.X.Raw}
    (hz : X.bar.X.RegAt (point x) z) (hu : X.family.total.α _ (u i) = z (point x)) :
    (P X s).α x (lift x u i) = holGerm x (fun p => p.val.eval z) :=
  ((X.analysis s).unit.comm x (u i)).trans
    ((congrArg ((X.bar.π.anHolMap s).stalk x) hu).trans (X.bar.π.anHolMap_apply hz))

def Generates (x : X.bar.pt s) (u : alg x) : Prop :=
  ∀ i ∈ indices x, (X.D i).stalk (point x) = Ideal.span {X.family.total.α _ (u i)}

lemma chart [LogSch.DivisorFacts] (x : X.bar.pt s) :
    ∃ u, Generates x u ∧ Charted (J X s) (indices x) (lift x u) := by
  let a (i : indices x) : Scheme.Hom.active (point x) X.D :=
    ⟨i,(X.mem_active ..).mp i.property⟩
  have ha : Function.Injective a := fun _ _ e =>
    Subtype.ext (congrArg (fun i : Scheme.Hom.active (point x) X.D => i.val) e)
  obtain ⟨z,hz⟩ := (X.snc.sncAt (point x)).exists_raw
  obtain ⟨hc,hx,_⟩ := hz.self_of_nhds
  obtain ⟨ι,_,e,g,hg,he,eq⟩ :=
    chart_for_coord X.bar.π (x := x) z hc (fun i => (hx i).1)
  choose m hm using fun i => X.boundary.exists_eqα (hx (a i)).2
  let u : alg x := fun i => if hi : i ∈ indices x then m ⟨i,hi⟩ else 1
  have hu (i : indices x) : X.family.total.α _ (u i) = z (a i) (point x) := by
    rw [show u i = m i from dite_eq_left i.property]
    exact hm i
  refine ⟨u,?_,ι,Fintype.ofFinite _,g ∘ a,e,hg.comp ha,he,?_,?_,?_⟩
  · intro i hi
    exact (hx (a ⟨i,hi⟩)).2.trans (congrArg (fun w => Ideal.span {w}) (hu ⟨i,hi⟩).symm)
  · intro i
    rw [comp_apply,eq]
    exact not_ne_iff.mp (mt (support_iff _ _ _ (hx (a i)).2).mpr (not_not_intro (a i).property))
  · refine ((X.bar.π.anSupport s).continuous.continuousAt.eventually hz).mono ?_
    rintro y ⟨_,hy,hy'⟩
    simp only [comp_apply,eq]
    refine ((X.j.mem_range_analytic_pt y).trans (X.range _)).trans ?_
    constructor
    · exact fun h i => (support_iff _ _ _ (hy (a i)).2).mp (h i)
    · intro h i hi
      let k : indices x := ⟨i,(X.mem_active ..).mpr (hy' i hi)⟩
      exact (support_iff _ _ _ (hy (a k)).2).mpr (h k) hi
  · intro i
    simp only [comp_apply, eq]
    exact lift_alpha x u i (hx _).1 (hu i)

variable {m : ℤ} {r : X.ResidueTuple s m}

def decomp (hr : X.IsResidue r) :
    Decomp X.Label (P := P X s) (weight X s) m where
  Z t := (X.stratum t.val).pt s
  compact t :=
    have : IsProper (X.stratum t.val).π := IsProjective.isProper _
    (X.stratum t.val).π.compactSpace_an s
  kahler t := Kahler.projective_kForm s (X.stratum t.val).π
  res := r
  closed := hr.closed
  partition := hr.partition

lemma compatible (hr : X.IsResidue r) {x : X.bar.pt s} {u : alg x} (hu : Generates x u) :
    (decomp hr).Compatible (indices x) (lift x u) where
  range t := hr.range t x
  residue i z _ t q e :=
    hr.normalized (p := x) (t := t) (q := q) e ⟨i.val,i.property.2⟩ u
      (fun _ h => hu _ (i.property.1 h)) z _ rfl

variable [FilteredComparison] (X s)

lemma opposed [LogSch.DivisorFacts] [SnPair.ResidueFacts] (calcP : Punctured.Calculation) :
    Opposed X s := by
  let := Fintype.ofFinite X.Label
  have := CManifold.metrizableSpace_of_lindelof (X.bar.pt s)
  have := (X.j.isEmbedding_pt s).metrizableSpace
  refine LogModel.opposed (I := X.Label) (φ X s) calcP (open_J X s) (weight X s)
    (X.logDiff s).weight_bot (X.logDiff s).weight_top ?_
  intro m
  obtain ⟨r,hr⟩ := SnPair.ResidueFacts.exists_isResidue X s m
  refine ⟨decomp hr,fun x => ?_⟩
  obtain ⟨u,hu,h⟩ := chart x
  exact ⟨_,_,h,compatible hr hu⟩

lemma qiso (h : Opposed X s) :
    (hol X s).rg.Qiso := by
  have q : (into X s).rg.Qiso :=
    ((geom X s).qiso_rg_Radjoint_iff _ _ (Form.sh_boundedBelow (X.U.pt s))).mp h.qi.rg
  have a := (FilteredComparison.full (X.U.pt s)).rg
  rw [← CxSh.Hom.rg_arrow] at a
  rw [into,CxSh.Arrow.rg_comp] at q
  exact a.cancel_left q

end LogOpen

attribute [local irreducible] CxSh.Arrow.rg CxSh.god

public theorem LogPurity.assemblyStep [FilteredComparison] [LogSch.DivisorFacts]
    [SnPair.ResidueFacts] (calcP : Punctured.Calculation) :
    LogPurity where
  opposed X s := LogOpen.opposed X s calcP
  qiso s X := LogOpen.qiso X.unop (Sp.pt s) (LogOpen.opposed _ _ calcP)

end OAI.NumberTheory.Transcendence.Analytic
