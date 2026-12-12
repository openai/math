module

public import OAI.NumberTheory.Transcendence.Geo.TopSite.SoftMetrizable
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSoft
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDiagram
public import OAI.NumberTheory.Transcendence.Geo.Kahler.Punctured
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Germs of punctured classes in derived pushforward

Classes of smooth forms on inverse images of neighborhoods compute the
stalk of derived pushforward. If we have a neighborhood basis with
punctured-polydisc cohomology as above, we conclude on the stalk.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Punctured

open TopologicalSpace Function Form CxSh
open scoped ComplexConjugate

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots Y]

abbrev smooth (Y : Type) [TopologicalSpace Y] [Plots Y] := (sh Y).cx

abbrev conjugate (Y : Type) [TopologicalSpace Y] [Plots Y] :
    (smooth Y).Hom (smooth Y) :=
  (shBar (X := Y)).cxHom

variable (j : Geom (TopSite Y) (TopSite X))

abbrev derived := j.Rpush (smooth Y)
abbrev derivedConj : (derived j).Hom (derived j) := (conjugate Y).Rpush j

/-- Open preimage. -/
abbrev pre (U : Opens X) : Opens Y := ⟨j ⁻¹' U,U.isOpen.preimage j.continuous⟩

omit [Plots Y] in
lemma pre_mono : Monotone (pre j) := fun _ _ h _ hy => h hy

abbrev source (U : Opens X) := cx Y (pre j U)

def toSections (U : Opens X) :
    source j U ⟶ₖ (smooth Y).sectionCx (j.overSh U) :=
  toSection _ _ (fun y h => (germHom (show y ∈ pre j U from h.down)).cx)
    (fun _ a V s _ =>
      (good_germHom a.val).res (show V ≤ pre j U from fun y hy => (s y ⟨hy⟩).down).hom)

lemma sections_bijective (U : Opens X) (i) :
    Bijective ((toSections j U).f i) := by
  constructor
  · intro a b e
    exact val_injective (ext_germ fun y hy =>
      congrArg (fun z => (((smooth Y).sectionEval (j.overSh U) y ⟨hy⟩).f i z).val) e)
  · intro z
    let s (y) (h : (TopSite X).ptOver U (j y)) := ((smooth Y).sectionEval (j.overSh U) y h).f i z
    have hs : (sh Y).sheets.Good (U := pre j U) (fun y h => (s y h).val) :=
      z.map (TopSite.over_good j U (V := pre j U) (fun _ h => h))
    obtain ⟨a,ha⟩ := good_iff.mp hs
    have hd : a.HasDeg i := hasDeg_of_germ fun y hy => (ha y ⟨hy⟩).symm ▸ (s y ⟨hy⟩).property
    exact ⟨⟨a,hd⟩,section_ext fun y h => GA.Piece.ext (ha y h)⟩

variable {U V : Opens X} {x : X} {i : ℤ}

def ordinary (h : x ∈ U) : source j U ⟶ₖ (j.pushCx (smooth Y)).stalk x :=
  (j.pushCxGerm _ ⟨h⟩).comp (toSections j U)

/-- Smooth form to the stalk of the derived pushforward. -/
def classMap (h : x ∈ U) : source j U ⟶ₖ (derived j).stalk x :=
  ((j.pushToR _).app x).comp (ordinary j h)

lemma sections_res (le : V ≤ U) :
    (toSections j V).comp (restrCx (pre_mono j le)) =
      ((smooth Y).res (j.overHom le.hom)).comp (toSections j U) :=
  Cx.Hom.ext fun _ a => section_ext fun y h => GA.Piece.ext
    (germ_restr (pre_mono j le) (x := y) h.down a.val)

lemma classMap_res (le : V ≤ U) (h : x ∈ V) :
    (classMap j h).comp (restrCx (pre_mono j le)) = classMap j (le h) := by
  unfold classMap ordinary
  rw [Cx.Hom.comp_assoc,Cx.Hom.comp_assoc,sections_res j le]
  exact congrArg _ (Cx.Hom.ext fun _ a => j.pushCxGerm_res _ le.hom ⟨h⟩ _
    ((toSections j U).f _ a))

lemma classMap_res_H (le : V ≤ U) (h : x ∈ V) (a) :
    (classMap j h).H i ((restrCx (pre_mono j le)).H i a) =
      (classMap j (le h)).H i a := by
  rw [← classMap_res j le h,Cx.Hom.comp_H]
  rfl

lemma ordinary_bar (h : x ∈ U) :
    (((conjugate Y).push j).app x).comp (ordinary j h) =
      (ordinary j h).comp barCx := by
  refine Cx.Hom.ext fun i a => ((conjugate Y).push_germ j ⟨h⟩ i
    ((toSections j U).f i a)).trans ?_
  exact congrArg ((j.pushCxGerm (smooth Y) (q := x) (U := U) ⟨h⟩).f i)
    (show _ = (toSections j U).f i (barCx.f i a) from
      section_ext fun y w => GA.Piece.ext (stalkBar_germ (x := y) w.down a.val))

lemma classMap_bar (h : x ∈ U) :
    ((derivedConj j).app x).comp (classMap j h) =
      (classMap j h).comp barCx := by
  unfold derivedConj classMap
  rw [← Cx.Hom.comp_assoc, ← Hom.comp_app, ← Hom.pushToR, Hom.comp_app,
    Cx.Hom.comp_assoc, ordinary_bar, Cx.Hom.comp_assoc]

lemma Radjoint_eq {L : CxSh (TopSite X)}
    (u : L.Arrow (smooth Y)) (h : x ∈ U)
    {s} (hs : (L.sheets i).Good (U := U) s)
    {α : Form Y (pre u.base U)} (hd : α.HasDeg i)
    (he : ∀ y (hy : u.base y ∈ U),
      ((u.app y).f i (s _ ⟨hy⟩)).val =
        germ (show y ∈ pre u.base U from hy) α) :
    ((u.base.Radjoint u rfl).app x).f i (s x ⟨h⟩) =
      (classMap u.base h).f i ⟨α,hd⟩ := by
  change ((u.base.pushToR _).app x).f i
      (((u.base.adjoint u rfl).app x).f i (s x ⟨h⟩)) =
    ((u.base.pushToR _).app x).f i ((ordinary u.base h).f i ⟨α,hd⟩)
  apply congrArg
  let t := Sheets.mkSec _ _ ((u.base.adjoint u rfl).map i hs)
  suffices e : u.base.fromPushSec (a := (smooth Y).sheets i) t =
      (toSections u.base U).f i ⟨α,hd⟩ from
    (u.base.pushGerm_fromPushSec (q := x) ⟨h⟩ t).symm.trans (congrArg _ e)
  apply Sheets.Hom.ext
  funext y w
  have congr (v : L.Arrow (smooth Y)) (e : v = u) : HEq (v.app y) (u.app y) := by cases e; rfl
  have key := congr _ (u.base.counit_adjoint u rfl)
  exact Eq.trans (Cx.Hom.congr_f (eq_of_heq key) (s _ w)) (GA.Piece.ext (he y w.down))

lemma Radjoint_cl {L : CxSh (TopSite X)}
    (u : L.Arrow (smooth Y)) (h : x ∈ U)
    {s} (hs : (L.sheets i).Good (U := U) s) (hc : (L.stalk x).Cycle (s x ⟨h⟩))
    {α : Form Y (pre u.base U)} (hd : α.HasDeg i) (ha : d α = 0)
    (he : ∀ y (hy : u.base y ∈ U),
      ((u.app y).f i (s _ ⟨hy⟩)).val =
        germ (show y ∈ pre u.base U from hy) α) :
    ((u.base.Radjoint u rfl).app x).H i ((L.stalk x).cl (s x ⟨h⟩)) =
      (classMap u.base h).H i (cls i α) := by
  let z : (source u.base U).E i := ⟨α,hd⟩
  change _ = (classMap u.base h).H i (cls i (val z))
  rw [Cx.Hom.H_cl _ hc,cls_val,Cx.Hom.H_cl _ ((Form.cycle_iff z).mpr ha)]
  exact congrArg _ (Radjoint_eq u h hs hd he)

section
variable [MetrizableSpace Y] [HasBump Y]

lemma qi : (j.pushToR (smooth Y)).Qiso := by
  let : ParacompactSpace Y := by let := metrizableSpaceMetric Y; infer_instance
  exact (Form.soft Y).qiso_pushToR
    ⟨0,fun _ => CDGA.isGE_zero _ Form.stalk_nonneg⟩ j

omit [MetrizableSpace Y] [HasBump Y] in
lemma sections_qiso (U) : (toSections j U).Qiso :=
  Cx.Hom.qiso_of_bijective _ (sections_bijective j U)

lemma classMap_surj (a : ((derived j).stalk x).H i) :
    ∃ (U : Opens X) (h : x ∈ U), ∃ b, (classMap j h).H i b = a := by
  obtain ⟨a,rfl⟩ := (qi j x i).2 a
  obtain ⟨U,h,b,rfl⟩ := j.pushCxGerm_H_surj _ _ a
  obtain ⟨b,rfl⟩ := (sections_qiso j U i).2 b
  exact ⟨U,h.down,b, by simp only [classMap,ordinary,Cx.Hom.comp_H,AddMonoidHom.comp_apply]⟩

lemma classMap_inj (h : x ∈ U) {a b} (e : (classMap j h).H i a = (classMap j h).H i b) :
    ∃ (V : Opens X) (le : V ≤ U), x ∈ V ∧
      (restrCx (pre_mono j le)).H i a = (restrCx (pre_mono j le)).H i b := by
  simp only [classMap,ordinary,Cx.Hom.comp_H,AddMonoidHom.comp_apply] at e
  obtain ⟨V,hv,r,-,he⟩ := (j.pushCxGerm_H_eq ..).mp ((qi j x i).1 e)
  refine ⟨V,r.le,hv.down,(sections_qiso j V i).1 ?_⟩
  have he' (a) := Cx.Hom.congr_H (sections_res j r.le) (i := i) a
  simp only [Cx.Hom.comp_H,AddMonoidHom.comp_apply] at he'
  rw [he',he']
  exact he

end

variable {I : Type} [LinearOrder I] {S : Finset I} {m : ℤ}

abbrev restrict (le : V ≤ U) (t : I → Form Y (pre j U)) :=
  fun i => restr (pre_mono j le) (t i)

def period (h : x ∈ U) (t : I → Form Y (pre j U))
    (s : Powers S m) (z : ℂ) : ((derived j).stalk x).H m :=
  (classMap j h).H m (z • gen t s)

variable {j} {t : I → Form Y (pre j U)}

lemma restrict_gen (ht : ∀ i ∈ S, d (t i) = 0)
    (le : V ≤ U) (s : Powers S m) (z : ℂ) :
    (restrCx (pre_mono j le)).H m (z • gen t s) = z • gen (restrict j le t) s := by
  rw [(restrCx_linear _).H_smul,gen_restr ht]

lemma period_restrict (ht : ∀ i ∈ S, d (t i) = 0)
    (le : V ≤ U) (h : x ∈ V) (s : Powers S m) (z : ℂ) :
    period j h (restrict j le t) s z = period j (le h) t s z := by
  rw [period, ← restrict_gen ht, classMap_res_H]
  rfl

variable [Fintype I]

/-- Dlog generators with explicit coefficients give additive
coordinates on the cohomology stalk, compatible with conjugation. -/
structure Coordinates (j : Geom (TopSite Y) (TopSite X)) (S : Finset I)
    (h : x ∈ U) (t : I → Form Y (pre j U)) (m : ℤ) : Prop where
  bijective : Bijective (fun v : Powers S m → ℂ => ∑ s, period j h t s (v s))
  bar (s : Powers S m) (z : ℂ) :
    ((derivedConj j).app x).H m (period j h t s z) =
      period j h t s (Cx.sign m • conj z)

lemma bar_period (h : x ∈ U) (ht : Basis S t m) (s : Powers S m) (z : ℂ) :
    ((derivedConj j).app x).H m (period j h t s z) =
      period j h t s (Cx.sign m • conj z) := by
  have e := Cx.Hom.congr_H (classMap_bar j h) (z • gen t s)
  simp only [Cx.Hom.comp_H,AddMonoidHom.comp_apply] at e
  rw [period,e,barCx_semilinear.H_smul,ht.conj,smul_comm (conj z),← smul_assoc]
  rfl

lemma coordinates [MetrizableSpace Y] [HasBump Y]
    (h : x ∈ U) (ht : ∀ i ∈ S, d (t i) = 0)
    (cof : ∀ V : Opens X, x ∈ V → ∃ (D : Opens X) (le : D ≤ U),
      x ∈ D ∧ D ≤ V ∧ Basis S (restrict j le t) m) :
    Coordinates j S h t m where
  bar s z := by
    obtain ⟨D,l,hD,-,b⟩ := cof U h
    simp only [← period_restrict ht l hD]
    exact bar_period hD b s z
  bijective := by
    constructor
    · intro a b e
      simp only [period, ← map_sum] at e
      obtain ⟨V,l,hV,e⟩ := classMap_inj j h e
      obtain ⟨D,le,-,lv,B⟩ := cof V hV
      have e' := congrArg ((restrCx (pre_mono j lv)).H m) e
      simp only [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,restrCx_comp] at e'
      simp only [map_sum,restrict_gen ht le] at e'
      exact B.bijective.1 e'
    · intro y
      obtain ⟨V,hV,a,rfl⟩ := classMap_surj j y
      obtain ⟨D,le,hD,lv,B⟩ := cof V hV
      obtain ⟨v,e⟩ := B.bijective.2 ((restrCx (pre_mono j lv)).H m a)
      refine ⟨v,?_⟩
      simp only [← period_restrict ht le hD]
      simp only [period, ← map_sum]
      exact (congrArg _ e).trans (classMap_res_H j lv hD a)

open Set Topology

lemma coordinates_of_chart [MetrizableSpace Y] [HasBump Y] [Plots X]
    (calcP : Calculation) (h : x ∈ U)
    (hj : Nonempty Y → ∃ c : Chart Y X, c.source = univ ∧ (c : Y → X) = j)
    {ι : Type} [Fintype ι] {f : S → ι}
    (e : Chart X (ι → ℂ)) (hf : Injective f)
    (hx : x ∈ e.source) (hz : ∀ i, e x (f i) = 0)
    (hr : ∀ᶠ b in 𝓝 x, b ∈ range j ↔ ∀ i, e b (f i) ≠ 0)
    (ht : ∀ i : S, IsDlog (t i) (fun y => e (j y) (f i))) :
    Coordinates j S h t m := by
  refine coordinates h (fun i hi => (ht ⟨i,hi⟩).closed) (fun V hV => ?_)
  have near : ∀ᶠ z in 𝓝 (e x), z ∈ e.target ∧ e.symm z ∈ U ∧ e.symm z ∈ V ∧
      (e.symm z ∈ range j ↔ ∀ i, z (f i) ≠ 0) := by
    rw [← e.map_nhds_eq hx, Filter.eventually_map]
    filter_upwards [hr,e.open_source.eventually_mem hx,U.isOpen.eventually_mem h,
      V.isOpen.eventually_mem hV] with b hb hb' hu hv
    rw [e.left_inv hb']
    exact ⟨e.map_source hb',hu,hv,hb⟩
  obtain ⟨r,hp,sub⟩ := Metric.mem_nhds_iff.mp near
  let g := (e.symm.restr (Metric.ball (e x) r)).symm
  have tg : g.target = Metric.ball (e x) r := by
    rw [RegChart.symm_target, RegChart.restr_source,Metric.isOpen_ball.interior_eq]
    exact inter_eq_self_of_subset_right fun _ h => (sub h).1
  let D : Opens X := ⟨g.source,g.open_source⟩
  have le : D ≤ U ⊓ V := by
    intro b hb
    have h' := (sub (tg ▸ (g.map_source hb))).2
    rw [← g.left_inv hb]
    exact ⟨h'.1,h'.2.1⟩
  have hD : x ∈ D := by
    rw [← e.left_inv hx]
    exact g.map_target (by rw [tg]; exact Metric.mem_ball_self hp)
  refine ⟨D,le.trans inf_le_left,hD,le.trans inf_le_right,?_⟩
  obtain ⟨c,cs,ce⟩ := hj (by
    let z (i : ι) := e x i + Complex.ofReal (r/2)
    have hn : z ∈ Metric.ball (e x) r := (dist_pi_lt_iff hp).mpr fun i => by
      simp [z,hp,abs_of_pos]
    obtain ⟨y,_⟩ := (sub hn).2.2.2.mpr (fun i => by unfold z; rw [hz,zero_add]; exact_mod_cast (half_pos hp).ne')
    exact ⟨y⟩)
  have ct : c.target = range j := by
    rw [← ce]
    exact eq_of_subset_of_subset (fun _ h => ⟨_,c.right_inv h⟩)
      (range_subset_iff.mpr fun y => c.map_source (by rw [cs]; trivial))
  refine calcP (c.trans g) hf hz hp ?_ ?_ ?_ m
  · rw [RegChart.trans_source,cs,univ_inter,ce]; rfl
  · rw [RegChart.trans_target,tg,ct]
    exact Set.ext fun z => and_congr_right fun hz => (sub hz).2.2.2
  · intro i
    refine ((ht i).restr (pre_mono j (le.trans inf_le_left))).congr ?_
    intro y _
    exact congrArg (fun x => e x (f i)) (congrFun ce y).symm

end OAI.NumberTheory.Transcendence.Analytic.Punctured
