module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkShines
public import OAI.NumberTheory.Transcendence.Geo.Betti.SheafLimit
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Geo.An.Proper
import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart

/-!
# Cohomology over shrinking probes

For a cell of proper families over the line, the cohomology of a
fiber is the colimit of cohomologies over shrinking neighborhoods.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

namespace QProbe

open Betti

abbrev space (U : Set ℂ) := SFT.anProbe (qProbe U)
abbrev fiber (z : ℂ) := SFT.anFunctor (Sp.qLine z)

def ev {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : fiber z ⟶ space U :=
  Functor.whiskerLeft _ (SpaceOver.ev (qProbe U) ⟨z,hz⟩ rfl)

def sub {U V : Set ℂ} (i : V ⊆ U) : space V ⟶ space U :=
  Functor.whiskerLeft _ (SpaceOver.probeMap (qProbe V) (qProbe U) (ContinuousMap.inclusion i)
    (fun _ => rfl))

abbrev incl {U : Set ℂ} {z : ℂ} (hz : z ∈ U) (Y) := ((ev hz).app Y).hom

variable [AnRegular] {U V : Set ℂ}

lemma regular_abs (Y : SchFT ℚ[X]) : BettiRegular (Y.X.pt ℂ) := by
  have : IsSFT (Sp.map (algebraMap ℚ ℚ[X])) := (SFT.aff ℚ ℚ[X]).sft
  let Z : SchFT ℚ := ⟨_, Y.π ≫ Sp.map (algebraMap ℚ ℚ[X])⟩
  let e : Z.pt (Sp.pt (algebraMap ℚ ℂ)) ≃ₜ Y.X.pt ℂ :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,Subsingleton.elim ..⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk _ }
  exact (Z.bettiRegular _).homeomorph e

lemma regular (h : IsOpen U) (Y : SchFT ℚ[X]) : BettiRegular ((space U).obj Y) :=
  (regular_abs Y).of_isOpenEmbedding
    ((((SFT.anOver _).obj Y).topCart_probeFst (qProbe U)).isOpenEmbedding_f
      (Sp.qLine.isOpenEmbedding.comp h.isOpenEmbedding_subtypeVal))

lemma sep (U : Set ℂ) (Y : SchFT ℚ[X]) : T2Space ((space U).obj Y) :=
  have : T2Space ((SpaceOver.forget _).obj ((SFT.anOver _).obj Y)) := (regular_abs Y).t2
  (((SFT.anOver _).obj Y).topCart_probeFst (qProbe U) |>.isEmbedding_f
    (Sp.qLine.isEmbedding.comp .subtypeVal)).t2Space

/-! ## Proper family -/

abbrev param (U : Set ℂ) (Y : SchFT ℚ[X]) : C((space U).obj Y,U) :=
  ⟨fun x => x.val.2,continuous_subtype_val.snd⟩

section
variable (Y : SchFT ℚ[X]) [IsProper Y.π] {z : ℂ}

omit [AnRegular] in
lemma param_proper (U : Set ℂ) : IsProperMap (param U Y) :=
  (((SFT.anOver _).obj Y).topCart_probeFst (qProbe U)).flip.isProperMap_f
    Y.π.isProperMap_pt

omit [AnRegular] [IsProper Y.π] in
lemma param_fiber (hz : z ∈ U) :
    param U Y ⁻¹' {(⟨z,hz⟩ : U)} ⊆ Set.range (incl hz Y) := by
  intro x hx
  have e : x.val.2 = ⟨z,hz⟩ := hx
  refine ⟨⟨x.val.1,?_⟩, Subtype.ext (Prod.ext rfl e.symm)⟩
  rw [show _ = qProbe U x.val.2 from x.prop,e]
  rfl

omit [AnRegular] in
lemma compact_fiber (z : ℂ) : CompactSpace ((fiber z).obj Y) :=
  Y.π.compactSpace_an (Sp.qLine z)

lemma embed (hz : z ∈ U) : IsEmbedding (incl hz Y) :=
  have := sep U Y
  have := compact_fiber Y z
  ((incl hz Y).continuous.isClosedEmbedding fun _ _ e =>
    Subtype.ext (congrArg (fun x => x.val.1) e)).isEmbedding

omit [AnRegular] in
lemma near (hU : U ∈ 𝓝 z) (O : Set ((space U).obj Y)) (ho : IsOpen O)
    (h : Set.range (incl (mem_of_mem_nhds hU) Y) ⊆ O) :
    ∃ V, V ∈ 𝓝 z ∧ ∃ i : V ⊆ U, Set.range ((sub i).app Y).hom ⊆ O := by
  have hf := (param_proper Y U).isClosedMap.eventually_nhds_fiber
    ⟨z, mem_of_mem_nhds hU⟩ (fun _ hx => ho.eventually_mem (h (param_fiber Y _ hx)))
  obtain ⟨ε,hp,hε⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨U ∩ Metric.ball z ε, Filter.inter_mem hU (Metric.ball_mem_nhds _ hp),
    Set.inter_subset_left, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact hε (param _ Y x).prop.2 _ rfl

abbrev res (A : Type) [AddCommGroup A] (n : ℤ) (i : V ⊆ U) :=
  (sheafMap A ((sub i).app Y).hom).H n

lemma eq_space {A : Type} [AddCommGroup A] {n : ℤ}
    (hU : U ∈ 𝓝 z) (hz : z ∈ U) {x y}
    (e : (sheafMap A (incl hz Y)).H n x = (sheafMap A (incl hz Y)).H n y) :
    ∃ V, V ∈ 𝓝 z ∧ ∃ i : V ⊆ U, res Y A n i x = res Y A n i y := by
  have := sep U Y
  have := compact_fiber Y z
  obtain ⟨O,ho,h,g⟩ := zero_near_compact A (incl hz Y) (embed Y hz) n (x-y)
    (by rw [map_sub, e, sub_self])
  obtain ⟨V,hV,i,hO⟩ := near Y hU O ho h
  exact ⟨V,hV,i,sub_eq_zero.mp ((map_sub _ _ _).symm.trans (g _ hO))⟩

abbrev Idx (z : ℂ) := OrderDual ↥(𝓝 z).sets
lemma shrink (z : ℂ) :
    Shrink (fun i : Idx z => (space i.1).obj Y) (fun _ _ e => (sub e).app Y)
      (fun i => incl (mem_of_mem_nhds i.2) Y) where
  compact := compact_fiber Y _
  separated i := sep _ _
  embed i := embed Y _
  near i O ho h := by
    obtain ⟨V,hV,e,r⟩ := near Y i.2 O ho h
    exact ⟨⟨V,hV⟩,e,r⟩

end

/-! ## Cell proximity -/

variable (W : Cell (SFT (Sp ℚ[X]))) (A : Type) [AddCommGroup A] (n : ℤ) {z : ℂ}

abbrev E (U : Set ℂ) := W.HSh (space U) A n
abbrev step (i : V ⊆ U) : E W A n U →+ E W A n V :=
  sheafCellMap W A n (sub i)
abbrev eval (hz : z ∈ U) : E W A n U →+ W.HSh (fiber z) A n :=
  sheafCellMap W A n (ev hz)

lemma limit (p : ∀ i, IsProper (W.X i).π) (z : ℂ) :
    IsDirectLimit.Add (fun {i j : Idx z} (e : i ≤ j) => step W A n (U := i.1) (V := j.1) e)
      (fun i => eval W A n (mem_of_mem_nhds i.2)) := by
  have : Nonempty (Idx z) := ⟨⟨Set.univ,Filter.univ_mem⟩⟩
  have : IsDirectedOrder (Idx z) := by
    constructor
    intro i j
    exact ⟨⟨_,Filter.inter_mem i.2 j.2⟩,Set.inter_subset_left,Set.inter_subset_right⟩
  exact cell_limit A (fun i : Idx z => space i.1) (fiber z)
    (fun _ _ e => sub e) (fun i => ev (mem_of_mem_nhds i.2))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) W (fun a => shrink _ _) n

lemma exists_lift (p : ∀ i, IsProper (W.X i).π) (x : W.HSh (fiber z) A n) :
    ∃ U ∈ 𝓝 z, ∃ hz : z ∈ U, ∃ y, eval W A n hz y = x := by
  obtain ⟨i,y,e⟩ := (limit W A n p z).surj x
  exact ⟨i.1,i.2,mem_of_mem_nhds i.2,y,e⟩

lemma eq_lift (p : ∀ i, IsProper (W.X i).π) (hU : U ∈ 𝓝 z) (hz : z ∈ U)
    {x y} (e : eval W A n hz x = eval W A n hz y) :
    ∃ V ∈ 𝓝 z, ∃ i : V ⊆ U, step W A n i x = step W A n i y := by
  obtain ⟨j,i,g⟩ := (limit W A n p z).eq (i := ⟨U,hU⟩) e
  exact ⟨j.1,j.2,i,g⟩

omit [AnRegular] in
lemma eval_step (i : V ⊆ U) (hz : z ∈ V) (x) :
    eval W A n hz (step W A n i x) = eval W A n (i hz) x := by
  unfold eval step sheafCellMap
  rw [← Sites.Map.restrict_comp_apply, ← Sites.preMap_comp]
  rfl

lemma zigs (h : IsOpen U) : W.Zigs (space U) A n :=
  W.zigs _ _ _ (regular h)

lemma zigs_fiber (z : ℂ) : W.Zigs (fiber z) A n :=
  W.zigs _ _ _ (fun Y => Y.bettiRegular (Sp.qLine z))

/-! ## Singular proximity -/

variable (R : Type) [Ring R]

abbrev evalB (hz : z ∈ U) :=
  W.evB R n (qProbe U) ⟨z,hz⟩ (s := Sp.qLine z) rfl

abbrev stepB (i : V ⊆ U) :=
  W.resB R n (qProbe V) (qProbe U) (ContinuousMap.inclusion i) (fun _ => rfl)

omit [AnRegular] in
lemma zig_eval (hz : z ∈ U) {x : W.HS (space U) R n} {y} (h : Cell.Zig x y) :
    Cell.Zig (evalB W n R hz x) (eval W R n hz y) :=
  h.nat (ev hz)

omit [AnRegular] in
lemma eval_stepB (i : V ⊆ U) (hz : z ∈ V) (x) :
    evalB W n R hz (stepB W n R i x) = evalB W n R (i hz) x :=
  W.evB_resB ..

lemma nearby (p : ∀ i, IsProper (W.X i).π)
    (hU : U ∈ 𝓝 z) (hV : V ∈ 𝓝 z) (hu : z ∈ U) (hv : z ∈ V)
    (x y) (e : evalB W n R hu x = evalB W n R hv y) :
    ∀ᶠ t in 𝓝 z, ∃ (h : t ∈ U) (k : t ∈ V), evalB W n R h x = evalB W n R k y := by
  obtain ⟨D,i,o,hz⟩ := mem_nhds_iff.mp (Filter.inter_mem hU hV)
  let Z := zigs W R n o
  have key {S : Set ℂ} (j : D ⊆ S) (w) :
      ∃ a : E W R n D, ∀ {t : ℂ} (ht : t ∈ D),
        (zigs_fiber W R n t).equiv (evalB W n R (j ht) w) = eval W R n ht a := by
    refine ⟨W.betSh _ _ _ (stepB W n R j w),fun ht => ?_⟩
    rw [← eval_stepB W n R j ht]
    exact ((zigs_fiber W R n _).betSh_eq ..).mpr (zig_eval W n R ht (Z.zig_betSh _))
  obtain ⟨a,ha⟩ := key (i.trans Set.inter_subset_left) x
  obtain ⟨b,hb⟩ := key (i.trans Set.inter_subset_right) y
  obtain ⟨_,h,j,g⟩ := eq_lift W R n p (o.mem_nhds hz) hz (x := a) (y := b)
    ((ha hz).symm.trans (by rw [e, hb hz]))
  filter_upwards [h] with t ht
  refine ⟨(i (j ht)).1,(i (j ht)).2,(zigs_fiber W R n t).equiv.injective ?_⟩
  rw [ha (j ht), hb (j ht), ← eval_step W R n j ht, ← eval_step W R n j ht, g]

end QProbe
end OAI.NumberTheory.Transcendence.MumfordTate.M
