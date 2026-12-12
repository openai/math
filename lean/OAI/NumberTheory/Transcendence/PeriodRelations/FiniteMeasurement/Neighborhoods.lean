module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Basic
public import OAI.NumberTheory.Transcendence.Geo.Betti.SheafLimit
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Geo.Point.Aff
import OAI.NumberTheory.Transcendence.Geo.Point.Rational
import OAI.NumberTheory.Transcendence.Lefschetz.SpaceCart

/-!
# Cohomology over shrinking probes

For a cell of proper families over the line, the cohomology of a
fiber is the colimit of cohomologies over shrinking neighborhoods.
Port of `MumfordTate.M.Mark.Proximity` to arbitrary coefficient ring of the line.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Margin

open Premeasurement

variable {k : Type} [CommRing k] (s : k →+* ℂ)

open Betti

abbrev space (U : Set ℂ) := SFT.anProbe (probe s U)
abbrev fiber (z : ℂ) := SFT.anFunctor (point s z)

def ev {U : Set ℂ} {z : ℂ} (hz : z ∈ U) : fiber s z ⟶ space s U :=
  Functor.whiskerLeft _ (SpaceOver.ev (probe s U) ⟨z,hz⟩ rfl)

def sub {U V : Set ℂ} (i : V ⊆ U) : space s V ⟶ space s U :=
  Functor.whiskerLeft _ (SpaceOver.probeMap (probe s V) (probe s U) (ContinuousMap.inclusion i)
    (fun _ => rfl))

abbrev incl {U : Set ℂ} {z : ℂ} (hz : z ∈ U) (Y) := ((ev s hz).app Y).hom

variable [AnRegular] {U V : Set ℂ}

section
omit [AnRegular]

def whole (Y : SchFT k[X]) : SchFT k :=
  have : IsSFT (Sp.map (algebraMap k k[X])) := (SFT.aff k k[X]).sft
  ⟨_, Y.π ≫ Sp.map (algebraMap k k[X])⟩

def coord (Y : SchFT k[X]) : C((whole Y).pt (Sp.pt s), ℂ) :=
  ⟨fun x => (Y.π.pt x.1).toRingHom X, Sp.continuous_toRingHom
    (Y.π.continuous_pt.comp continuous_subtype_val) _⟩

lemma identifies (Y : SchFT k[X]) (x : (whole Y).pt (Sp.pt s)) :
    Y.π.pt x.1 = point s (coord s Y x) := by
  have over : (Sp.map (algebraMap k k[X])).pt (Y.π.pt x.1) = Sp.pt s :=
    x.prop
  rw [Sp.map_pt] at over
  conv => lhs; rw [← Sp.pt_toRingHom (Y.π.pt x.1)]
  apply congrArg Sp.pt
  apply Polynomial.ringHom_ext
  · intro c; rw [coe_eval₂RingHom,eval₂_C]
    exact DFunLike.congr_fun (Sp.ptEquiv.symm.injective over) c
  · simp; rfl

lemma forgotten (Y : SchFT k[X]) (x : (space s U).obj Y) :
    (Sp.map (algebraMap k k[X])).pt (Y.π.pt x.1.1) = Sp.pt s := by
  have e : Y.π.pt x.1.1 = point s x.1.2 := x.prop
  rw [e,Premeasurement.point,Sp.map_pt,Sp.toRingHom_pt]
  congr 1; ext; simp [Polynomial.algebraMap_eq]

def forgetter (Y : SchFT k[X]) (U : Set ℂ) :
    C((space s U).obj Y, (whole Y).pt (Sp.pt s)) where
  toFun x := ⟨x.1.1, forgotten s Y x⟩
  continuous_toFun := continuous_subtype_val.fst.subtype_mk _

lemma coord_forgetter (Y : SchFT k[X]) (x : (space s U).obj Y) :
    coord s Y (forgetter s Y U x) = x.1.2 := by
  have e : Y.π.pt x.1.1 = point s x.1.2 := x.prop
  change (Y.π.pt x.1.1).toRingHom X = _
  rw [e,Premeasurement.point,Sp.toRingHom_pt]; simp

lemma zoned (Y : SchFT k[X]) (x : (space s U).obj Y) :
    forgetter s Y U x ∈ coord s Y ⁻¹' U := by
  rw [Set.mem_preimage,coord_forgetter]; exact x.1.2.prop

def zone (Y : SchFT k[X]) (U : Set ℂ) :
    (space s U).obj Y ≃ₜ (coord s Y ⁻¹' U) where
  toFun x := ⟨forgetter s Y U x, zoned s Y x⟩
  invFun y := ⟨⟨y.1.1,⟨_,y.prop⟩⟩, identifies ..⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Subtype.ext (coord_forgetter ..)))
  right_inv _ := rfl
  continuous_toFun := (forgetter s Y U).continuous.subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.subtype_val.prodMk
      (((coord s Y).continuous.comp continuous_subtype_val).subtype_mk _)).subtype_mk _

end

lemma regular (h : IsOpen U) (Y : SchFT k[X]) : BettiRegular ((space s U).obj Y) :=
  (((whole Y).bettiRegular _).of_isOpenEmbedding
    (h.preimage (coord s Y).continuous).isOpenEmbedding_subtypeVal).homeomorph (zone s Y U).symm

lemma sep (U : Set ℂ) (Y : SchFT k[X]) : T2Space ((space s U).obj Y) :=
  have := ((whole Y).bettiRegular (Sp.pt s)).t2
  (zone s Y U).isEmbedding.t2Space

/-! ## Proper family -/

abbrev param (U : Set ℂ) (Y : SchFT k[X]) : C((space s U).obj Y,U) :=
  ⟨fun x => x.val.2,continuous_subtype_val.snd⟩

section
variable (Y : SchFT k[X]) [IsProper Y.π] {z : ℂ}

omit [AnRegular] in
lemma param_proper (U : Set ℂ) : IsProperMap (param s U Y) :=
  (((SFT.anOver _).obj Y).topCart_probeFst (probe s U)).flip.isProperMap_f
    Y.π.isProperMap_pt

omit [AnRegular] [IsProper Y.π] in
lemma param_fiber (hz : z ∈ U) :
    param s U Y ⁻¹' {(⟨z,hz⟩ : U)} ⊆ Set.range (incl s hz Y) := by
  intro x hx
  have e : x.val.2 = ⟨z,hz⟩ := hx
  refine ⟨⟨x.val.1,?_⟩, Subtype.ext (Prod.ext rfl e.symm)⟩
  rw [show _ = probe s U x.val.2 from x.prop,e]
  rfl

omit [AnRegular] in
lemma compact_fiber (z : ℂ) : CompactSpace ((fiber s z).obj Y) :=
  Y.π.compactSpace_an (point s z)

lemma embed (hz : z ∈ U) : IsEmbedding (incl s hz Y) :=
  have := sep s U Y
  have := compact_fiber s Y z
  ((incl s hz Y).continuous.isClosedEmbedding fun _ _ e =>
    Subtype.ext (congrArg (fun x => x.val.1) e)).isEmbedding

omit [AnRegular] in
lemma near (hU : U ∈ 𝓝 z) (O : Set ((space s U).obj Y)) (ho : IsOpen O)
    (h : Set.range (incl s (mem_of_mem_nhds hU) Y) ⊆ O) :
    ∃ V, V ∈ 𝓝 z ∧ ∃ i : V ⊆ U, Set.range ((sub s i).app Y).hom ⊆ O := by
  have hf := (param_proper s Y U).isClosedMap.eventually_nhds_fiber
    ⟨z, mem_of_mem_nhds hU⟩ (fun _ hx => ho.eventually_mem (h (param_fiber s Y _ hx)))
  obtain ⟨ε,hp,hε⟩ := Metric.mem_nhds_iff.mp hf
  refine ⟨U ∩ Metric.ball z ε, Filter.inter_mem hU (Metric.ball_mem_nhds _ hp),
    Set.inter_subset_left, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact hε (param s _ Y x).prop.2 _ rfl

abbrev res (A : Type) [AddCommGroup A] (n : ℤ) (i : V ⊆ U) :=
  (sheafMap A ((sub s i).app Y).hom).H n

lemma eq_space {A : Type} [AddCommGroup A] {n : ℤ}
    (hU : U ∈ 𝓝 z) (hz : z ∈ U) {x y}
    (e : (sheafMap A (incl s hz Y)).H n x = (sheafMap A (incl s hz Y)).H n y) :
    ∃ V, V ∈ 𝓝 z ∧ ∃ i : V ⊆ U, res s Y A n i x = res s Y A n i y := by
  have := sep s U Y
  have := compact_fiber s Y z
  obtain ⟨O,ho,h,g⟩ := zero_near_compact A (incl s hz Y) (embed s Y hz) n (x-y)
    (by rw [map_sub, e, sub_self])
  obtain ⟨V,hV,i,hO⟩ := near s Y hU O ho h
  exact ⟨V,hV,i,sub_eq_zero.mp ((map_sub _ _ _).symm.trans (g _ hO))⟩

abbrev Idx (z : ℂ) := OrderDual ↥(𝓝 z).sets
lemma shrink (z : ℂ) :
    Shrink (fun i : Idx z => (space s i.1).obj Y) (fun _ _ e => (sub s e).app Y)
      (fun i => incl s (mem_of_mem_nhds i.2) Y) where
  compact := compact_fiber s Y _
  separated i := sep s _ _
  embed i := embed s Y _
  near i O ho h := by
    obtain ⟨V,hV,e,r⟩ := near s Y i.2 O ho h
    exact ⟨⟨V,hV⟩,e,r⟩

end

/-! ## Cell proximity -/

variable (W : Cell (SFT (Sp k[X]))) (A : Type) [AddCommGroup A] (n : ℤ) {z : ℂ}

abbrev E (U : Set ℂ) := W.HSh (space s U) A n
abbrev step (i : V ⊆ U) : E s W A n U →+ E s W A n V :=
  sheafCellMap W A n (sub s i)
abbrev eval (hz : z ∈ U) : E s W A n U →+ W.HSh (fiber s z) A n :=
  sheafCellMap W A n (ev s hz)

lemma limit (p : ∀ i, IsProper (W.X i).π) (z : ℂ) :
    IsDirectLimit.Add (fun {i j : Idx z} (e : i ≤ j) => step s W A n (U := i.1) (V := j.1) e)
      (fun i => eval s W A n (mem_of_mem_nhds i.2)) := by
  have : Nonempty (Idx z) := ⟨⟨Set.univ,Filter.univ_mem⟩⟩
  have : IsDirectedOrder (Idx z) := by
    constructor
    intro i j
    exact ⟨⟨_,Filter.inter_mem i.2 j.2⟩,Set.inter_subset_left,Set.inter_subset_right⟩
  exact cell_limit A (fun i : Idx z => space s i.1) (fiber s z)
    (fun _ _ e => sub s e) (fun i => ev s (mem_of_mem_nhds i.2))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) W (fun a => shrink s _ _) n

lemma exists_lift (p : ∀ i, IsProper (W.X i).π) (x : W.HSh (fiber s z) A n) :
    ∃ U ∈ 𝓝 z, ∃ hz : z ∈ U, ∃ y, eval s W A n hz y = x := by
  obtain ⟨i,y,e⟩ := (limit s W A n p z).surj x
  exact ⟨i.1,i.2,mem_of_mem_nhds i.2,y,e⟩

lemma eq_lift (p : ∀ i, IsProper (W.X i).π) (hU : U ∈ 𝓝 z) (hz : z ∈ U)
    {x y} (e : eval s W A n hz x = eval s W A n hz y) :
    ∃ V ∈ 𝓝 z, ∃ i : V ⊆ U, step s W A n i x = step s W A n i y := by
  obtain ⟨j,i,g⟩ := (limit s W A n p z).eq (i := ⟨U,hU⟩) e
  exact ⟨j.1,j.2,i,g⟩

omit [AnRegular] in
lemma eval_step (i : V ⊆ U) (hz : z ∈ V) (x) :
    eval s W A n hz (step s W A n i x) = eval s W A n (i hz) x := by
  unfold eval step sheafCellMap
  rw [← Sites.Map.restrict_comp_apply, ← Sites.preMap_comp]
  rfl

lemma zigs (h : IsOpen U) : W.Zigs (space s U) A n :=
  W.zigs _ _ _ (regular s h)

lemma zigs_fiber (z : ℂ) : W.Zigs (fiber s z) A n :=
  W.zigs _ _ _ (fun Y => Y.bettiRegular (point s z))

/-! ## Singular proximity -/

variable (R : Type) [Ring R]

abbrev evalB (hz : z ∈ U) :=
  W.evB R n (probe s U) ⟨z,hz⟩ (s := point s z) rfl

abbrev stepB (i : V ⊆ U) :=
  W.resB R n (probe s V) (probe s U) (ContinuousMap.inclusion i) (fun _ => rfl)

omit [AnRegular] in
lemma zig_eval (hz : z ∈ U) {x : W.HS (space s U) R n} {y} (h : Cell.Zig x y) :
    Cell.Zig (evalB s W n R hz x) (eval s W R n hz y) :=
  h.nat (ev s hz)

omit [AnRegular] in
lemma eval_stepB (i : V ⊆ U) (hz : z ∈ V) (x) :
    evalB s W n R hz (stepB s W n R i x) = evalB s W n R (i hz) x :=
  W.evB_resB ..

lemma nearby (p : ∀ i, IsProper (W.X i).π)
    (hU : U ∈ 𝓝 z) (hV : V ∈ 𝓝 z) (hu : z ∈ U) (hv : z ∈ V)
    (x y) (e : evalB s W n R hu x = evalB s W n R hv y) :
    ∀ᶠ t in 𝓝 z, ∃ (h : t ∈ U) (k : t ∈ V), evalB s W n R h x = evalB s W n R k y := by
  obtain ⟨D,i,o,hz⟩ := mem_nhds_iff.mp (Filter.inter_mem hU hV)
  let Z := zigs s W R n o
  have key {S : Set ℂ} (j : D ⊆ S) (w) :
      ∃ a : E s W R n D, ∀ {t : ℂ} (ht : t ∈ D),
        (zigs_fiber s W R n t).equiv (evalB s W n R (j ht) w) = eval s W R n ht a := by
    refine ⟨W.betSh _ _ _ (stepB s W n R j w),fun ht => ?_⟩
    rw [← eval_stepB s W n R j ht]
    exact ((zigs_fiber s W R n _).betSh_eq ..).mpr (zig_eval s W n R ht (Z.zig_betSh _))
  obtain ⟨a,ha⟩ := key (i.trans Set.inter_subset_left) x
  obtain ⟨b,hb⟩ := key (i.trans Set.inter_subset_right) y
  obtain ⟨_,h,j,g⟩ := eq_lift s W R n p (o.mem_nhds hz) hz (x := a) (y := b)
    ((ha hz).symm.trans (by rw [e, hb hz]))
  filter_upwards [h] with t ht
  refine ⟨(i (j ht)).1,(i (j ht)).2,(zigs_fiber s W R n t).equiv.injective ?_⟩
  rw [ha (j ht), hb (j ht), ← eval_step s W R n j ht, ← eval_step s W R n j ht, g]

lemma exists_liftB (p : ∀ i, IsProper (W.X i).π)
    (x : W.HS (fiber s z) R n) :
    ∃ U ∈ 𝓝 z, ∃ hz : z ∈ U, ∃ y, evalB s W n R hz y = x := by
  obtain ⟨U,hU,hz,y,hy⟩ := exists_lift s W R n p (W.betSh _ _ _ x)
  obtain ⟨V,i,o,h⟩ := mem_nhds_iff.mp hU
  have Z := zigs s W R n o
  refine ⟨V,o.mem_nhds h,h,W.shBet _ _ _ (step s W R n i y), ?_⟩
  have e := zig_eval s W n R h (Z.zig_shBet (step s W R n i y))
  rw [eval_step,hy] at e
  exact (zigs_fiber s W R n z).equiv.injective (((zigs_fiber s W R n z).betSh_eq ..).mpr e)

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.Margin
