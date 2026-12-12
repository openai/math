module

import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PureTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.AmplificationBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# Enough venues

* Separable hull lemma for W-spaces
* The ample target `Delta`; it is pure as soon as every venue is pure
* Transfer to hosts
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit Disk ShiftedLattice CAT Set TopologicalSpace Filter Topology

section Hull
open scoped unitInterval

variable {Z : Type*} [MetricSpace Z] [WSpace Z] [Space Z]

/-- Hull step. -/
private def bud (s : Set Z) : Set Z :=
  (fun p : (Z × Z) × I => chord p.1.1 p.1.2 p.2) '' ((s ×ˢ s) ×ˢ univ) ∪
  wCenter '' {u | ∀ z, u z ∈ s}

private lemma sub_bud (s : Set Z) : s ⊆ bud s :=
  fun z hz => .inl ⟨((z,z),0), ⟨⟨hz,hz⟩,trivial⟩, chord_zero _ _⟩

private lemma sep_bud {s : Set Z} (hs : IsSeparable s) : IsSeparable (bud s) := by
  refine IsSeparable.union (((hs.prod hs).prod (.of_separableSpace _)).image
    (continuous_chord continuous_fst.fst continuous_fst.snd continuous_snd))
    (IsSeparable.image ?_ lipschitz_wCenter.continuous)
  let := hs.separableSpace
  let i : C(s, Z) := ⟨_, continuous_subtype_val⟩
  refine (isSeparable_range (i.continuous_postcomp (X := Circle))).mono ?_
  exact fun u hu => ⟨⟨_, u.continuous.subtype_mk hu⟩, rfl⟩

/-- Separable hull. Iterate taking chords and W-centers, then close up;
loops with range at some finite stage are closed under continuous patching,
so the `CAT.LoopApprox` principle applies. -/
lemma separable_hull {s t : Set Z} (hs : IsSeparable s) (ht : IsClosed t)
    (hg : Geoconvex t) (hw : WClosed t) (hst : s ⊆ t) :
    ∃ u : Set Z, s ⊆ u ∧ u ⊆ t ∧ IsSeparable u ∧ IsClosed u ∧ Geoconvex u ∧ WClosed u := by
  let a : ℕ → Set Z := Nat.rec s (fun _ => bud)
  have su (n : ℕ) : a (n+1) = bud (a n) := rfl
  have mono : Monotone a := monotone_nat_of_le_succ (fun _ => sub_bud _)
  have cv {m n x y} (hx : x ∈ a m) (hy : y ∈ a n) (r : I) :
      chord x y r ∈ a (max m n + 1) :=
    .inl ⟨((x,y),r), ⟨⟨mono (le_max_left ..) hx, mono (le_max_right ..) hy⟩, trivial⟩, rfl⟩
  refine ⟨closure (⋃ n, a n), (subset_iUnion a 0).trans subset_closure, ?_,
    IsSeparable.closure (isSeparable_iUnion.mpr ?_), isClosed_closure, Geoconvex.closure ?_, ?_⟩
  · refine closure_minimal (iUnion_subset ?_) ht
    intro n
    induction n with
    | zero => exact hst
    | succ n ih =>
      rw [su]
      rintro _ (⟨_,⟨⟨hx,hy⟩,_⟩,rfl⟩ | ⟨u,hu,rfl⟩)
      · exact hg (ih hx) (ih hy) _
      · exact hw u (fun z => ih (hu z))
  · intro n
    induction n with
    | zero => exact hs
    | succ n ih => exact sep_bud ih
  · intro x hx y hy r
    obtain ⟨m,hx⟩ := mem_iUnion.mp hx
    obtain ⟨n,hy⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨max m n + 1, cv hx hy r⟩
  · let S : Set C(Circle,Z) := {u | ∃ n, ∀ z, u z ∈ a n}
    have const : MapsTo (ContinuousMap.const Circle) (⋃ n, a n) S := by
      intro x hx
      obtain ⟨n,h⟩ := mem_iUnion.mp hx
      exact ⟨n, fun _ => h⟩
    have wm : MapsTo wCenter S (⋃ n, a n) := by
      rintro u ⟨n,h⟩
      exact mem_iUnion.mpr ⟨n+1, .inr ⟨u,h,rfl⟩⟩
    intro u hu
    refine wm.closure lipschitz_wCenter.continuous
      (patch_dense ?_ u (fun z => const.closure ContinuousMap.const'.continuous (hu z)))
    rintro _ ⟨m,ha⟩ _ ⟨n,hb⟩ r
    exact ⟨max m n + 1, fun z => cv (ha z) (hb z) (r z)⟩

end Hull

universe u
section
variable {ι : Type} {W : Env ι} {X : ThermalReg W.thermalScale}
variable [Sound] [HasCellAction] [Stabilize.{1,1}]

def rich (W : Env ι) (X : ThermalReg W.thermalScale) : Set (LocusState W X) := {x | Ample x}

/-- The ample subspace. -/
abbrev Delta (W : Env ι) (X : ThermalReg W.thermalScale) := rich W X |>.Elem

lemma delta_geo : Geoconvex (rich W X) := by
  intro x hx y hy t
  obtain ⟨D,⟨x',hx'⟩,y',hy'⟩ := seated_pair hx hy
  refine ⟨D, chord x' y' t, (Stable.isometry_pure.map_chord ..).trans ?_⟩
  rw [hx', hy']
  exact ((isometry_pack_right (sOrigin W D)).map_chord ..).symm

instance : Space (rich W X) := delta_geo.space

namespace Delta

def base : Delta W X := ⟨sOrigin W X, ample_pure _⟩

instance : Nonempty (rich W X) := ⟨base⟩

lemma ample (x : Delta W X) : Ample x.val := x.property

variable [HasInterchange]

instance : IsClosed (rich W X) := closed_ample

variable [Window.Supports]

lemma wc : WClosed (rich W X) := ample_center
instance : WSpace (rich W X) := wc.space
instance : DiskSpace (rich W X) := wc.disk

lemma hosted : Hosted (fun x : Delta W X => x.val) :=
  ⟨ample, isometry_subtype_coe, wc.wMap_val⟩

section
omit [Window.Supports] [HasInterchange]
variable {R : ℝ}

def bank (W : Env ι) (X : ThermalReg W.thermalScale) (R : ℝ) : Set (Delta W X) :=
  {x | Strip x.val (sOrigin W X) R}

lemma bank_geo : Geoconvex (bank W X R) := by
  intro x hx y hy t
  have h := Strip.chord hx hy t
  rw [chord_same, show (1 - (t : ℝ)) * R + t * R = R by ring] at h
  change Strip (Subtype.val (chord x y t)) _ _
  rw [(isometry_subtype_coe (s := rich W X)).map_chord]
  exact h

lemma bank_closed : IsClosed (bank W X R) := by
  simp only [bank, Strip, ← gap_eq_zero (X := LocusState W X), ofPred_and]
  exact (isClosed_eq (continuous_gap_comp continuous_subtype_val continuous_const)
    continuous_const).inter (isClosed_eq (continuous_gap_comp continuous_const
      (continuous_shift_comp continuous_subtype_val continuous_const)) continuous_const)

def visor (x : Delta W X) (r : ℝ) : Delta W X :=
  ⟨clip x.val (sOrigin W X) r, x.ample.visor (ample_pure _) r⟩

lemma visor_mem (x : Delta W X) (hr : 0 ≤ R) : visor x R ∈ bank W X R := clip_strip _ _ hr

lemma tendsto_visor (x : Delta W X) : Tendsto (visor x) atTop (𝓝 x) :=
  tendsto_subtype_rng.mpr (tendsto_clip ..)

end

lemma bank_wc {R : ℝ} : WClosed (bank W X R) := by
  intro u hu
  let v : C(Circle, LocusState W X) := ⟨_, continuous_subtype_val.comp u.continuous⟩
  show Strip (wCenter v) (sOrigin W X) R
  rw [← wCenter_const (sOrigin W X)]
  exact strip_wCenter hu

lemma packW {D : ThermalReg W.thermalScale} (z : LocusState W D) :
    WMap (fun x : LocusState W X => x ⊠ z) where
  continuous := (isometry_pack_right z).continuous
  map u v h := by
    simpa only [wCenter_const] using PreservesInterpolation.wMap_pack.map u (ContinuousMap.const Circle z) v h

/-- A subdomain witnessed by a venue. -/
structure Island (W : Env ι) (X : ThermalReg W.thermalScale) (R : ℝ) where
  land : Set (Delta W X)
  closed : IsClosed land
  geo : Geoconvex land
  wet : WClosed land
  inhabited : land.Nonempty
  strip : land ⊆ bank W X R
  D : ThermalReg W.thermalScale
  loc : land → Cell W (X ◇ D)
  seat (x : land) : Seat D x.val.val (loc x)

variable {R : ℝ}
namespace Island
variable (j : Island W X R)

instance : IsClosed j.land := j.closed
instance : Space j.land := j.geo.space
instance : WSpace j.land := j.wet.space
instance : DiskSpace j.land := j.wet.disk
instance : Nonempty j.land := j.inhabited.coe_sort

lemma wMap : WMap (fun x : j.land => x.val) := j.wet.wMap_val

lemma venue : Venue j.loc R where
  isometry := Isometry.of_dist_eq (fun x y => (j.seat x).dist_eq (j.seat y))
  strip x := ((j.seat x).strip_iff (Seat.origin X j.D) R).mpr (j.strip x.property)
  wMap := by
    have e (x) : Stable.pure (j.loc x) = x.val.val ⊠ sOrigin W j.D := j.seat x
    simp_rw [e]
    exact (packW _).comp (hosted.wMap.comp j.wMap)

end Island

/-- Any separable part of Delta in a fixed strip sits on some island
in the same strip. -/
lemma island (hr : 0 ≤ R) {s : Set (Delta W X)} (hs : IsSeparable s) (hb : s ⊆ bank W X R) :
    ∃ j : Island W X R, s ⊆ j.land := by
  let x₀ : Delta W X := visor base R
  have h : IsSeparable (insert x₀ s) := by
    rw [← singleton_union]
    exact (finite_singleton _).isSeparable.union hs
  obtain ⟨t, st, tb, ts, tc, tg, tw⟩ :=
    separable_hull h bank_closed bank_geo bank_wc
      (insert_subset (visor_mem _ hr) hb)
  obtain ⟨D,hD⟩ := seated_separable (ts.image continuous_subtype_val)
    (by rintro _ ⟨x,_,rfl⟩; exact x.ample)
  choose loc seat using (fun x : t => hD x.val.val ⟨x.val, x.property, rfl⟩)
  exact ⟨⟨t,tc,tg,tw,⟨_,st (mem_insert ..)⟩, tb, D, loc, seat⟩,
    (subset_insert ..).trans st⟩

/-- Purity by local approximation by islands. -/
theorem pure [Bloom] [Lake.{1}] : PureSpace (Delta W X) := by
  refine Lake.pure (fun s hs ε he => ?_)
  have ev : ∀ᶠ r in atTop, ∀ x ∈ s, dist (visor x r) x < ε :=
    hs.eventually_all.mpr (fun x _ => Metric.tendsto_nhds.mp (tendsto_visor x) ε he)
  obtain ⟨r, hr, appr⟩ := ((eventually_gt_atTop 0).and ev).exists
  obtain ⟨j,h⟩ := island hr.le (hs.image (fun x => visor x r)).isSeparable
    (by rintro _ ⟨x,_,rfl⟩; exact visor_mem x hr.le)
  exact ⟨j.land, j.wet, j.geo, j.closed,
    fun x hx => ⟨visor x r, h ⟨x,hx,rfl⟩, (dist_comm ..).trans_lt (appr x hx)⟩,
    Bloom.pure hr j.venue⟩

end Delta

section

variable [HasInterchange] [Window.Supports]

instance [PureTargets.{1}] : PureSpace (rich W X) := PureTargets.pure Delta.hosted

namespace Hosted
variable {Y : Type u} [MetricSpace Y] [WSpace Y]
  {loc : Y → LocusState W X} (h : Hosted loc)

def land (y : Y) : Delta W X := ⟨loc y, h.ample y⟩

lemma iso_land : Isometry h.land := Isometry.of_dist_eq h.isometry.dist_eq

lemma map_land : WMap h.land where
  continuous := h.iso_land.continuous
  map u v hu := by
    let v' : C(Circle, LocusState W X) := ⟨_, continuous_subtype_val.comp v.continuous⟩
    apply Subtype.ext
    exact h.wMap.map u v' (fun z => congrArg Subtype.val (hu z))

include h in
lemma disk : DiskSpace Y := h.wMap.disk h.isometry.injective

end Hosted
end

end

theorem PureTargets.of_prerequisites :
    Stock → Bloom → Lake.{1} → Spring.{u,1} → PureTargets.{u} := by
  intro st b l s
  refine ⟨st, ?_⟩
  intro _ W _ _ _ _ _ X Y _ _ _ _ loc h
  let : PureSpace (Delta W X) := Delta.pure
  exact Spring.pure h.map_land zero_lt_one (fun x y => (h.iso_land.dist_eq x y).trans
    (one_mul _).symm)

lemma brightLine [PureTargets.{1}] {κ : Type} (W : Env κ) : IsometricLine := by
  obtain ⟨_,_,_,_,_⟩ := PureTargets.stock.{1}
  let X := ThermalReg.const W.thermalScale Unit
  let x : Delta W X := Delta.base
  let f (t : ℝ) : Delta W X := ⟨_, x.ample.shift_by t⟩
  exact ⟨Delta W X, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, f,
    Isometry.of_dist_eq (fun s t => dist_shift_left x.val s t)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
