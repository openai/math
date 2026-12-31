module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Tether
import OAI.NumberTheory.Langlands.LatticeModifications.Coset.Anchor

/-! # A badge determines the shallow positive tube -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open Shape Tune Filter Topology _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
         {x y : C.Framed}

private lemma filt_zero (u : F.Frame) (h : F.residueFrame u = 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), u ∈ Frame.fil R.p F.K (t / Real.log R.p) 1 := by
  have zero : Frame.red R.p F.K u = 0 :=
    (Laurent.congr F.resEquiv.symm).injective (h.trans (map_zero _).symm)
  obtain ⟨s,hs,d⟩ := Frame.fil_small_of_red (i := 1) (show (Frame.red R.p F.K u).Fil _ by simp [zero])
  have : Continuous (fun t : ℝ => t / Real.log R.p) := by fun_prop
  have ev := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rw [zero_div] at ev
  exact (ev.eventually (ge_mem_nhds hs)).mono (fun _ h => Frame.fil_anti h le_rfl d)

private lemma close_badge {n : ℕ} {E : Type} [Finite E] (u v : Gauge n E F.Frame)
    (h : Gauge.map F.residueFrame u = Gauge.map F.residueFrame v) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Coset.Close (F.depth t) (Coset.mk F.W u) (Coset.mk F.W v) := by
  let w := Gauge.matrix (u⁻¹*v) - 1
  have hw : MatFamily.map F.residueFrame w = 0 := by
    rw [show w = _ from rfl, map_sub, ← Gauge.matrix_map,
      map_mul,map_inv,h,inv_mul_cancel,map_one,map_one,sub_self]
  have e : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j k, w i j k ∈ Frame.fil R.p F.K (t / Real.log R.p) 1 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k =>
      filt_zero _ (congrArg (fun z => z i j k) hw)
  filter_upwards [e] with t ht
  have c : Coset.Close (F.depth t) (Coset.mk F.W (u*1)) (Coset.mk F.W (u*(u⁻¹*v))) :=
    (Coset.close_one _ ht).smul (Gauge.Congr.refl _ u)
  simpa using c

lemma near_badge (h : x.pilot.badge = y.pilot.badge) :
    ∃ t > 0, C.Near (.const t) x.strings y.strings := by
  have e : x.residue = y.residue := by rw [← Framed.pilot_score,← Framed.pilot_score,h]
  have ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), C.Near (.const t) x.strings y.strings := by
    refine eventually_all.mpr fun i => ?_
    have eq : (x i).map (C.residueMap i) = (y i).map (C.residueMap i) := congrFun e i
    have l := eventually_all.mpr fun j => close_badge (F := F)
      ((x i).latFrame j) ((y i).latFrame j) (by
        rw [← C.residueMap_ambient i,← Tags.Framed.map_latFrame,
          ← Tags.Framed.map_latFrame,eq])
    have a := eventually_all.mpr fun j => close_badge (F := F)
      ((x i).auxFrame j) ((y i).auxFrame j) (by
        rw [← C.residueMap_ambient i,← Tags.Framed.map_auxFrame,
          ← Tags.Framed.map_auxFrame,eq])
    filter_upwards [l,a] with t l' a' using ⟨l',a'⟩
  exact ((eventually_mem_set.mpr self_mem_nhdsWithin).and ev).exists

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
