module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.MarkedSpreads
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.TangentialMarking
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Puiseux.Sector
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.PuncturedLine.Analytic
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.CompatibleMaps
import OAI.NumberTheory.Transcendence.Curves.Paths.TopRealize

/-!
# Tangential markings over logarithmic sectors

The sectors above the marked base form a simply connected space. Tangential
markings exist and monodromy about the cusp is constant in these coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

namespace Puiseux

open scoped ContinuousMap

variable {T : Type*} [TopologicalSpace T]

lemma simplyConnected_fibers [SimplyConnectedSpace T] (U : Set (T × ℂ))
    (hc : ∀ x, Convex ℝ {z | (x,z) ∈ U}) (g : T → ℂ) (hg : Continuous g)
    (mg : ∀ x, (x, g x) ∈ U) : SimplyConnectedSpace U := by
  let f : C(U, T) := ⟨fun x => x.val.1, by fun_prop⟩
  let s : C(T, U) := ⟨fun x => ⟨_, mg x⟩, by fun_prop⟩
  have hom : (s.comp f).Homotopic (.id _) := by
    refine ⟨⟨⟨fun q => ⟨(q.2.val.1, (1-q.1.val) • g (f q.2) + q.1.val • q.2.val.2),
      hc (q.2.val.1) (mg (f q.2)) q.2.property (sub_nonneg.mpr q.1.property.2) q.1.property.1
      (sub_add_cancel ..)⟩, by fun_prop⟩, ?_, ?_⟩⟩
    · intro; simp [s, f]
    · intro; simp
  let e : U ≃ₕ T := ⟨f, s, hom, .refl _⟩
  exact e.simplyConnectedSpace

lemma section_sector {r : T → ℝ} (hr : Continuous r) (pr : ∀ t, 0 < r t) :
    ∃ g : T → ℂ, Continuous g ∧ ∀ t, g t ∈ sector (r t) := by
  refine ⟨fun t => ((threshold (r t) : ℂ) + 1) * Complex.I, ?_, ?_⟩
  · have : Continuous (fun t => threshold (r t)) :=
      (hr.log fun t => (pr t).ne').div_const _
    exact ((Complex.continuous_ofReal.comp this).add continuous_const).mul continuous_const
  · intro t
    rw [mem_sector_iff (pr t)]
    simp

lemma simplyConnected_sectors [SimplyConnectedSpace T] {r : T → ℝ}
    (hr : Continuous r) (pr : ∀ t, 0 < r t) :
    SimplyConnectedSpace {p : T × ℂ | p.2 ∈ sector (r p.1)} := by
  obtain ⟨g,hg,mg⟩ := section_sector hr pr
  exact simplyConnected_fibers _ (fun t => sector_convex (pr t)) g hg mg

end Puiseux

namespace Cage

open Puiseux

variable {H : Hall} (C : Cage H)

def sky : Set (H.Mark × ℂ) := {p | C.Good p.1 p.2}

lemma simplyConnected_sky (h : C.cusp) : SimplyConnectedSpace C.sky :=
  simplyConnected_sectors (C.continuous_r.comp H.loc.continuous) (fun _ => C.r_pos h _)

instance : LocallyPathConnectedSpace C.sky := by
  have := Analytic.CManifold.slc ℂ
  exact C.isOpen_good.locallyPathConnectedSpace

def skyPt : C(C.sky, C.W.Pt) where
  toFun p := C.pt (H.loc p.val.1) (q p.val.2) (C.disk_clear (q_ne _) p.2)
  continuous_toFun := by fun_prop

lemma exists_shaft_through (h : C.cusp) (p : C.sky) (y : C.W.Mark)
    (hy : C.W.loc y = C.skyPt p) : ∃ T : C.TangentialMarking, T.atZ p.val.1 p.val.2 = y := by
  classical
  have := C.simplyConnected_sky h
  obtain ⟨l, ⟨e,u⟩, -⟩ := C.W.covering.existsUnique_continuousMap_lifts C.skyPt p y hy
  let f x z := if h : C.Good x z then l ⟨(x,z),h⟩ else C.W.zero
  refine ⟨⟨h,f,?_,?_,?_⟩, (dite_eq_left p.2).trans e⟩
  · change ContinuousOn (Function.uncurry f) C.sky
    rw [continuousOn_iff_continuous_domRestrict]
    refine l.continuous.congr fun q => ?_
    symm
    change f _ _ = _
    exact dite_eq_left (show C.Good _ _ from q.2)
  · intro x z hz
    rw [show f x z = _ from dite_eq_left hz, ← Function.comp_apply (f := C.W.loc),u]
    exact C.ptBase _ _ (C.disk_clear (q_ne _) hz)
  · intro x z hz
    rw [show f x z = _ from dite_eq_left hz, ← Function.comp_apply (f := C.W.loc),u]
    exact C.ptW _ _ (C.disk_clear (q_ne _) hz)

lemma exists_shaft (h : C.cusp) : Nonempty C.TangentialMarking := by
  have := C.simplyConnected_sky h
  obtain ⟨p⟩ := (inferInstance : Nonempty C.sky)
  obtain ⟨y,hy⟩ := C.W.surjective (C.skyPt p)
  exact (C.exists_shaft_through h p y hy).nonempty

def skyShift : C(C.sky, C.sky) where
  toFun p := ⟨(p.val.1,p.val.2 + 1),Good.step p.2⟩

variable {C}

namespace TangentialMarking

def onSky (T : C.TangentialMarking) : C(C.sky, C.W.Mark) where
  toFun p := T.atZ p.val.1 p.val.2
  continuous_toFun := T.continuous.domRestrict

lemma loc_onSky (T : C.TangentialMarking) (p : C.sky) : C.W.loc (T.onSky p) = C.skyPt p := by
  apply C.pt_ext
  · exact (T.base _ _ p.2).trans (C.ptBase _ _ (C.disk_clear (q_ne _) p.2)).symm
  · exact (T.w _ _ p.2).trans (C.ptW _ _ (C.disk_clear (q_ne _) p.2)).symm

variable {p : ℕ} [Fact p.Prime] {n : Type} [DecidableEq n] [Fintype n]
variable (T : C.TangentialMarking)

lemma mon_shift (V : ArithmeticSystem p C.W n) {x z} (h : C.Good x z) :
    T.mon V = V.shift (T.atZ x z) (T.atZ x (z + 1)) (T.loc_step h) := by
  have := C.simplyConnected_sky T.cusp
  exact V.shift_eq T.onSky (T.onSky.comp C.skyShift) (fun p => T.loc_step p.2)
    ⟨(_, _), (C.exists_good T.cusp H.zero).choose_spec⟩ ⟨(x,z), h⟩

end TangentialMarking

end Cage

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
