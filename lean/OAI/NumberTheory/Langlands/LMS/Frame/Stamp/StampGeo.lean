module

public import OAI.NumberTheory.Langlands.LMS.Frame.StampBT
public import OAI.NumberTheory.Langlands.LMS.StabilizeAPI
import OAI.NumberTheory.Langlands.ConeContraction

/-! # Completeness and geodesic structure on stamps -/

public section
namespace OAI.NumberTheory.Langlands.LMS.Frame.Stamp

open Geometry.Langlands Langlands

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C} [Rules S]
  {A D : Row C} {X Y : Stamp S A} {x y : S (A * D)}

theorem many (v : HasSpectators C) (X : ℕ → Stamp S A) :
    ∃ D, ∃ x : ℕ → S (A * D), ∀ n, (X n).Rep (x n) := by
  choose E y h using fun n => (X n).single
  obtain ⟨D,g⟩ := v E
  refine ⟨D, Classical.skolem.mp fun n => ?_⟩
  obtain ⟨F, ⟨e⟩⟩ := g n
  exact ⟨_, ((h n).more F).rename e⟩

theorem complete (v : HasSpectators C) (A : Row C) : CompleteSpace (Stamp S A) := by
  refine Metric.complete_of_cauchySeq_tendsto fun X c => ?_
  obtain ⟨D,x,h⟩ := many v X
  have c' : CauchySeq x := by
    simpa only [Metric.cauchySeq_iff, (h _).dist_eq (h _)] using c
  obtain ⟨p,hp⟩ := cauchySeq_tendsto_of_complete c'
  have m : Match p p :=
    (isClosed_eq (more_iso _ _ _).continuous (again_iso _ _ _).continuous).mem_of_tendsto hp
      (Filter.Eventually.of_forall fun n => (h n).agree (h n))
  obtain ⟨P,g⟩ := issue m
  refine ⟨P, ?_⟩
  rw [tendsto_iff_dist_tendsto_zero] at hp ⊢
  simpa only [(h _).dist_eq g] using hp

private theorem comp_aux (h : X.Rep x) (k : Y.Rep y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ P : Stamp S A, IsComparisonPoint X Y t P ∧ P.Rep (interp x y t) := by
  have m : Match (interp x y t) (interp x y t) := by
    rw [Match, (more_iso _ _ _).interp, (again_iso _ _ _).interp]
    exact congrArg₂ (fun x y => interp x y t) (h.agree h) (k.agree k)
  obtain ⟨P,p⟩ := issue m
  refine ⟨P, fun Z => ?_, p⟩
  obtain ⟨E,z,g⟩ := Z.single
  have a := h.more E
  have b := k.more E
  have c := g.again D
  rw [(p.more E).dist_eq c, a.dist_eq b, a.dist_eq c, b.dist_eq c, (more_iso _ _ _).interp]
  exact comparison_interp _ _ ht ht' _

instance : CAT0 (Stamp S A) where
  comparison X Y t ht ht' := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    obtain ⟨P,a,_⟩ := comp_aux h k ht ht'
    exact ⟨P,a⟩

theorem Rep.interp (h : X.Rep x) (k : Y.Rep y) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    (interp X Y t).Rep (interp x y t) := by
  obtain ⟨P,a,p⟩ := comp_aux h k ht ht'
  rwa [← a.eq ht ht']

variable [S.Cone]

private theorem radial_aux (h : X.Rep x) {r : ℝ} (hr : 0 ≤ r) :
    ∃ P : Stamp S A, IsRadialPoint X r P ∧ P.Rep (dilate r x) := by
  have m : Match (dilate r x) (dilate r x) := by
    rw [Match, (more_iso _ _ _).dilate (more_zero ..), (again_iso _ _ _).dilate (again_zero ..)]
    exact congrArg (dilate r) (h.agree h)
  obtain ⟨P,p⟩ := issue m
  refine ⟨P, ?_, p⟩
  rw [IsRadialPoint, p.dist_eq rep_zero, h.dist_eq rep_zero, p.dist_eq h]
  exact isRadialPoint_dilate x hr

instance : CAT0Cone (Stamp S A) where
  similar X Y t ht ht' := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [(rep_zero.interp h ht ht').dist_eq (rep_zero.interp k ht ht'), h.dist_eq k]
    exact CAT0Cone.similar x y t ht ht'
  radial X r hr := by
    obtain ⟨D,x,h⟩ := X.single
    obtain ⟨P,a,_⟩ := radial_aux h hr
    exact ⟨P,a⟩

theorem Rep.dilate (h : X.Rep x) (r : ℝ) : (dilate r X).Rep (dilate r x) := by
  obtain ⟨P,a,p⟩ := radial_aux h (le_max_right r 0)
  rwa [a.eq (le_max_right ..), dilate_clamp, dilate_clamp] at p

instance : BTCone (Stamp S A) where
  dilate_mono r X Y := by
    obtain ⟨D,x,y,h,k⟩ := X.two Y
    rw [h.le_iff k, (h.dilate r).le_iff (k.dilate r)]
    exact fun g => BTCone.dilate_mono r g

end OAI.NumberTheory.Langlands.LMS.Frame.Stamp
