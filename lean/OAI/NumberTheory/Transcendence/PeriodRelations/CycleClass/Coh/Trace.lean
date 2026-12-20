module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Diagonal
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.Support

/-!
# The normalized trace on total cohomology

A subtlety is that connected components can have different dimensions.
We show the dimensionTrace trace construction on each component gives a unique
functional on the whole of cohomology. For this we give a characterization
of "lower constituents" in cohomology depending just on degree and product.
The normalized trace vanishes on these and sends every point to 1; these
conditions determine it. This will also help in specialization.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh

universe u v w

open SFT

variable {k E : Type} [Field k] [Field E]
variable {X Y Z : SchFT k} {d : ℕ}
variable {H : Coh.{u} k E} {c : H.C1} {t : H.Trace}

/-- A homogeneous class on a component, of non-top degree. More precisely:
some nonzero higher class has the same H⁰ eigencharacter. -/
def Lower (x : H.Total X) : Prop :=
  ∃ (i j : ℤ) (_ : i < j) (_ : Deg i x) (y : H.Total X) (_ : Deg j y) (_ : y ≠ 0),
    ∀ a : H.Total X, Deg 0 a → ∃ b : E, a*x = b • x ∧ a*y = b • y

structure NormTrace (c : H.C1) (τ : H.Total X →ₗ[E] E) : Prop where
  point (x : X.X) (cx : ClosedPt x) : τ (H.prime c X x) = 1
  lower {x} (h : Lower x) : τ x = 0

namespace Weak

variable (w : H.Weak c)
include w

section

variable {ι : Type} [Fintype ι] {U : ι → SchFT k} (hx : SP X)
  (f : ∀ i, U i ⟶ X) (hf : Partition (fun i => (f i).hom))
include hx hf

lemma lower_piece {x : H.Total X} (h : Lower x) (i : ι) :
    H.pullTotal (f i) x = 0 ∨ Lower (H.pullTotal (f i) x) := by
  obtain ⟨j,k,hjk,dx,y,dy,ny,e⟩ := h
  by_cases ey : H.pullTotal (f i) y = 0
  · left
    obtain ⟨a,s,da⟩ := w.single_exists_deg hx f hf i deg_one
    obtain ⟨b,hb,hy⟩ := e a da
    have r := w.single_right hx f hf s y
    rw [ey, mul_zero] at r
    rw [w.single_unique hx f hf r (.zero f i), eq_comm, smul_eq_zero] at hy
    rw [hy.resolve_right ny, zero_smul] at hb
    simpa [w.pullTotal_mul (hx.piece f hf i) hx, s.at_i]
      using congrArg (H.pullTotal (f i)) hb
  · right
    refine ⟨j,k,hjk,dx.pull _,_,dy.pull _,ey,fun a da => ?_⟩
    obtain ⟨a',s,da'⟩ := w.single_exists_deg hx f hf i da
    obtain ⟨b,hb,hy⟩ := e a' da'
    refine ⟨b,?_,?_⟩
    · rw [← s.at_i, ← w.pullTotal_mul (hx.piece f hf i) hx, hb, map_smul]
    · rw [← s.at_i, ← w.pullTotal_mul (hx.piece f hf i) hx, hy, map_smul]

lemma sum_normTrace [ChernIdentities.{u}] [CycleIntersection] (τ : ∀ i, H.Total (U i) →ₗ[E] E)
    (n : ∀ i, NormTrace c (τ i)) :
    NormTrace c (∑ i, τ i ∘ₗ H.pullTotal (f i)) where
  point x cx := by
    obtain ⟨i,x,rfl⟩ := hf.covers x
    have := hf.isOpenImmersion i
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [(w.single_prime hx f hf i x).sum]
    exact (n i).point x ((closed_iff_of_immersion (f i) x).mp cx)
  lower {x} h := by
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases w.lower_piece hx f hf h i with e | e
    · rw [e,map_zero]
    · exact (n i).lower e

end

variable [IsAlgClosed k] [Transverse] [ChernIdentities.{u}]

lemma normTrace_conn (p : PC X d) {τ : H.Total X →ₗ[E] E} (tn : DimensionTrace c X d τ) :
    NormTrace c τ where
  point := tn.point
  lower := by
    rintro x ⟨i,j,hi,dx,y,dy,ny,-⟩
    exact tn.off (fun e => ny (w.high_zero p tn (by omega) dy)) dx

variable [CharZero E] [CycleIntersection] [Cutting]

private lemma lower_or_point (p : Parts X) (i : p.ι) {j} {x : H.Total X}
    {y : H.Total (p.U i)} (s : Single p.f i x y) (dy : Deg j y) :
    Lower x ∨ ∃ (z : X.X) (_ : ClosedPt z) (a : E), x = a • H.prime c X z := by
  obtain ⟨z,cz⟩ := (p.pc i).closed
  obtain ⟨τ,tn⟩ := w.dimensionTrace (p.pc i)
  have r := w.single_prime p.sp p.f p.part i z
  have dz := deg_point c (p.pc i).dim cz
  rcases lt_or_ge j (2*p.d i) with h | h
  · left
    refine ⟨j,_,h,w.single_deg p.sp p.f p.part s dy,_,
      w.single_deg p.sp p.f p.part r dz,?_, fun a da => ?_⟩
    · intro e
      have q := r.at_i
      rw [e,map_zero] at q
      exact w.point_ne (p.pc i) cz q.symm
    · obtain ⟨b,e⟩ := w.scalar (p.pc i) (da.pull (p.f i))
      have u := w.single_mul p.sp p.f p.part s a
      have v := w.single_mul p.sp p.f p.part r a
      rw [e, smul_mul_assoc, one_mul] at u v
      exact ⟨b, w.single_unique p.sp p.f p.part u (s.smul b),
        w.single_unique p.sp p.f p.part v (r.smul b)⟩
  · right
    refine ⟨_, (closed_iff_of_immersion (p.f i) z).mpr cz, τ y, ?_⟩
    have top : Deg (2*p.d i) y := by
      rcases h.eq_or_lt with rfl | h
      · exact dy
      · rw [w.high_zero (p.pc i) tn h dy]
        exact deg_zero
    refine w.single_unique p.sp p.f p.part s ?_
    have e := w.top_eq (p.pc i) tn (dz.smul (τ y)) top
      (by rw [map_smul, tn.point z cz, smul_eq_mul, mul_one])
    simpa only [e] using r.smul (τ y)

lemma trace_induction (hx : SP X) {P : H.Total X → Prop}
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (lower : ∀ x, Lower x → P x)
    (point : ∀ (z : X.X), ClosedPt z → ∀ a : E, P (a • H.prime c X z))
    (x) : P x := by
  induction x using Total.induction with
  | zero => exact zero
  | add => exact add _ _ ‹_› ‹_›
  | incl j x =>
    let p := hx.parts
    choose z r using fun i =>
      w.single_exists hx p.f p.part i (H.pullTotal (p.f i) (H.incl X j x))
    rw [← w.single_sum hx p.f p.part _ r]
    refine Finset.sum_induction _ P add zero fun i _ => ?_
    rcases w.lower_or_point p i (r i) ((deg_incl x).pull _) with h|⟨y,cy,a,e⟩
    · exact lower _ h
    · rw [e]; exact point _ cy _

lemma normTrace_unique (hx : SP X) {τ υ : H.Total X →ₗ[E] E}
    (n : NormTrace c τ) (m : NormTrace c υ) : τ = υ := by
  refine LinearMap.ext (w.trace_induction hx (by simp) (by simp +contextual) ?_ ?_)
  · intro x h; rw [n.lower h, m.lower h]
  · intro z cz a; rw [map_smul, map_smul, n.point z cz, m.point z cz]

lemma normTrace_exists (hx : SP X) : ∃ τ : H.Total X →ₗ[E] E, NormTrace c τ := by
  let p := hx.parts
  choose τ tn using fun i => w.dimensionTrace (p.pc i)
  exact ⟨_, w.sum_normTrace hx p.f p.part τ
    (fun i => w.normTrace_conn (p.pc i) (tn i))⟩

lemma tracing : ∃ t, H.Tracing c t := by
  classical
  let t : H.Trace := fun X => if hx : SP X then (w.normTrace_exists hx).choose else 0
  have n {X} (hx : SP X) : NormTrace c (t X) := by
    rw [show t X = _ from dite_eq_left hx]
    exact (w.normTrace_exists hx).choose_spec
  refine ⟨t, w, fun hx => (n hx).point, ?_, ?_⟩
  · intro X hx ι _ U f hf x
    rw [w.normTrace_unique hx (n hx)
      (w.sum_normTrace hx f hf _ (fun i => n (hx.piece f hf i))), LinearMap.sum_apply]
    rfl
  · intro X hx d hd i hi x
    let p := hx.parts
    choose τ tn using fun j => w.dimensionTrace (p.pc j)
    rw [w.normTrace_unique hx (n hx)
      (w.sum_normTrace hx p.f p.part τ (fun j => w.normTrace_conn (p.pc j) (tn j))),
      LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun j _ =>
      (tn j).off (by rwa [p.eq_dim hd]) ((deg_incl x).pull _)

end Weak

namespace Tracing

variable [IsAlgClosed k] [Transverse] [ChernIdentities.{u}] (s : H.Tracing c t)
include s

lemma normTrace [CycleIntersection] (hx : SP X) : NormTrace c (t X) := by
  let p := hx.parts
  have e : t X = ∑ i, t (p.U i) ∘ₗ H.pullTotal (p.f i) := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    exact s.trace_partition hx p.f p.part x
  rw [e]
  exact s.sum_normTrace hx p.f p.part _ fun i => s.normTrace_conn (p.pc i)
    (s.dimensionTrace (p.good i) (p.pc i).dim)

/-- Perfectness follows componentwise. -/
lemma tracePerfect (hx : SP X) : PerfectAt (t X) := by
  let p := hx.parts
  have perf (i) := s.perfectAt (p.pc i) (s.dimensionTrace (p.good i) (p.pc i).dim)
  constructor
  · have := fun i => (perf i).finite
    exact Module.Finite.of_injective (LinearMap.pi (fun i => H.pullTotal (p.f i)))
      (fun x y e => s.piece_ext hx p.f p.part (congrFun e))
  · intro x h
    refine s.piece_ext hx p.f p.part fun i => ?_
    rw [map_zero]
    refine (perf i).sep _ fun y => ?_
    obtain ⟨z,r⟩ := s.single_exists hx p.f p.part i y
    rw [← s.single_trace hx p.f p.part (s.single_mul hx p.f p.part r x), h]

lemma high_zero_tr (hx : SP X) (hd : SmoothOfRelativeDimension d X.π)
    {i : ℤ} (hi : 2*d < i) {x : H.Total X} (dx : Deg i x) : x = 0 := by
  let p := hx.parts
  refine s.piece_ext hx p.f p.part fun j => ?_
  rw [map_zero]
  exact s.high_zero (p.pc j) (s.dimensionTrace (p.good j) (p.pc j).dim)
    (by rwa [p.eq_dim hd]) (dx.pull _)

end Tracing

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
