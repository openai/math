module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Piano
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Rays.Criterion
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Probe.Assemble

/-!
# Benchmarks on tester venues from two-axis readings
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
open DG Lab _root_.CategoryTheory Probe

variable {ι : Type} {S : Test ι} {d : ℕ} {C : DGCat.{0}} [Stable C]

private abbrev duo (x u v : ι → ℚ) : Stencil (Unit ⊕ Unit) ι where
  origin := -x
  dir := Sum.elim (fun _ => v) (fun _ => u)

private abbrev scan (w : ℂ) := Sum.elim (pt w) (pt Complex.I)

private theorem route_duo (x u v : ι → ℚ) (w) :
    (duo x u v).route (scan w) = rc (qr x) + ic (qr u) + w • rc (qr v) := by
  have axis (i) : cx (rx (duo x u v).mat) (Euler.axis i) =
      rc (qr ((duo x u v).dir i)) := by
    rw [← rc_axis, cx_rc, rx_axis, Stencil.mat_axis]
  rw [Stencil.route_apply, ← Euler.map_axis_expansion, Fintype.sum_sum_type]
  simp only [axis, duo, scan, pt, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
    map_neg, sub_neg_eq_add, ic, LinearMap.smul_apply]
  abel

private theorem upper_scan {w} (hw : w ∈ Price.uhp) : scan w ∈ upper := by
  rintro (_|_)
  · exact hw
  · exact Complex.I_im.symm ▸ zero_lt_one

variable [ComparisonAPI] [CurryAPI.{0}] [VerticalAPI] [PricingAPI]

private theorem vertical_scan (g : Unit ⊕ Unit → ℕ)
    (P : {p : Price C.triCat // p.Complete}) :
    Vertical (g (.inl ())) (fun w => price g P (scan w)) := by
  obtain ⟨k,e,rfl⟩ : ∃ k e, g = Sum.elim (one k) e :=
    ⟨g (.inl ()), g ∘ Sum.inr, funext (by rintro (_|_) <;> rfl)⟩
  exact (vertical k (run e P (pt Complex.I))).display (fun w hw =>
    (axisCurry ℚ (one k) e C).display P (upper_scan hw))

theorem bench [RoofLaw] [PianoLaw] {P : Price C.triCat} {h}
    (r : S.Rich d) (p : P.Complete)
    (reg : ∀ z ∈ S.cone.tube, ((S.venue P h).P.price z).Regular)
    (cont : ContinuousOn (S.venue P h).P.price S.cone.tube)
    (charge : ∀ z ∈ S.cone.tube, ∀ X, ((S.venue P h).P.price z).Z X =
      MvPolynomial.eval (-z) (S.euler P X)) :
    (S.venue P h).P.Bench d := by
  have := r.finite
  refine Chart.Rays.bench ⟨reg _,cont,charge _,?_⟩
  intro x u v hu hv
  obtain ⟨g,b,⟨a⟩⟩ := r.pencil (duo x u v) (by rintro (_|_); exact hv; exact hu)
  refine ⟨_, b (.inl ()), (vertical_scan g ⟨P,p⟩).display (F := (a.arm.pre C).h) ?_⟩
  intro w hw
  rw [← route_duo]
  refine a.display r ⟨P,p⟩ (upper_scan hw) ?_
  rw [route_duo, mem_tube, map_add, map_add, im_rc, im_ic, zero_add, im_smul, im_rc,
    re_rc, smul_zero, zero_add]
  exact hu.add (hv.smul hw)

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
