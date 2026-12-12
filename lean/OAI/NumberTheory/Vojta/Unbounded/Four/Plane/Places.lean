module

public import OAI.NumberTheory.Vojta.Unbounded.Four.Plane.Degree
public import OAI.NumberTheory.Vojta.Unbounded.Four.FunctionField.Fiber
import OAI.NumberTheory.Vojta.Unbounded.Four.Normalization

/-!
# Points of plane curves via places

Completing the plane-curve API: all locus points lift to places;
for each polynomial, at cofinite places we get locus points, on
which that polynomial vanishes iff it is divisible by the curve
equation.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Curve
open MvPolynomial Filter

variable (s : Curve)

private lemma res_f [PlaceTheory] (P : Place s.Fn) (hr : ∀ i, P.Reg (s.χ i)) :
    P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  funext i
  have h := P.res_mv hr (coords X i)
  rw [map_coords, map_coords,
    show aeval s.χ ∘ X = s.χ from funext (aeval_X _),
    show eval _ ∘ X = P.res ∘ s.χ from funext fun _ => eval_X ..] at h
  exact h

lemma exists_lift [PlaceTheory] {x} (hx : x ∈ locus s.poly) :
    ∃ P : Place s.Fn, P.res ∘ s.f = coords x := by
  let g := Ideal.Quotient.liftₐ s.ideal (aeval x) fun q hq ↦ by
    rw [aeval_eq_eval]
    exact (locus_subset_of_dvd (Ideal.mem_span_singleton.mp hq) hx).2
  obtain ⟨P, hP⟩ := exists_extends (IsScalarTower.toAlgHom K s.CoordRing s.Fn)
    (IsFractionRing.injective ..) g
  have hr : ∀ i, P.Reg (s.χ i) := fun i ↦ (hP _).1
  have he : P.res ∘ s.χ = x := by
    funext i
    exact (hP _).2.trans (aeval_X x i)
  exact ⟨P, by rw [res_f s P hr, he]⟩

private lemma eventually_reg_χ [FinitenessOfSupport] :
    ∀ᶠ P : Place s.Fn in cofinite, ∀ i, P.Reg (s.χ i) :=
  eventually_all.mpr fun _ ↦ eventually_reg _

lemma eventually_res [FinitenessOfSupport] :
    ∀ᶠ P : Place s.Fn in cofinite, P.res ∘ s.χ ∈ locus s.poly ∧
      P.res ∘ s.f = coords (P.res ∘ s.χ) := by
  have hn : ∀ᶠ P : Place s.Fn in cofinite, ∀ i, P.res (s.f i) ≠ 0 :=
    eventually_all.mpr fun i ↦ eventually_res_ne_zero (s.f_ne_zero i)
  filter_upwards [eventually_reg_χ s, hn] with P hr hn
  refine ⟨⟨?_, ?_⟩, res_f s P hr⟩
  · unfold U
    rw [← res_f s P hr]
    exact hn
  · rw [← P.res_mv hr, s.aeval_poly, P.res_zero]

variable [DivisorTheory]

lemma frequently_res_iff (p : Poly) :
    (∃ᶠ P : Place s.Fn in cofinite, eval (P.res ∘ s.χ) p = 0) ↔ s.poly ∣ p := by
  constructor
  · contrapose
    intro hd
    rw [not_frequently]
    rw [← s.aeval_ker] at hd
    filter_upwards [eventually_reg_χ s, eventually_res_ne_zero hd] with P hr hn
    rwa [← P.res_mv hr]
  · intro hd
    exact s.eventually_res.frequently.mono fun _ h ↦ (locus_subset_of_dvd hd h.1).2

lemma dvd_of_locus_subset {p} (h : locus s.poly ⊆ locus p) : s.poly ∣ p :=
  (s.frequently_res_iff p).mp
    (s.eventually_res.frequently.mono fun _ hP ↦ (h hP.1).2)

end OAI.NumberTheory.Vojta.Unbounded.Four.Curve
