module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.HeightDefs
public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Transfer
import OAI.NumberTheory.Transcendence.Arith.Diophantine.Ultra
import OAI.NumberTheory.Transcendence.Groups.Moment
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Height conclusion of the comparison theorem

Proof from de Rham rigidity and the stable-subspace comparison (as P1
`prop:G-height`, here using ultrafilters and stating the argument for integer
polynomials, which suffice by transfer). The tensor construction uses
`exists_coeff_polys` over a sequence ring.

* `exact_of_tiny`: on comparison images of rational vectors, no tiny but
  nonvanishing pairing with a light sequence of forms. Indeed the rational Betti
  space of vectors where the pairing is tiny is Galois stable by rigidity;
  hence its de Rham image is defined over the number field. Liouville's
  inequality gives exact vanishing (ultrafilter-a.e.) on a rational basis there.
* `hasFiniteIntMeasure`: if this estimate failed, the preceding would give
  a contradiction when applied to a tensor construction.
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.G

open Groups Arith Matrix Filter

variable {F : IntermediateField ℚ ℂ} [NumberField F] {n : Type} [DecidableEq n] [Fintype n]

private theorem exact_of_tiny (X : Sys F n) (hr : X.Rigid) (hs : X.PeriodStability)
    (s : ExpScale ℕ) (f : ℕ → n → ℂ)
    (hf : ∀ i, s.OfLight F fun j ↦ f j i)
    (u : n → ℂ) (hu : IsRationalPoint ℚ u)
    (ht : s.Tiny fun j ↦ f j ⬝ᵥ (X.P.val *ᵥ u)) :
    ∀ᶠ j in s.U, f j ⬝ᵥ (X.P.val *ᵥ u) = 0 := by
  obtain ⟨W, hW, st, mem⟩ := hr.ultra s.U s.B s.tendsto f
    (fun j ↦ isRationalPoint_pi_iff.mpr fun i ↦ isRationalPoint_iff_mem.mpr ((hf i).mem j))
    (fun i ↦ (hf i).height)
  have hWu : u ∈ W := (mem u hu).mpr (s.tiny_iff.mp ht)
  have tiny (w : n → ℂ) (hw : w ∈ X.dRSub W) : s.Tiny fun j ↦ f j ⬝ᵥ w := by
    obtain ⟨v,hv,rfl⟩ := hw
    change s.Tiny fun j ↦ f j ⬝ᵥ (X.P.val *ᵥ v)
    rw [← hW.span_rat] at hv
    induction hv using Submodule.span_induction with
    | mem v hv => exact s.tiny_iff.mpr ((mem v hv.2).mp hv.1)
    | zero => simpa only [mulVec_zero, dotProduct_zero] using s.tiny_zero
    | add _ _ _ _ hv hv' =>
      simp only [mulVec_add, dotProduct_add]
      exact hv.add hv'
    | smul c _ _ hv =>
      simp only [mulVec_smul, dotProduct_smul]
      exact (s.mild_const c).smul_tiny hv
  have hd := hs W hW (fun ℓ σ v ↦ st ℓ σ v)
  suffices ∀ w ∈ X.dRSub W, ∀ᶠ j in s.U, f j ⬝ᵥ w = 0 by
    exact this _ ⟨u, hWu, rfl⟩
  intro w hw
  rw [← hd.span_rat] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    have hl : s.OfLight F (fun j ↦ f j ⬝ᵥ w) :=
      ExpScale.ofLight_sum fun i _ ↦ (hf i).mul (s.ofLight_const
        (isRationalPoint_iff_mem.mp (isRationalPoint_pi_iff.mp hw.2 i)))
    exact hl.tiny_iff.mp (tiny w hw.1)
  | zero => exact .of_forall fun _ ↦ dotProduct_zero _
  | add _ _ _ _ hw hw' =>
    filter_upwards [hw, hw'] with j hj hj'
    rw [dotProduct_add, hj, hj', zero_add]
  | smul _ _ _ hw =>
    filter_upwards [hw] with j hj
    rw [dotProduct_smul, hj, smul_zero]

variable {geo : GeoPred}

/-- Height conclusion for integer polynomials, without invoking transfer. -/
theorem hasFiniteIntMeasure (hc : GeoClosed geo) (hr : D.AllRigid geo)
    (hs : PeriodStabilityAll geo) (X : Sys F n) (hX : geo F X) :
    HasFiniteIntMeasure (glEntries X.P) := by
  by_contra h
  obtain ⟨s, q, ht, hn⟩ := exists_tinyTest F h
  -- Linearize on a tensor construction.
  obtain ⟨e, u, he⟩ := exists_coeff_polys.{0,0} n q.totalDegree
  obtain ⟨v, hv⟩ := he (s.lightRing F) q le_rfl
  let Y := X.eval e
  have hY : geo F Y := (hc.tens F).eval hX e
  let f (j : ℕ) := (s.lightSpec F j) ∘ v
  let u' (i : e.idx n) : ℂ := u i
  have hu : IsRationalPoint ℚ u' :=
    isRationalPoint_pi_iff.mpr fun i ↦ isRationalPoint_iff.mpr
      ⟨(u i : ℚ), map_intCast _ _⟩
  have heq (j : ℕ) :
      MvPolynomial.eval₂ (s.lightSpec F j) (glEntries X.P) q =
        f j ⬝ᵥ (Y.P.val *ᵥ u') := by
    let := (s.lightSpec F j).toAlgebra
    exact hv ℂ X.P
  obtain ⟨j, hj⟩ := (exact_of_tiny Y (hr _ _ hY) (hs _ hY) s f
    (fun i ↦ s.lightSpec_light F (v i)) u' hu (ht.congr heq)).exists
  exact hn j ((heq j).trans hj)

open MvPolynomial

theorem HeightClaim.assemblyStep [FiniteTransfer] : HeightClaim := by
  intro geo hc hr hs F _ n _ _ X hX
  have hm := (hasFiniteMeasure_iff_int _).mpr (hasFiniteIntMeasure hc hr hs X hX)
  refine ⟨?_, hm⟩
  intro K _ d
  obtain ⟨c, hc, h⟩ := hm.boxes d (Module.finrank ℚ K)
  refine ⟨c, hc, fun B hB R hd hcoeff ↦ ?_⟩
  let Q := map (inclQbar K).toRingHom R
  have hq : InBox d (Module.finrank ℚ K) B Q := by
    refine ⟨(td_map_le _ _).trans hd, fun i ↦ ?_⟩
    rw [coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, height_map,
      minpoly.algHom_eq _ (inclQbar K).injective]
    exact ⟨minpoly.natDegree_le _, hcoeff i⟩
  have he : aeval (glEntries X.P) Q = aeval (glEntries X.P) R := by
    rw [aeval_def, aeval_def, eval₂_map]
    rfl
  rw [← he]
  exact fun hn ↦ (h B hB Q hq hn).1

end OAI.NumberTheory.Transcendence.MumfordTate.G
