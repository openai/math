module

public import OAI.Yamabe.Sobolev.MixedDef
public import OAI.Yamabe.Sobolev.Domain
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Sobolev.EvalDefs
import OAI.Yamabe.Sobolev.Atlas.Partition
import OAI.Yamabe.Manifolds.Space.Basic
import OAI.Yamabe.Sobolev.MixedTrace
import OAI.Yamabe.Sobolev.Modes
import OAI.Yamabe.Sobolev.Product
import OAI.Yamabe.Sobolev.TorusDerivatives
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.FiniteProducts

namespace OAI

/-! Extending Sobolev families over compact sets.

Patch local extensions by finite cutoff induction for each finite order
separately, getting local lifts (parameter-local around each parameter,
once restricted to one common neighborhood; with the same compact set B).
Make these lifts consistent across all orders and neighborhoods by replacing
them via a fixed bounded linear splitting of the quotient by functions vanishing
on B in coordinates. The resulting parameterized lift is then SmoothWithin. -/

public noncomputable section
namespace Yamabe

open Analysis.Hilbert Sobolev.Atlas Manifolds Sobolev Filter
open scoped Topology

variable {E : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {m : ℕ} [HighOrder m] {n : ℕ∞}

sobModels X D

namespace Sobolev

variable {ι : Type} [Fintype ι] {c : X → UnitAddTorus ι} {K : Set X}

omit [HighOrder m] in
private theorem bump_mode (h : (Fintype.card ι:ℝ) / 2 < m)
    (t : UnitAddTorus ι) (U : Set (UnitAddTorus ι)) (hU : U ∈ 𝓝 t) :
    ∃ b : Modes ι ℝ (m:ℝ), (∀ᶠ y in 𝓝 t, b.eval y = 1) ∧ ∀ y ∉ U, b.eval y = 0 := by
  obtain ⟨f,hf,hs,h1,-⟩ := HasSmoothBumps.bump (n := ⊤) hU
  refine ⟨modeOf _ f, ?_⟩
  rw [eval_modeOf_of_smooth h hf]
  exact ⟨h1, fun y hy => image_eq_zero_of_notMem_tsupport (fun he => hy (hs he))⟩

omit [HighOrder m] in
private theorem cut_modes (h : (Fintype.card ι:ℝ) / 2 < m)
    (t : UnitAddTorus ι) (U : Set (UnitAddTorus ι)) (hU : U ∈ 𝓝 t) :
    ∃ (φ : UnitAddTorus ι → ℝ) (L : Modes ι E (m:ℝ) →L[ℝ] Modes ι E (m:ℝ)),
      (∀ᶠ y in 𝓝 t, φ y = 1) ∧ (∀ y ∉ U, φ y = 0) ∧
      ∀ u y, (L u).eval y = φ y • u.eval y := by
  obtain ⟨b, h₁, h₀⟩ := bump_mode h t U hU
  exact ⟨_, Modes.bilin (ContinuousLinearMap.lsmul ℝ ℝ) h (by positivity) le_rfl b,
    h₁, h₀, fun u y => Modes.eval_bilin _ _ _ _ _ _ h y⟩

private theorem fitCLM {A B P : Type} [TopologicalSpace P] [Space P]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : P → A} {s : Set P} {p : P} (L : A →L[ℝ] B)
    (hf : Space.Fits n f s p) (hp : p ∈ s) :
    Space.Fits n (L ∘ f) s p :=
  (Smooth.of_contDiff L.contDiff).fits.comp hf (.of_forall fun _ => trivial) hp

omit [T2Space X] [SecondCountableTopology X] in
theorem exists_modes_of_mixedRegularityWithin {P : Type} [TopologicalSpace P] [Space P]
    {s : Set P} {p : P} {F : P → X → E}
    (hι : Fintype.card ι ≤ 4)
    (hK : IsCompact K)
    (hc : ∀ x ∈ K, SmoothAt ⊤ c x ∧ Function.Bijective (diff c x))
    (hi : Set.InjOn c K)
    (hF : ∀ x ∈ K, MixedRegularityWithin n m F s p x) :
    ∃ g : P → Modes ι E (m : ℝ), SmoothWithin n g s p ∧
      ∀ x ∈ K, ∀ᶠ z in (𝓝[insert p s] p ×ˢ 𝓝 x),
        (g z.1).eval (c z.2) = F z.1 z.2 := by
  -- Enlarge K so we can prove equality on the enlargement.
  have loc x hx := eventually_torus_coord (hc x hx).1 (hc x hx).2
  obtain ⟨V, hV, hinj⟩ := hi.exists_mem_nhdsSet hK
    (fun x hx => (hc x hx).1.continuousAt)
    (fun x hx => (loc x hx).imp fun _ ⟨a,b,_⟩ => ⟨a,b⟩)
  let ok x := x ∈ V ∧ SmoothAt ⊤ c x ∧ Function.Bijective (diff c x)
  have ho : ∀ᶠ x in 𝓝ˢ K, ok x := by
    apply eventually_nhdsSet_iff_forall.mpr
    intro x hx
    obtain ⟨U,hU,-,h⟩ := loc x hx
    filter_upwards [nhds_le_nhdsSet hx hV, hU] with y hy hy'
    exact ⟨hy, h y hy'⟩
  let a := 𝓝[insert p s] p
  have core : ∀ᶠ z in a ×ˢ 𝓝ˢ K, ∀ k : ℕ, (k:ℕ∞) ≤ n →
      MixedGerm k m F (insert p s) z.1 z.2 := by
    apply hK.mem_prod_nhdsSet_of_forall
    intro x hx
    simpa only [nhdsWithin_prod_eq, nhdsWithin_univ] using! (hF x hx).test
  obtain ⟨r, hr, U, hU, hcore⟩ := mem_prod_iff.mp core
  obtain ⟨B,⟨hBK,hB⟩,hBU⟩ := hK.nhdsSet_basis_isCompact.mem_iff.mp (inter_mem hU ho)
  -- Canonical lift on B.
  let M := Modes ι E (m:ℝ)
  have hreg : (Fintype.card ι:ℝ) / 2 < m := highReg hι
  let ev (t) : M →L[ℝ] E := mev hreg t
  obtain ⟨Z, _, _, ⟨e⟩⟩ := Hilbertizable.exists_equiv M
  have : CompleteSpace Z := Hilbertizable.completeSpace_codomain e
  obtain ⟨H,L,hHL⟩ := canonical e.symm B (ev ∘ c) F
  -- It suffices to check finite-order lifts.
  have fits : ∀ᶠ q in a, ∀ k : ℕ, (k:ℕ∞) ≤ n →
      Space.Fits k H (insert p s) q ∧
      ∀ x ∈ B, (H q).eval (c x) = F q x := by
    filter_upwards [hr, self_mem_nhdsWithin] with q hqr hqs
    intro k hk
    obtain ⟨g,hg,hfit⟩ := patch hB
      (fun x hx => (hBU hx).2.2.1.continuousAt.continuousWithinAt)
      (hinj.mono fun x hx => (hBU hx).2.1)
      ev (cut_modes hreg) (a := 𝓝[insert p s] q) F
      (fun g => Space.Fits k g (insert p s) q)
      fits_const (fun a b L => fitCLM (ContinuousLinearMap.fst ℝ M M +
        L.comp (ContinuousLinearMap.snd ℝ M M - ContinuousLinearMap.fst ℝ M M)) (a.prodMk b) hqs)
      (fun x hx => by
        have h := hcore (show (q,x) ∈ r ×ˢ U from ⟨hqr,(hBU hx).1⟩) k hk
        simpa only [nhdsWithin_prod_eq, nhdsWithin_univ] using!
          h.lift hqs (hBU hx).2.2.1 (hBU hx).2.2.2)
    have e : H =ᶠ[𝓝[insert p s] q] (L ∘ g) := hfit.mono fun q hq => (hHL q _ hq).1
    exact ⟨(fitCLM L hg hqs).congr_of_eventuallyEq e (e.self_of_nhdsWithin hqs),
      (hHL q _ (hfit.self_of_nhdsWithin hqs)).2⟩
  refine ⟨H, ⟨fits.mono fun q h => fits_iff_forall_nat.mpr fun k hk => (h k hk).1⟩, ?_⟩
  intro x hx
  filter_upwards [prod_mem_prod fits (nhds_le_nhdsSet hx hBK)] with z hz
  exact (hz.1 0 (by simp)).2 _ hz.2

omit [T2Space X] [SecondCountableTopology X] in
theorem exists_modes_of_mixedRegularity {P : Type} [TopologicalSpace P] [Space P]
    {p : P} {F : P → X → E}
    (hι : Fintype.card ι ≤ 4)
    (hK : IsCompact K)
    (hc : ∀ x ∈ K, SmoothAt ⊤ c x ∧ Function.Bijective (diff c x))
    (hi : Set.InjOn c K)
    (hF : ∀ x ∈ K, MixedRegularity n m F p x) :
    ∃ g : P → Modes ι E (m : ℝ), SmoothAt n g p ∧
      ∀ x ∈ K, ∀ᶠ z in 𝓝 (p, x), (g z.1).eval (c z.2) = F z.1 z.2 := by
  simpa [nhds_prod_eq] using exists_modes_of_mixedRegularityWithin hι hK hc hi hF

omit [T2Space X] [SecondCountableTopology X] in
theorem exists_modes_clm_of_mixedRegularity {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {F : P → X → E}
    (hι : Fintype.card ι ≤ 4)
    (hK : IsCompact K)
    (hc : ∀ x ∈ K, SmoothAt ⊤ c x ∧ Function.Bijective (diff c x))
    (hi : Set.InjOn c K)
    (hF : ∀ x ∈ K, MixedRegularity 1 m F 0 x)
    (hl : ∀ (r : ℝ) p x, F (r • p) x = r • F p x) :
    ∃ L : P →L[ℝ] Modes ι E (m : ℝ),
      ∀ x ∈ K, ∀ᶠ y in 𝓝 x, ∀ p, (L p).eval (c y) = F p y := by
  obtain ⟨g,hg,h⟩ := exists_modes_of_mixedRegularity hι hK hc hi hF
  exact ⟨fderiv ℝ g 0, fun x hx =>
    diff_lift (fun y => mev (highReg hι) (c y)) hl
      (hg.contDiffAt.differentiableAt (by simp)) (h x hx)⟩

end Sobolev

end Yamabe

end

end OAI
