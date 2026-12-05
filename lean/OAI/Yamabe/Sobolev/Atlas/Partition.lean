module

public import OAI.Yamabe.Sobolev.HilbertSections
public import OAI.Yamabe.Sobolev.Eval
public import OAI.Yamabe.Sobolev.Order
import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace OAI

/-!
Patching observations for lifts to a fixed Banach space with bounded evaluation.
-/

public section
namespace Yamabe.Sobolev.Atlas

open Set Filter Topology

variable {P X T M E : Type}
  [TopologicalSpace X] [TopologicalSpace T] [T2Space T]
  [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Finite patching of local extensions, with parameters. -/
theorem patch
    {K : Set X} (hK : IsCompact K)
    {c : X → T} (hc : ContinuousOn c K) (hi : InjOn c K)
    (ev : T → M →L[ℝ] E)
    (cut : ∀ t (U : Set T), U ∈ 𝓝 t →
      ∃ (φ : T → ℝ) (L : M →L[ℝ] M), (∀ᶠ y in 𝓝 t, φ y = 1) ∧
        (∀ y ∉ U, φ y = 0) ∧ ∀ m y, ev y (L m) = φ y • ev y m)
    {a : Filter P} (F : P → X → E) (Good : (P → M) → Prop)
    (zero : Good (fun _ => 0))
    (update : ∀ {g h}, Good g → Good h → ∀ L : M →L[ℝ] M,
      Good (fun p => g p + L (h p - g p)))
    (loc : ∀ x ∈ K, ∃ g, Good g ∧
      ∀ᶠ z in a ×ˢ 𝓝 x, ev (c z.2) (g z.1) = F z.1 z.2) :
    ∃ g, Good g ∧ ∀ᶠ p in a, ∀ x ∈ K, ev (c x) (g p) = F p x := by
  let fit (g : P → M) (p : P) (x : X) := ev (c x) (g p) = F p x
  let grows (s : Set X) := ∀ g, Good g → ∃ h, Good h ∧ ∀ᶠ p in a, ∀ x ∈ K,
    x ∈ s ∨ fit g p x → fit h p x
  suffices grows K by
    obtain ⟨g, hg, H⟩ := this _ zero
    exact ⟨g, hg, H.mono fun p hp x hx => hp x hx (.inl hx)⟩
  refine hK.induction_on (p := grows) ?_ ?_ ?_ ?_
  · exact fun g hg => ⟨g, hg, Eventually.of_forall fun _ _ _ hyp => Or.resolve_left hyp id⟩
  · intro s t hst ht g hg
    obtain ⟨h, hh, H⟩ := ht g hg
    exact ⟨h, hh, H.mono fun p hp x hx hfit => hp x hx (hfit.imp_left fun h => hst h)⟩
  · intro s t hs ht g hg
    obtain ⟨h, hh, H⟩ := hs g hg
    obtain ⟨i, hi, I⟩ := ht h hh
    refine ⟨i, hi, (H.and I).mono ?_⟩
    rintro p ⟨hp, ip⟩ x hx hf
    apply ip x hx
    rcases hf with (hs|ht)|hg
    · exact .inr (hp x hx (.inl hs))
    · exact .inl ht
    · exact .inr (hp x hx (.inr hg))
  · intro x hx
    obtain ⟨h, hh, H⟩ := loc x hx
    obtain ⟨r, hr, v, hv, H⟩ := mem_prod_iff.mp H
    obtain ⟨u, huv, hu, hxu⟩ := mem_nhds_iff.mp hv
    let U := (c '' (K \ u))ᶜ
    have hU : U ∈ 𝓝 (c x) := by
      apply ((hK.diff hu).image_of_continuousOn (hc.mono sdiff_subset)).isClosed.isOpen_compl.mem_nhds
      rintro ⟨y, ⟨hy, hyu⟩, eq⟩
      exact hyu ((hi hy hx eq).symm ▸ hxu)
    obtain ⟨φ, L, h1, h0, he⟩ := cut _ _ hU
    refine ⟨u ∩ {y | φ (c y) = 1}, inter_mem
      (mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hxu)) (hc x hx h1), ?_⟩
    intro g hg
    refine ⟨_, update hg hh L, mem_of_superset hr ?_⟩
    intro p hp y hy hfit
    change ev (c y) (g p + L (h p - g p)) = F p y
    rw [map_add, he, map_sub]
    have fh (hyu : y ∈ u) : ev (c y) (h p) = F p y :=
      H (show (p,y) ∈ r ×ˢ v from ⟨hp, huv hyu⟩)
    rcases hfit with ⟨hyu, hy1⟩|fit
    · change φ (c y) = 1 at hy1
      rw [fh hyu, hy1, one_smul, add_sub_cancel]
    · rw [show ev (c y) (g p) = F p y from fit]
      by_cases hyu : y ∈ u
      · rw [fh hyu, sub_self, smul_zero, add_zero]
      · rw [h0 _ (fun hu => hu ⟨y,⟨hy,hyu⟩,rfl⟩), zero_smul, add_zero]

open Yamabe.Sobolev

omit [TopologicalSpace X] in
/-- Canonical choice of lift to M of each F p when it exists. Via a
single continuous linear operator on M, any lift maps to the canonical lift. -/
theorem canonical
    {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (e : Z ≃L[ℝ] M)
    (K : Set X) (ev : X → M →L[ℝ] E) (F : P → X → E) :
    ∃ (H : P → M) (L : M →L[ℝ] M), ∀ p h, (∀ x ∈ K, ev x h = F p x) →
      H p = L h ∧ ∀ x ∈ K, ev x (H p) = F p x := by
  classical
  let Q (f : K → E) := ∃ z, ∀ x : K, ev x (e z) = f x
  let v (x : K) := (ev x).comp e.toContinuousLinearMap
  have : HasHilbertTopology Q := .of_range Z v (fun _ => Iff.rfl)
  let liftZ : Z →L[ℝ] HilbertSections Q := HilbertSections.lift v (fun z => ⟨z, fun _ => rfl⟩)
  have hs : Function.Surjective liftZ := by
    intro f
    obtain ⟨z, hz⟩ := f.property
    exact ⟨z, HilbertSections.ext hz⟩
  obtain ⟨R, hR⟩ := split_hilbert liftZ hs
  let y (p : P) : HilbertSections Q := if h : Q (fun x => F p x) then ⟨_,h⟩ else 0
  refine ⟨fun p => e (R (y p)), e.toContinuousLinearMap.comp (R.comp
    (liftZ.comp e.symm.toContinuousLinearMap)), ?_⟩
  intro p h hh
  have eq (x : K) : ev x (e (e.symm h)) = F p x := by
    rw [e.apply_symm_apply]
    exact hh _ x.property
  have ok : Q (fun x => F p x) := ⟨e.symm h, eq⟩
  have hy : y p = liftZ (e.symm h) := by
    simp only [y, dite_eq_left ok]
    exact (HilbertSections.ext eq).symm
  constructor
  · exact congrArg (fun z => e (R z)) hy
  · intro x hx
    change liftZ (R (y p)) ⟨x,hx⟩ = F p x
    rw [hR, hy]
    exact eq ⟨x, hx⟩

/-- Differentiate a lift of a linear family at zero. -/
theorem diff_lift [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ev : X → M →L[ℝ] E) {F : P → X → E}
    (hl : ∀ (r : ℝ) p x, F (r • p) x = r • F p x)
    {g : P → M} (hg : DifferentiableAt ℝ g 0) {x : X}
    (h : ∀ᶠ z in 𝓝 ((0 : P),x), ev z.2 (g z.1) = F z.1 z.2) :
    ∀ᶠ y in 𝓝 x, ∀ p, ev y (fderiv ℝ g 0 p) = F p y := by
  rw [nhds_prod_eq] at h
  obtain ⟨s, hs, t, ht, H⟩ := mem_prod_iff.mp h
  refine mem_of_superset ht fun y hy p => ?_
  have hd : HasFDerivAt (fun q => F q y) ((ev y).comp (fderiv ℝ g 0)) 0 :=
    ((ev y).hasFDerivAt.comp 0 hg.hasFDerivAt).congr_of_eventuallyEq
      (mem_of_superset hs fun q hq => (H (show (q,y) ∈ s ×ˢ t from ⟨hq,hy⟩)).symm)
  have lin : HasLineDerivAt ℝ (fun q => F q y) (F p y) 0 p := by
    simpa [HasLineDerivAt, hl] using (hasDerivAt_id' (0:ℝ)).smul_const (F p y)
  exact (hd.hasLineDerivAt p).unique lin

variable {ι : Type} [Fintype ι] [FiniteDimensional ℝ E]

lemma highReg {m : ℕ} [HighOrder m] (h : Fintype.card ι ≤ 4) :
    (Fintype.card ι:ℝ) / 2 < m := by
  have h₁ : (16:ℝ) ≤ m := by exact_mod_cast high_order m
  have h₂ : (Fintype.card ι:ℝ) ≤ 4 := by exact_mod_cast h
  linarith

@[expose] noncomputable def mev {s : ℝ}
    (hs : (Fintype.card ι:ℝ) / 2 < s) (x : UnitAddTorus ι) :
    Modes ι E s →L[ℝ] E where
  toFun u := u.eval x
  map_add' u v := congrFun (Modes.eval_add hs u v) x
  map_smul' c u := congrFun (Modes.eval_smul hs c u) x
  cont := by
    have h := (Modes.continuous_eval_uncurry (E := E) hs).comp
      (continuous_id.prodMk (continuous_const (y := x)))
    exact h

end Yamabe.Sobolev.Atlas

end

end OAI
