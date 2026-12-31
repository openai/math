module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.FanMap.Tailor
import OAI.NumberTheory.Langlands.Jordan.Subdivision
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Corridor
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Win

/-! # Binning via robust sleeve collars -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open Exchange Rink Pair
universe u v
variable {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
  {ι : Type} [Finite ι]
  {x : Hall.{u} A} {y : Hall.{v} A}
  {W J : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {D : Course W J} {c : Collar W}

omit [Finite ι] in
private lemma rearea {M : Type} [GeneralizedBooleanAlgebra M]
    {j : Game x y M ι} {Ω : M} {a b : M → ℝ} {v}
    (h : Bin j D Ω a c v) (hab : ∀ d ≤ Ω, a d = b d) :
    Bin j D Ω b c v where
  exc := h.exc
  refine_gate := by
    obtain ⟨w,t,h⟩ := h.refine_gate
    refine ⟨w,t,fun ε hε => (h ε hε).mono ?_⟩
    rintro n ⟨p,r,z,l⟩
    refine ⟨p,r,z,fun i hi => ?_⟩
    rw [← hab i (p.le hi)]
    exact l i hi

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  [ContinuousAdd W] [ContinuousSMul ℝ W]
  {j : Game x y (Jordan (Offset.Haar S.n K S.b)) ι}
  {Ω : Jordan (Offset.Haar S.n K S.b)}
  {area : Jordan (Offset.Haar S.n K S.b) → ℝ}
  {κ : ℝ} {r : Offset S.n K → ℝ} {p : S.FanMap}
  {p₀ : Nat.Primes} [HaveLocale] (l : S.Scope p₀)
include l

private lemma robust_sleeve (p : S.FanMap) (g : Offset S.n K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ w : S.FanMap, p.mass ≤ w.mass + ε ∧ ∀ᶠ h in 𝓝 g, w.Slides p h := by
  obtain ⟨v,_,hv,slide⟩ := p.tailor l hε
  obtain ⟨w,hw⟩ := v.exists_shift l g⁻¹
  refine ⟨w,by rw [hw.mass l]; exact hv.le,?_⟩
  have conv : Tendsto (fun h => g⁻¹ * h) (𝓝 g) (𝓝 1) := by
    have id' : Tendsto (fun h => h) (𝓝 g) (𝓝 g) := tendsto_id
    simpa using id'.const_mul g⁻¹
  exact (conv.eventually slide).mono fun h hh => by simpa using hw.2.mul hh

theorem synchronize
    (inPatch : ∀ b ≤ Ω, area b = (Offset.Haar S.n K S.b).real b)
    (cts : ContinuousOn r (closure ↑Ω))
    (v : D.Valid j.m) (k : D.κ = κ)
    (spikes : ∀ b, Spikes j D b (area b))
    (bins : ∀ δ : ℝ, 0 < δ → ∃ ε : ℝ, 0 < ε ∧
      ∀ (b : Jordan (Offset.Haar S.n K S.b)) g (w : S.FanMap),
        g ∈ closure (Ω : Set _) → (∀ᶠ h in 𝓝 g, w.Slides p h) → p.mass ≤ w.mass + ε →
        (∀ h ∈ closure (b : Set _), w.Slides p h) →
        ∃ c z, Bin j D b area c z ∧ D.error c ≤ δ ∧ r g = factor j * z)
    (nz : j.a ≠ 0) (dg : ∃ n, ∀ Z, (j.χ Z).totalDegree ≤ n)
    (ns : Euler.NormalSymbol j.i j.axis j.m j.a j.symbol) :
    Corridor j Ω κ r where
  scalar := nz
  degree := dg
  normal := ns
  growth b _ := (spikes b).growth v
  runs := by
    refine ⟨W,J,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      D,v,k,?_⟩
    intro δ hδ
    obtain ⟨ε,hε,L⟩ := bins δ hδ
    choose w gap slide using fun g => robust_sleeve l p g hε
    let V g := {h | (w g).Slides p h ∧
      (h ∈ closure (Ω : Set _) → dist (r h) (r g) < δ)}
    have hV g (hg : g ∈ closure (Ω : Set _)) : V g ∈ 𝓝 g := by
      have near := cts g hg (Metric.ball_mem_nhds _ hδ)
      exact (slide g).and (eventually_nhdsWithin_iff.mp near)
    obtain ⟨P,hP⟩ := (Ω.eventually_small V hV).exists
    refine ⟨P,fun b hb => ?_⟩
    obtain ⟨g,hg,hit⟩ := hP b hb
    obtain ⟨c,z,bin,err,val⟩ := L b g (w g) hg (slide g) (gap g)
      (fun _ hh => (hit hh).1)
    refine ⟨c,z,rearea bin (fun d hd => inPatch d (hd.trans (P.le hb))),err,?_⟩
    intro h hh
    rw [← val]
    have hΩ : (b : Set (Offset S.n K)) ⊆ (Ω : Set _) := P.le hb
    simpa only [Real.dist_eq] using
      ((hit (subset_closure hh)).2 (subset_closure (hΩ hh))).le

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
