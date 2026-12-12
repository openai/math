module

public import OAI.NumberTheory.Transcendence.Modularity.Def.Tangent
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Spec
import OAI.NumberTheory.Transcendence.Modularity.Def.Choose


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Def

open Arith Local Filter Topology IsLocalRing Matrix
open scoped Classical

variable {p : Nat.Primes} {ρ : Res p} {F : CoeffField p} {S Q : Finset Nat.Primes}
variable {P : (q : Nat.Primes) → GR (GQp q) (OBar p) → Prop}
variable {B : CNL (integers F)}

open CNL MvPowerSeries Selmer

/-- The tangent condition on a choice of auxiliary primes. -/
private def Control (ρ : Res p) (S Q : Finset Nat.Primes) : Prop :=
  ∃ y : Roots Q, (p.val = 2 → ∀ q, (y q).val ^ 2 = 2) ∧
    Finite {x : Raw p S | Tangent ρ y x} ∧
    Nat.card {x : Raw p S | Tangent ρ y x} ≤ p.val ^ bound p S Q.card

private lemma budget (hp : p ∈ S) (m : ℕ) :
    (∑ s : S, localDim p s.val) + 1 + bound p S m = 4 + 2 * m + frames p S := by
  rw [← Finset.attach_eq_univ, Finset.sum_attach S (localDim p)]
  simp [localDim, bound, frames, Finset.sum_add_distrib, hp]
  split <;> omega


section
variable [FiniteDimensional ℚ_[p] F]

private lemma handles (hc : ρ.Good) {c : ∀ s : S, Chart F s.val}
    (hc' : ∀ s, Ready ρ S P s (c s))
    {D : CNL (integers F)} {inc : ∀ s, (c s).R →ₐ[integers F] D}
    (hd : IsCoproduct inc) (hs : D.Strict)
    (hm : Disjoint Q S) (hQ : Control ρ S Q)
    {gap : Nat.Primes → D.ps (Fin (bound p S Q.card))}
    (hg : ∀ s : S, gap s.val = C (inc s (c s).gap)) :
    Handles ρ S Q P _ gap (frames p S) := by
  obtain ⟨y, hy, hf, hb⟩ := hQ
  refine handles_of_gadget hc _ _ (fun B G => ?_)
  let r (s) := ((hc' s).realizes hm y hy G).some
  obtain ⟨f, ef, -⟩ := hd B (fun s => (r s).φ)
  have ef' s := DFunLike.congr_fun (ef s)
  have hr : Reads G y f := by
    intro s
    refine ⟨(r s).t, fun g i k => ⟨inc s ((c s).mat g i k), (ef' s _).trans ?_⟩⟩
    exact congrArg (fun M => M i k) ((r s).reads g)
  obtain ⟨g, eg, surj⟩ := G.strict.presentation_of_tangent f hs (Fin (bound p S Q.card))
    (by rw [Nat.card_fin]; exact card_relative G hc hr _ hf hb)
  refine ⟨g, surj, fun q hq _ => ?_⟩
  rw [hg ⟨q, hq⟩, eg]
  exact (ef' _ _).trans (r _).map_gap

private lemma system [CoproductTheory] (hc : ρ.Good) (hp : p ∈ S)
    {c : ∀ s : S, Chart F s.val} (hc' : ∀ s, Ready ρ S P s (c s))
    (m : ℕ) (ten : 10 ≤ m) (h : CanChoose ρ S m (Control ρ S)) :
    Nonempty (RingSystem ρ F S P) := by
  obtain ⟨D, inc, hd, ha, dim⟩ := CoproductTheory.coproduct _ (fun s => (c s).abs)
    (fun s => localDim p s.val) (fun s => (hc' s).dim)
  have hR := CoproductTheory.absDomain_ps ha (Fin (bound p S m))
  let gap (q : Nat.Primes) : D.ps (Fin (bound p S m)) :=
    if hq : q ∈ S then C (inc ⟨q, hq⟩ (c _).gap) else 0
  have hg (s : S) : gap s.val = C (inc s (c s).gap) := dite_eq_left s.property
  refine ⟨m, ten, frames p S, _, hR.strict, hR.domain, hR.torsionFree, ?_, gap, ?_, h.mono ?_⟩
  · rw [← budget hp, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    change ringKrullDim (MvPowerSeries _ _) ≤ _
    rw [mvPowerSeries_dim, Nat.card_fin]
    exact add_le_add_left dim _
  · intro q hq hn hw n
    rw [hg ⟨q, hq⟩, ← map_pow, ← map_pow]
    exact fun e => Chart.gap_pow _ ((hc' ⟨q, hq⟩).tame hn) hw n
      (hd.reflect_mem (fun s => (c s).abs.strict) (ps_reflect_mem e))
  · rintro Q rfl hm hQ
    exact handles hc hc' hd ha.strict hm hQ hg

end

theorem SystemExists.assemblyStep [CFT.Reciprocity] [LocalKW] [FrobeniusDensity]
    [CNL.CoproductTheory] (hw : WildBound) (hs : SelmerBound) : SystemExists := by
  intro p ρ hc S P hp hu ht
  obtain ⟨test, universal⟩ := hs p ρ hc
  obtain ⟨m, ten, h⟩ := canChoose hc test S (W := Control ρ S) (universal S hp hu)
  filter_upwards [eventually_all.mpr (eventually_ready hw hc ht), largeCoeff_fd p] with F hF _
  choose c hc' using hF
  exact system hc hp hc' m ten h

end OAI.NumberTheory.Transcendence.Modularity.Def
