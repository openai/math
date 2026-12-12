module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmTrace
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult
public import Mathlib.Basic.Complex.Basic
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmExtract
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmSum
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBinary
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Detecting multiplicity spaces by traces

Extraction followed by evaluation is a matrix unit that can be realized by
the group algebra on any two given finite-dimensional subspaces in any two
semisimple representations. We do so on a level on which the evaluation
vector is fixed. Its trace, even with an extra test on a second group, is then
easy via cyclicity. We apply this to recognition of representations from coset
traces, and to isolating a spectral difference despite a possible error term
through the abelianization.
-/

@[expose] public section
noncomputable section

namespace Rep

open Module Filter
open scoped Topology

namespace ProductPf

variable {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}

private theorem switch {π : Rep.{0} ℂ G} (hp : π.IsAdm) {K : Subgroup G} (hK : K.IsCO)
    {V : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {a : Fin n → ℂ} {g : Fin n → G}
    (d : π.Fixed K →ₗ[ℂ] V) (e : V →ₗ[ℂ] π.Fixed K)
    {T : End ℂ V} (hT : ∀ f, d (e f) = T f)
    (hs : ∀ x, (e (d x) : π) = π.avg K (∑ i, a i • π.ρ (g i) x)) :
    ∑ i, a i * π.cosetTrace (g i) K = LinearMap.trace ℂ _ T := by
  have := hp.finite K hK.isOpen
  have he : e ∘ₗ d = ∑ i, a i • π.cosetEnd (g i) K :=
    LinearMap.ext fun x => Subtype.ext (by
      simp only [LinearMap.comp_apply, hs, LinearMap.sum_apply, LinearMap.smul_apply,

        Submodule.coe_sum, Submodule.coe_smul_of_tower, coe_cosetEnd, map_sum, map_smul])
  rw [← show d ∘ₗ e = T from LinearMap.ext hT, LinearMap.trace_comp_comm', he]
  simp only [map_sum, map_smul, smul_eq_mul, cosetTrace_def]

variable [IsTopologicalGroup G] {τ : Rep.{0} ℂ G}

private theorem probe {π : Rep.{0} ℂ G} (hp : π.IsAdm) (hps : π.IsSS)
    (ht : τ.IsAI) {K : Subgroup G} (hK : K.IsCO)
    {y : τ} (hy : y ∈ τ.Fixed K) {ℓ : τ →ₗ[ℂ] ℂ} (hℓ : ℓ y = 1)
    {a : Fin n → ℂ} {g : Fin n → G}
    (hs : ∀ x ∈ π.Fixed K, extract τ π ℓ x y = ∑ i, a i • π.ρ (g i) x) :
    ∑ i, a i * π.cosetTrace (g i) K = finrank ℂ (τ.Hom' π) := by
  have := hp.finite_hom ht.irred
  rw [← LinearMap.trace_one]
  refine switch hp hK (extract τ π ℓ ∘ₗ (π.Fixed K).subtype)
    ((τ.evalHom π y).codRestrict _ fun f => f.mem_Fixed hy) (fun f => ?_) (fun x => ?_)
  · change extract τ π ℓ (f y) = f
    rw [ht.extract_apply hps, hℓ, one_smul]
  · rw [← hs x x.2, hp.smooth.avg_of_mem hK.isCompact (Hom'.mem_Fixed _ hy)]
    rfl

theorem isEquiv_of_cosetTrace [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] {π σ : Rep.{0} ℂ G}
    (hp : π.IsAdm) (hps : π.IsSS) (hs : σ.IsAdm) (hss : σ.IsSS)
    (h : ∀ K : Subgroup G, K.IsCO → ∀ g, π.cosetTrace g K = σ.cosetTrace g K) :
    π.IsEquiv σ := by
  refine hps.isEquiv hp hss hs (fun τ ht => ?_)
  have := ht.nontrivial
  obtain ⟨y,hy⟩ := exists_ne (0 : τ)
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ hy
  obtain ⟨K,hK,hfy⟩ := ht.smooth.exists_co y
  have := hp.finite K hK.isOpen
  have := hs.finite K hK.isOpen
  obtain ⟨n,a,g,hp',hs'⟩ := ht.extract_density_two_sum hps ℓ hss y (π.Fixed K) (σ.Fixed K)
  rw [← Nat.cast_inj (R := ℂ),
    ← probe hp hps ht hK hfy hℓ hp', ← probe hs hss ht hK hfy hℓ hs']
  simp only [h K hK]

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {π : Rep.{0} ℂ (G × H)} {K : Subgroup H} {L : Subgroup G}

private theorem avg_eval (hp : π.IsAdm) (ht : τ.IsAI) (hK : K.IsCO) (hL : L.IsCO)
    {y : τ} (hy : y ∈ τ.Fixed L) (f : π.mult τ) :
    ((π.mult τ).avg K f) y = π.avg (L.prod K) (f y) := by
  refine (mult_adm hp ht).smooth.map_avg_of_match hK.isCompact hp.smooth
    (hL.prod hK).isCompact (π.multEval τ y).toLinearMap ?_ ?_ f
  · exact fun k hk => ⟨(1,k), ⟨L.one_mem,hk⟩, fun _ => rfl⟩
  · rintro ⟨g,k⟩ ⟨hg,hk⟩
    refine ⟨k,hk,fun f => ?_⟩
    change ((π.mult τ).ρ k f) y = π.ρ (g,k) (f y)
    rw [← mult_apply_pair, τ.mem_Fixed.mp hy g hg]

local notation "inl" => MonoidHom.inl G H

private theorem probe_mult (hp : π.IsAdm) (hps : (π.pull inl).IsSS)
    (ht : τ.IsAI) (hK : K.IsCO) (hL : L.IsCO)
    {y : τ} {ℓ : τ →ₗ[ℂ] ℂ} {a : Fin n → ℂ} {g : Fin n → G}
    (hs : ∀ x ∈ π.Fixed (L.prod K),
      extract τ (π.pull inl) ℓ x y = ∑ i, a i • π.ρ (g i,1) x)
    (u : H) (c : G) (hy : τ.ρ c y ∈ τ.Fixed L) :
    ∑ i, a i * π.cosetTrace (c*g i,u) (L.prod K) =
      ℓ (τ.ρ c y) * (π.mult τ).cosetTrace u K := by
  have := (mult_adm hp ht).finite K hK.isOpen
  let D : π →ₗ[ℂ] π.mult τ := extract τ (π.pull inl) ℓ
  rw [(π.mult τ).cosetTrace_def, ← smul_eq_mul, ← map_smul]
  refine switch hp (hL.prod hK)
    (a := a) (g := fun i => (c*g i,u))
    ((π.mult τ).avgFixed K ∘ₗ (π.mult τ).ρ u ∘ₗ D ∘ₗ (π.Fixed (L.prod K)).subtype)
    (fixedEval π K hy) (fun f => ?_) (fun x => ?_)
  · have he : D (f.val (τ.ρ c y)) = ℓ (τ.ρ c y) • f.val := ht.extract_apply hps ℓ _ _
    change (π.mult τ).avgFixed K ((π.mult τ).ρ u (D (f.val (τ.ρ c y)))) = _
    rw [he, map_smul, map_smul]
    rfl
  · change ((π.mult τ).avg K ((π.mult τ).ρ u (D x))) (τ.ρ c y) = _
    have he : D x y = _ := hs x x.2
    rw [avg_eval hp ht hK hL hy, mult_apply_pair, he, map_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by
      rw [map_smul, ← End.mul_apply, ← map_mul]
      simp

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem isolate
    {H' : Type} [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H']
    {σ : Rep.{0} ℂ (G × H')} {K' : Subgroup H'}
    (hp : π.IsAdm) (hps : π.IsSS) (hs : σ.IsAdm) (hss : σ.IsSS) (ht : τ.IsAI)
    (hn : ∃ x y, ¬ Commute (τ.ρ x) (τ.ρ y))
    (hK : K.IsCO) (hK' : K'.IsCO)
    (u : H) (u' : H')
    (h : ∀ L : Subgroup G, L.IsCO →
      let F g := π.cosetTrace (g,u) (L.prod K) + σ.cosetTrace (g,u') (L.prod K')
      ∀ x y g : G, F (x*y*x⁻¹*y⁻¹*g) = F g) :
    (π.mult τ).cosetTrace u K + (σ.mult τ).cosetTrace u' K' = 0 := by
  obtain ⟨x,y,hn⟩ := hn
  obtain ⟨v,hv⟩ : ∃ v, τ.ρ (x*y) v ≠ τ.ρ (y*x) v := by
    by_contra! e
    exact hn (show τ.ρ x * _ = _ by rw [← map_mul, ← map_mul]; exact LinearMap.ext e)
  obtain ⟨ℓ,hℓ⟩ := Projective.exists_dual_eq_one ℂ (sub_ne_zero.mpr hv)
  rw [map_sub] at hℓ
  obtain ⟨L₁,h₁,hv₁⟩ := ht.smooth.exists_co (τ.ρ (x*y) v)
  obtain ⟨L₂,h₂,hv₂⟩ := ht.smooth.exists_co (τ.ρ (y*x) v)
  let L := L₁ ⊓ L₂
  have hL : L.IsCO := h₁.inf h₂
  have := hp.finite _ (hL.prod hK).isOpen
  have := hs.finite _ (hL.prod hK').isOpen
  have sp := ss_inl hp hps
  have ss := ss_inl hs hss
  obtain ⟨n,a,g,hp',hs'⟩ := ht.extract_density_two_sum sp ℓ ss v
    (π.Fixed (L.prod K)) (σ.Fixed (L.prod K'))
  let F g := π.cosetTrace (g,u) (L.prod K) + σ.cosetTrace (g,u') (L.prod K')
  have step (c : G) (hc : τ.ρ c v ∈ τ.Fixed L) :
      ∑ i, a i * F (c*g i) =
        ℓ (τ.ρ c v) * ((π.mult τ).cosetTrace u K + (σ.mult τ).cosetTrace u' K') := by
    simp only [F, mul_add, Finset.sum_add_distrib]
    rw [probe_mult hp sp ht hK hL hp' u c hc, probe_mult hs ss ht hK' hL hs' u' c hc]
  rw [← one_mul ((π.mult τ).cosetTrace u K + _), ← hℓ, sub_mul,
    ← step _ (τ.Fixed_anti inf_le_left hv₁), ← step _ (τ.Fixed_anti inf_le_right hv₂)]
  refine sub_eq_zero.mpr (Finset.sum_congr rfl fun i _ => congrArg (a i * ·) ?_)
  have eq : x*y*x⁻¹*y⁻¹*(y*x*g i) = x*y*g i := by simp [mul_assoc]
  exact eq ▸ (show F _ = F _ from h L hL x y (y*x*g i))

end ProductPf

end Rep
