module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMap
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmAveraging

/-!
# Smoothness, admissibility, and averaging

The averaging projector `π.avg K` is defined for any subgroup
(fallback zero); its main properties apply for smooth representations
over characteristic zero and K compact (not necessarily open).
This yields stability of admissibility under quotients.

For local profiniteness use `T2Space`, `LocallyCompactSpace`, `IsTopologicalGroup`
and `TotallyDisconnectedSpace`.

-/

@[expose] public section
noncomputable section

open Function Filter
open scoped Topology

namespace Rep

variable {R G H : Type*} [Group G] [Group H]

section
variable [CommRing R] {π : Rep R G} {σ : Rep R G} {K : Subgroup G}

/-- The averaging projector. -/
def avg (π : Rep R G) (K : Subgroup G) : Module.End R π :=
  (π.res' K).ρ.avgEnd

theorem avg_mem (π : Rep R G) (K : Subgroup G) (x : π) : π.avg K x ∈ π.Fixed K := by
  by_cases h : (π.res' K).ρ.HasAvg
  · exact fun g => h.self_avgEnd g x
  · rw [avg, Representation.avgEnd, dite_eq_right h]
    exact (π.Fixed K).zero_mem

theorem ρ_avg (π : Rep R G) {g : G} (hg : g ∈ K) (x : π) :
    π.ρ g (π.avg K x) = π.avg K x :=
  π.mem_Fixed.mp (π.avg_mem K x) g hg

theorem avg_ρ (π : Rep R G) {g : G} (hg : g ∈ K) (x : π) :
    π.avg K (π.ρ g x) = π.avg K x := by
  by_cases h : (π.res' K).ρ.HasAvg
  · exact h.avgEnd_self ⟨g, hg⟩ x
  · rw [avg, Representation.avgEnd, dite_eq_right h]
    rfl

@[simp] theorem avg_avg (π : Rep R G) (K : Subgroup G) (x : π) :
    π.avg K (π.avg K x) = π.avg K x := by
  by_cases h : (π.res' K).ρ.HasAvg
  · exact h.avgEnd_avgEnd x
  · rw [avg, Representation.avgEnd, dite_eq_right h]
    rfl

def avgFixed (π : Rep R G) (K : Subgroup G) : π →ₗ[R] π.Fixed K :=
  (π.avg K).codRestrict _ (π.avg_mem K)

@[simp] theorem coe_avgFixed (π : Rep R G) (K : Subgroup G) (x : π) :
    (π.avgFixed K x : π) = π.avg K x := rfl

theorem avg_twist (π : Rep R G) {χ : G →* R} (hχ : ∀ g ∈ K, χ g = 1) :
    (π.twist χ).avg K = π.avg K := by
  unfold avg
  congr 1
  ext g
  rw [res'_ρ, res'_ρ, twist_ρ, hχ _ g.2, one_smul]

def stab (π : Rep R G) (x : π) : Subgroup G :=
  letI : MulAction G π := MulAction.compHom π π.ρ
  MulAction.stabilizer G x

theorem mem_stab {x : π} {g : G} : g ∈ π.stab x ↔ π.ρ g x = x := Iff.rfl

theorem le_stab {x : π} : K ≤ π.stab x ↔ x ∈ π.Fixed K :=
  ⟨fun h g => h g.2, fun h g hg => h ⟨g, hg⟩⟩

variable [TopologicalSpace G]

namespace IsSmooth

theorem of_injective (hs : σ.IsSmooth) (f : π.Hom' σ) (hf : Injective f) : π.IsSmooth :=
  fun x => (hs (f x)).mono fun g h => hf ((f.map_ρ g x).trans h)

theorem of_surjective (hp : π.IsSmooth) (f : π.Hom' σ) (hf : Surjective f) : σ.IsSmooth := by
  rintro y
  obtain ⟨x, rfl⟩ := hf y
  exact (hp x).mono fun g h => by rw [← f.map_ρ, h]

theorem of_isEquiv (hp : π.IsSmooth) (e : π.IsEquiv σ) : σ.IsSmooth :=
  hp.of_surjective e.equiv.hom' e.equiv.surjective

theorem pull [TopologicalSpace H] (hp : π.IsSmooth) {i : H →* G} (hi : Continuous i) :
    (π.pull i).IsSmooth := fun x =>
  (show Tendsto i (𝓝 1) (𝓝 1) by simpa using hi.tendsto 1).eventually (hp x)

theorem res' (hp : π.IsSmooth) (K : Subgroup G) : (π.res' K).IsSmooth :=
  hp.pull continuous_subtype_val

theorem twist (hp : π.IsSmooth) {χ : G →* R} (hχ : IsLocallyConstant χ) :
    (π.twist χ).IsSmooth := by
  intro x
  filter_upwards [hp x, hχ.eventually_eq 1] with g h h'
  rw [twist_ρ, h', map_one, one_smul]
  exact h

theorem dsum {ι : Type*} {P : ι → Rep R G} (hp : ∀ i, (P i).IsSmooth) :
    (dsum P).IsSmooth := by
  classical
  intro x
  induction x using dsum_induction with
  | zero => simp
  | single i x => exact (hp i x).mono fun g h => by rw [← (dsumIn P i).map_ρ, h]
  | add x y hx hy =>
    filter_upwards [hx, hy] with _ hg hg'
    rw [map_add, hg, hg']

theorem of_locallyConstant (hp : IsLocallyConstant π.ρ) : π.IsSmooth :=
  fun _ => (hp.eventually_eq 1).mono fun _ h => by rw [h, map_one]; rfl

theorem of_open (hp : ∀ x : π, ∃ K : Subgroup G, IsOpen (K : Set G) ∧ x ∈ π.Fixed K) :
    π.IsSmooth := by
  intro x
  obtain ⟨U, hopen, hx⟩ := hp x
  filter_upwards [hopen.mem_nhds U.one_mem] using π.mem_Fixed.mp hx

variable [IsTopologicalGroup G]

theorem lc (hp : π.IsSmooth) (x : π) : IsLocallyConstant fun g => π.ρ g x := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have t : Tendsto (fun g => a⁻¹ * g) (𝓝 a) (𝓝 1) := by
    simpa using (continuous_id.const_mul a⁻¹).tendsto a
  filter_upwards [t.eventually (hp x)] with g h
  simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
    using congrArg (π.ρ a) h

theorem eventually_fg (hp : π.IsSmooth) {S : Submodule R π} (hS : S.FG) (a : G) :
    ∀ᶠ g in 𝓝 a, ∀ x ∈ S, π.ρ g x = π.ρ a x := by
  obtain ⟨s, rfl⟩ := hS
  have e : ∀ᶠ g in 𝓝 a, ∀ x ∈ s, π.ρ g x = π.ρ a x :=
    s.eventually_all.mpr fun x _ => (hp.lc x).eventually_eq a
  filter_upwards [e] with g h x hx using LinearMap.eqOn_span (fun y => h y) hx

theorem lc_of_finite (hp : π.IsSmooth) [Module.Finite R π] : IsLocallyConstant π.ρ :=
  (IsLocallyConstant.iff_eventually_eq _).mpr fun a =>
    (hp.eventually_fg Module.Finite.fg_top a).mono fun _ h =>
      LinearMap.ext fun x => h x True.intro

theorem stab_isOpen (hp : π.IsSmooth) (x : π) : IsOpen (π.stab x : Set G) :=
  (π.stab x).isOpen_of_mem_nhds (g := 1) (hp x)

theorem finite_orbit (hp : π.IsSmooth) [CompactSpace G] (x : π) :
    (Set.range fun g => π.ρ g x).Finite :=
  (hp.lc x).range_finite

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem exists_co (hp : π.IsSmooth) (x : π) :
    ∃ K : Subgroup G, K.IsCO ∧ x ∈ π.Fixed K :=
  let ⟨K, hK, h⟩ := Subgroup.exists_co (hp x)
  ⟨K, hK, π.mem_Fixed.mpr fun _ hg => h hg⟩

theorem exists_co_fg (hp : π.IsSmooth) {S : Submodule R π} (hS : S.FG) :
    ∃ K : Subgroup G, K.IsCO ∧ S ≤ π.Fixed K := by
  obtain ⟨K, hK, h⟩ := Subgroup.exists_co (hp.eventually_fg hS 1)
  refine ⟨K, hK, fun x hx => π.mem_Fixed.mpr fun g hg => ?_⟩
  simpa using h hg x hx

end IsSmooth

theorem IsEquiv.smooth_iff (e : π.IsEquiv σ) : π.IsSmooth ↔ σ.IsSmooth :=
  ⟨fun h => h.of_isEquiv e, fun h => h.of_isEquiv e.symm⟩

/-! ## Admissibility -/

namespace IsAdm

theorem of_isEquiv (hp : π.IsAdm) (e : π.IsEquiv σ) : σ.IsAdm :=
  ⟨hp.smooth.of_isEquiv e, fun K hK =>
    have := hp.finite K hK
    Module.Finite.equiv (e.equiv.fixed K)⟩

theorem pull [TopologicalSpace H] (hp : π.IsAdm) {i : H →* G} (hi : Continuous i)
    (ho : IsOpenMap i) : (π.pull i).IsAdm :=
  ⟨hp.smooth.pull hi, fun L hL => by rw [Fixed_pull]; exact hp.finite _ (ho _ hL)⟩

theorem res' (hp : π.IsAdm) (hK : IsOpen (K : Set G)) : (π.res' K).IsAdm :=
  hp.pull continuous_subtype_val hK.isOpenMap_subtype_val

variable [IsNoetherianRing R]

theorem of_injective (hs : σ.IsAdm) (f : π.Hom' σ) (hf : Injective f) : π.IsAdm :=
  ⟨hs.smooth.of_injective f hf, fun K hK =>
    have := hs.finite K hK
    Module.Finite.of_injective _ (f.injective_fixed hf K)⟩

theorem of_finite [Module.Finite R π] (hp : π.IsSmooth) : π.IsAdm :=
  ⟨hp, fun _ _ => inferInstance⟩

theorem of_co [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] (hp : π.IsSmooth)
    (h : ∀ K : Subgroup G, K.IsCO → Module.Finite R (π.Fixed K)) : π.IsAdm :=
  ⟨hp, fun K hK =>
    let ⟨L, hL, hLK⟩ := Subgroup.exists_co (hK.mem_nhds K.one_mem)
    have := h L hL
    Module.Finite.of_injective _ (Submodule.inclusion_injective (π.Fixed_anti hLK))⟩

theorem twist (hp : π.IsAdm) {χ : G →* R} (hχ : IsLocallyConstant χ) :
    (π.twist χ).IsAdm := by
  refine ⟨hp.smooth.twist hχ, fun K hK => ?_⟩
  let L := K ⊓ χ.ker
  have hL : IsOpen (L : Set G) := hK.inter (hχ {1})
  have : Module.Finite R ((π.twist χ).Fixed L) := by
    rw [Fixed_twist π χ (by exact fun _ hg => hg.2)]
    exact hp.finite _ hL
  exact Module.Finite.of_injective _ (Submodule.inclusion_injective
    ((π.twist χ).Fixed_anti (show L ≤ K from inf_le_left)))

end IsAdm

theorem IsEquiv.adm_iff (e : π.IsEquiv σ) : π.IsAdm ↔ σ.IsAdm :=
  ⟨fun h => h.of_isEquiv e, fun h => h.of_isEquiv e.symm⟩

end

/-! ## Compact averaging -/

variable [Field R] [CharZero R] {π : Rep R G} {σ : Rep R G}
  [TopologicalSpace G] [IsTopologicalGroup G] {K L : Subgroup G}

namespace IsSmooth

variable (hp : π.IsSmooth)
include hp

theorem hasAvg [CompactSpace G] : π.ρ.HasAvg := by
  refine π.ρ.hasAvg_of_finite fun x => ?_
  let U := π.stab x
  have := U.quotient_finite_of_isOpen (hp.stab_isOpen x)
  have : U.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hn : U.normalCore.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  exact ⟨U.normalCore, inferInstance, hn, isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn),
    fun _ hg => U.normalCore_le hg⟩

variable (hK : IsCompact (K : Set G))
include hK

theorem hasAvg_res : (π.res' K).ρ.HasAvg :=
  have := isCompact_iff_compactSpace.mp hK
  (hp.res' K).hasAvg

theorem avg_of_mem {x : π} (hx : x ∈ π.Fixed K) : π.avg K x = x :=
  (hp.hasAvg_res hK).avgEnd_of_mem x hx

theorem apply_avg {V : Type*} [AddCommGroup V] [Module R V] (f : π →ₗ[R] V)
    (hf : ∀ g ∈ K, ∀ x, f (π.ρ g x) = f x) (x : π) :
    f (π.avg K x) = f x :=
  (hp.hasAvg_res hK).apply_avgEnd f (fun g => hf _ g.2) x

/-- Characterization by right invariance and identity on fixed vectors.
Does not require a separate condition of left invariance. -/
theorem eq_avg (f : Module.End R π) (hf : ∀ g ∈ K, ∀ x, f (π.ρ g x) = f x)
    (h : ∀ x ∈ π.Fixed K, f x = x) :
    f = π.avg K :=
  LinearMap.ext fun x => (hp.apply_avg hK f hf x).symm.trans (h _ (π.avg_mem K x))

theorem avg_fixed (x : π.Fixed K) : π.avg K x = x :=
  hp.avg_of_mem hK x.2

theorem avgFixed_fixed (x : π.Fixed K) : π.avgFixed K x = x :=
  Subtype.ext (hp.avg_fixed hK x)

theorem avg_avg_of_le (h : K ≤ L) (x : π) :
    π.avg K (π.avg L x) = π.avg L x :=
  hp.avg_of_mem hK (π.Fixed_anti h (π.avg_mem L x))

theorem avg_avg_of_ge (h : K ≤ L) (x : π) :
    π.avg L (π.avg K x) = π.avg L x :=
  hp.apply_avg hK _ (fun _ hg => π.avg_ρ (h hg)) x

/-- Naturality if `f` intertwines each action with some action of the other subgroup. -/
theorem map_avg_of_match [TopologicalSpace H] [IsTopologicalGroup H] {τ : Rep R H}
    (ht : τ.IsSmooth) {U : Subgroup H} (hU : IsCompact (U : Set H))
    (f : π →ₗ[R] τ)
    (hl : ∀ g ∈ K, ∃ a ∈ U, ∀ x, f (π.ρ g x) = τ.ρ a (f x))
    (hr : ∀ a ∈ U, ∃ g ∈ K, ∀ x, f (π.ρ g x) = τ.ρ a (f x))
    (x : π) : f (π.avg K x) = τ.avg U (f x) := by
  calc
    _ = τ.avg U (f (π.avg K x)) := by
      refine (ht.avg_of_mem hU (τ.mem_Fixed.mpr fun a ha => ?_)).symm
      obtain ⟨g, hg, e⟩ := hr a ha
      rw [← e, π.ρ_avg hg]
    _ = _ := by
      refine hp.apply_avg hK (τ.avg U ∘ₗ f) (fun g hg y => ?_) x
      obtain ⟨a, ha, e⟩ := hl g hg
      rw [LinearMap.comp_apply, LinearMap.comp_apply, e, τ.avg_ρ ha]

theorem map_avg (hs : σ.IsSmooth) (f : π →ₗ[R] σ)
    (hf : ∀ g ∈ K, ∀ x, f (π.ρ g x) = σ.ρ g (f x)) (x : π) :
    f (π.avg K x) = σ.avg K (f x) :=
  (hp.hasAvg_res hK).map (hs.hasAvg_res hK) f (fun g => hf _ g.2) x

omit hK in
theorem avg_pull [TopologicalSpace H] [IsTopologicalGroup H]
    {i : H →* G} (hi : Continuous i) {U : Subgroup H} (hU : IsCompact (U : Set H)) :
    (π.pull i).avg U = π.avg (U.map i) := by
  apply LinearMap.ext
  intro x
  refine (hp.pull hi).map_avg_of_match hU hp (U := U.map i) (hU.image hi)
    LinearMap.id (fun a ha => ⟨_, ⟨a, ha, rfl⟩, fun _ => rfl⟩) ?_ x
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨_, ha, fun _ => rfl⟩

theorem conj_avg (a : G) (x : π) :
    π.ρ a (π.avg K x) = π.avg (K.map (MulAut.conj a)) (π.ρ a x) := by
  let i : G →* G := MulAut.conj a
  have hi : Continuous i := (continuous_id.const_mul a).mul_const a⁻¹
  have he (g y) : π.ρ a (π.ρ g y) = π.ρ (i g) (π.ρ a y) := by
    simp only [← Module.End.mul_apply, ← map_mul, show i g = a * g * a⁻¹ from rfl,
      inv_mul_cancel_right]
  refine hp.map_avg_of_match hK hp (U := K.map i) (hK.image hi) _
    (fun g hg => ⟨_, ⟨g, hg, rfl⟩, he g⟩) ?_ x
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨_, hg, he g⟩

theorem normalizer_avg {a : G} (ha : a ∈ Subgroup.normalizer (K : Set G)) (x : π) :
    π.ρ a (π.avg K x) = π.avg K (π.ρ a x) := by
  rw [hp.conj_avg hK, Subgroup.mem_normalizer_iff_map_conj_eq.mp ha]

/-! ### Coset sums -/

theorem sum_avg_of_bijective {ι : Type*} [Fintype ι] (L : Subgroup G)
    (s : ι → K) (hs : Bijective (fun i => (s i : K ⧸ L.subgroupOf K)))
    {x : π} (hx : x ∈ π.Fixed L) :
    ∑ i, π.ρ (s i) x = (Fintype.card ι : R) • π.avg K x := by
  have hc : Fintype.card ι = (L.subgroupOf K).index := by
    rw [← Nat.card_eq_fintype_card, Nat.card_congr (.ofBijective _ hs), Subgroup.index_eq_card]
  rw [hc, Nat.cast_smul_eq_nsmul]
  exact (hp.hasAvg_res hK).sum_eq_of_bijective (L.subgroupOf K) s hs
    (fun g hg => π.mem_Fixed.mp hx g hg)

theorem avg_eq_of_bijective {ι : Type*} [Fintype ι] (L : Subgroup G)
    (s : ι → K) (hs : Bijective (fun i => (s i : K ⧸ L.subgroupOf K)))
    {x : π} (hx : x ∈ π.Fixed L) :
    π.avg K x = (Fintype.card ι : R)⁻¹ • ∑ i, π.ρ (s i) x := by
  have := hs.surjective.nonempty
  rw [hp.sum_avg_of_bijective hK L s hs hx,
    inv_smul_smul₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero))]

theorem avg_eq_cosets [Fintype (K ⧸ L.subgroupOf K)] {x : π} (hx : x ∈ π.Fixed L) :
    π.avg K x = (L.relIndex K : R)⁻¹ • ∑ g : K ⧸ L.subgroupOf K, π.ρ g.out x := by
  rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  exact hp.avg_eq_of_bijective hK L (fun g : K ⧸ L.subgroupOf K => g.out) (by simp) hx

theorem avg_partition (hL : IsCompact (L : Set G)) (hle : L ≤ K)
    {ι : Type*} [Fintype ι] (s : ι → K) (hs : Bijective (fun i => (s i : K ⧸ L.subgroupOf K)))
    (x : π) :
    π.avg K x = (Fintype.card ι : R)⁻¹ • ∑ i, π.ρ (s i) (π.avg L x) :=
  (hp.avg_avg_of_ge hL hle x).symm.trans
    (hp.avg_eq_of_bijective hK L s hs (π.avg_mem _ x))

theorem avg_in_submodule (S : Submodule R π) {x : π} (h : ∀ g ∈ K, π.ρ g x ∈ S) :
    π.avg K x ∈ S := by
  have := isCompact_iff_compactSpace.mp hK
  let U := (π.stab x).subgroupOf K
  have := U.quotient_finite_of_isOpen ((hp.stab_isOpen x).preimage continuous_subtype_val)
  let := Fintype.ofFinite (K ⧸ U)
  rw [hp.avg_eq_cosets hK (L := π.stab x) (le_stab.mp le_rfl)]
  exact S.smul_mem _ (S.sum_mem fun g _ => h g.out g.out.2)

end IsSmooth

namespace Hom'

variable (f : π.Hom' σ) (hp : π.IsSmooth) (hs : σ.IsSmooth) (hK : IsCompact (K : Set G))
include hp hs hK

theorem map_avg (x : π) : f (π.avg K x) = σ.avg K (f x) :=
  hp.map_avg hK hs f.toLinearMap (fun g _ => f.map_ρ g) x

theorem fixed_avgFixed (x : π) : f.fixed K (π.avgFixed K x) = σ.avgFixed K (f x) :=
  Subtype.ext (f.map_avg hp hs hK x)

omit hs in
theorem surjective_fixed (hf : Surjective f) : Surjective (f.fixed K) := by
  have hs := hp.of_surjective f hf
  intro y
  obtain ⟨x, hx⟩ := hf y
  exact ⟨π.avgFixed K x, by rw [f.fixed_avgFixed hp hs hK, hx, hs.avgFixed_fixed hK]⟩

end Hom'

theorem Equiv'.map_avg (e : π.Equiv' σ) (hp : π.IsSmooth)
    (hK : IsCompact (K : Set G)) (x : π) : e (π.avg K x) = σ.avg K (e x) :=
  e.hom'.map_avg hp (hp.of_isEquiv e.isEquiv) hK x

theorem IsAdm.of_surjective [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (hp : π.IsAdm) (f : π.Hom' σ) (hf : Surjective f) : σ.IsAdm :=
  .of_co (hp.smooth.of_surjective f hf) fun K hK =>
    have := hp.finite K hK.isOpen
    Module.Finite.of_surjective _ (f.surjective_fixed hp.smooth hK.isCompact hf)

end Rep
