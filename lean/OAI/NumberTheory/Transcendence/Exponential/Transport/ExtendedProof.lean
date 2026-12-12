module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Extended
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Reduction
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady
public import OAI.NumberTheory.Transcendence.Exponential.Transport.PeakReady
import OAI.NumberTheory.Transcendence.Groups.VecSpan

/-! # EP transport: alternative formulation (proof) -/

namespace OAI.NumberTheory.Transcendence.Exponential.Transport

open Drive Matrix Filter
open scoped TensorProduct

variable {F K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime]
variable {ι : Type} [DecidableEq ι] [Fintype ι]
variable {ρ : qbar →+* ℂ_[p]}

omit [DecidableEq ι] [Fintype ι] in
private lemma excite {J : Type} [DecidableEq J] [Fintype J] {cmd : Type}
    {ℓ : Nat.Primes} {R : Pair K p J} {S : Scale ℓ} {π : Matrix ι J ℤ} {wt : J → ℕ}
    {c : ℕ} {g : cmd → GL J ℤ} {x}
    (h : K ≤ F) (hx : CanExcite R S π wt c g x) :
    CanExcite (R.baseChange h) S π wt c g x := by
  obtain ⟨t, _, ht, e, he, he', w, hw, hw'⟩ := hx
  refine ⟨t, _, ht, e, fun i => ?_, he', w, hw, hw'⟩
  exact ⟨(he i).left, (he i).right, (he i).tr, fun _ _ => (he i).pass _ _⟩

private lemma ready {X : Pair K p ι} (h : K ≤ F) (hr : X.Ready ρ) :
    (X.baseChange h).Ready ρ := by
  filter_upwards [hr] with ℓ hℓ
  obtain ⟨J, _, _, R, π, wt, d, hp, hwt, c, hc⟩ := hℓ
  refine ⟨J, _, _, R.baseChange h, π, wt, d,
    ⟨hp.left, hp.right, hp.tr, fun _ _ => hp.pass _ _⟩, hwt, c, ?_⟩
  filter_upwards [hc] with a ha
  filter_upwards [ha] with B hB
  filter_upwards [hB] with L hL
  obtain ⟨E, hE⟩ := hL
  refine ⟨E, ?_⟩
  intro Y _ _ v ε hε
  let v₀ : View R Y := ⟨v.promote, v.natural, v.entries, v.D, v.intertwine⟩
  obtain ⟨L', nf, ok⟩ := hE Y v₀ ε hε
  refine ⟨L', nf, ?_⟩
  filter_upwards [ok] with k hk
  obtain ⟨H, cmd, _, _, _, _, D, valid, exc, A, gates⟩ := hk
  refine ⟨H, cmd, _, _, ‹Nonempty H›, _, D, valid,
    ⟨fun i => excite h (exc.low i), fun i => excite h (exc.high i)⟩,
    A, ⟨gates.ref.height, gates.ref.near⟩, ?_⟩
  intro δ hd
  let s := Subgroup.inclusion (GK_antitone h)
  obtain ⟨A', br, endgame⟩ := gates.passage (s δ) hd
  exact ⟨A', ⟨br.height, br.near⟩, fun σ => endgame (s σ)⟩

private lemma mixed [Arith.FiniteTransfer] [Arith.HybridTransfer]
    (t : MixedTate.CurveType) (core : Transfer) (loop : LoopReady) (peak : PeakReady)
    [NumberField F] {X : Pair F p ι} (h : MixedPair X ρ) : X.Transports ρ := by
  refine transport_of_primitive t core ?_ h
  rintro κ _ _ Y ⟨M, _, Z, hm, hl, rfl⟩
  rcases hl with h|h
  · exact ⟨(loop Z _ h).1, ready hm (loop Z _ h).2.2⟩
  · exact ⟨(peak Z _ h).1, ready hm (peak Z _ h).2.2⟩

open Module

private lemma rank {W : Type} [AddCommGroup W] [Module ℚ W]
    [NumberField F] (X : Pair F p ι) (a : (ι → ℚ) →ₗ[ℚ] ℂ) (b : (ι → ℚ) →ₗ[ℚ] W)
    (h : ∀ C : Submodule ℚ (ι → ℚ), Set.InjOn a C → X.CanMove C (LinearMap.ker b)) :
    finrank ℚ (LinearMap.range a) ≤ finrank ℚ (LinearMap.range b) := by
  obtain ⟨C, hc⟩ := (LinearMap.ker a).exists_isCompl
  have inj : Set.InjOn a C := by
    intro x hx y hy hxy
    have : x - y ∈ LinearMap.ker a ⊓ C :=
      ⟨by simpa [sub_eq_zero] using hxy, C.sub_mem hx hy⟩
    simpa [hc.inf_eq_bot, sub_eq_zero] using this
  obtain ⟨ℓ, δ, σ, -, -, ht⟩ := (h C inj F).exists
  let P := Groups.glLinear (GeneralLinearGroup.map (algebraMap ℤ_[ℓ.1] ℚ_[ℓ.1])
    (X.pass ℓ δ σ))
  let M := (ellSpan ℓ C).map P.toLinearMap
  let N := ellSpan ℓ (LinearMap.ker b)
  change M ⊓ N = ⊥ at ht
  have span (S : Submodule ℚ (ι → ℚ)) :
      finrank ℚ_[ℓ.1] (ellSpan ℓ S) = finrank ℚ S :=
    Groups.finrank_vecSpan (Rat.castHom ℚ_[ℓ.1]) S
  have bound : finrank ℚ C + finrank ℚ (LinearMap.ker b) ≤ finrank ℚ (ι → ℚ) := by
    rw [← span, ← span (LinearMap.ker b), ← P.finrank_map_eq]
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, ht]
    simpa using (M ⊔ N).finrank_le
  have comp := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker a) C
  rw [hc.sup_eq_top, hc.inf_eq_bot, finrank_top, finrank_bot] at comp
  have := a.finrank_range_add_finrank_ker
  have := b.finrank_range_add_finrank_ker
  omega

private lemma span_int {W : Type} [AddCommGroup W] [Module ℚ W] (b : (ι → ℚ) →ₗ[ℚ] W) :
    Submodule.span ℚ (Set.range fun v : ι → ℤ => b fun i => v i) = LinearMap.range b := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    exact LinearMap.mem_range_self _ _
  · rintro _ ⟨v, rfl⟩
    rw [show v = ∑ i, Pi.single i (v i) by ext; simp [Finset.sum_apply, Pi.single_apply], map_sum]
    refine Submodule.sum_mem _ (fun i _ => ?_)
    have eq : Pi.single i (v i) =
        v i • (fun j : ι => (((Pi.single i 1 : ι → ℤ) j) : ℚ) : ι → ℚ) := by
      ext j; by_cases hj : j = i <;> simp [hj]
    rw [eq, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

public theorem FamilyTransport.assemblyStep [Arith.FiniteTransfer] [Arith.HybridTransfer]
    (t : MixedTate.CurveType) (core : Transfer) (loop : LoopReady) (peak : PeakReady) :
    FamilyTransport := by
  intro F _ p _ ρ ι _ _ X mx α B _ _ _ z hz τ hτ a b
  rw [span_int]
  refine (fun h => ⟨h, rank X a b h⟩) ?_
  let := (inclQbar F).toRingHom.toAlgebra
  let : IsScalarTower F qbar ℂ := .of_algebraMap_eq (fun _ => rfl)
  let := ρ.toAlgebra
  let := (ρ.comp (algebraMap F qbar)).toAlgebra
  let : IsScalarTower F qbar ℂ_[p] := .of_algebraMap_eq (fun _ => rfl)
  let g := Algebra.TensorProduct.includeRight (A := qbar) (B := B) (R := F)
  let τ' := GeneralLinearGroup.map g.toRingHom τ
  have compat {W : Type} [CommRing W] [Algebra F W] [Algebra qbar W]
      [IsScalarTower F qbar W] (w : B →ₐ[F] W) :
      GeneralLinearGroup.map
        (Algebra.TensorProduct.liftEquivRight F qbar B W w).toRingHom τ' =
      GeneralLinearGroup.map w.toRingHom τ := by
    ext
    simp [τ', g]
  let y : B →ₐ[F] ℂ_[p] := ⟨z, DFunLike.congr_fun hz⟩
  let z' := Algebra.TensorProduct.liftEquivRight F qbar B ℂ_[p] y
  let α' := inclQbar F ∘ α
  have ker : X.rightKernel α' τ' = LinearMap.ker b := by
    unfold b Pair.family Pair.rightKernel
    rw [LinearMap.ker_pi, ← (Algebra.TensorProduct.liftEquivRight F qbar B ℂ).iInf_comp]
    simp only [compat]
    rfl
  rw [← ker]
  intro C hc
  exact mixed t core loop peak mx α' _ z'.toRingHom z'.comp_algebraMap τ'
    ((compat y).trans hτ) C hc

end OAI.NumberTheory.Transcendence.Exponential.Transport
