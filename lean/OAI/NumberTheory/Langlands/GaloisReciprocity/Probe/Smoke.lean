module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SmolderAPI.Smolder
import OAI.NumberTheory.Langlands.LocalWD.Away.Parameter
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.WildInertia

/-!
# Common monodromy parameter near the identity
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

open ArithmeticGeometry.Langlands LieTheory.Langlands

open LocalWD.Away LocalWeil WeilDegree Filter Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    {ℓ : ℕ} [Fact ℓ.Prime]

private lemma wild_c (s : KummerSystem K ℓ) (hn : (resChar K).val ≠ ℓ)
    {g} (hg : g ∈ AbsGal.wild K) : s.c g = 0 := by
  have h1 : s.c 1 = 0 := by
    simpa using (s.mul 1 1)
  have he : (cyclo K ℓ g).val = 1 :=
    Subtype.ext (cycloQ_inertia hn (AbsGal.wild_le_inertia K hg))
  have hp (n : ℕ) : s.c (g ^ n) = n * s.c g := by
    induction n with
    | zero => simp [h1]
    | succ n ih => rw [pow_succ', s.mul, he, ih, Nat.cast_succ]; ring
  have ht := ((s.continuous.tendsto _).comp (AbsGal.tendsto_pow_wild K hg)).norm
  have hnrm : ‖((resChar K).val : ℤ_[ℓ])‖ = 1 :=
    PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.coprime_primes Fact.out (resChar K).prop).mpr hn.symm)
  simp only [Function.comp_def, hp, h1, norm_zero, norm_mul, Nat.cast_pow,
    norm_pow, hnrm, one_pow, one_mul] at ht
  exact norm_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)

private lemma cyclo_char (hn : (resChar K).val ≠ ℓ) (w : LocalWeil K) :
    incl (cyclo K ℓ (toGalois K w)).val = normChar _ _ w := by
  change algebraMap ℚ_[ℓ] _ (cycloQ K ℓ (toGalois K w)) = _
  rw [cycloQ_of_degree hn (deg w) (Multiplicative.toAdd.injective (degree_toGalois w)),
    map_zpow₀, map_natCast, normChar_apply]
  rfl

private lemma liftNear :
    ∃ j : AbsGal.inertia K → LocalWeil K, (∀ g, toGalois K (j g) = g) ∧
      Tendsto j (𝓝 1) (𝓝 1) := by
  choose j hj hj' using fun g : AbsGal.inertia K => exists_lift_na g.val 0 (by
    rw [((AbsGal.mem_inertia _ _).mp g.prop), Int.cast_zero]; rfl)
  have hj'' (g) : degree K (j g) = 1 := Multiplicative.toAdd.injective (hj' g)
  refine ⟨j, hj, (isClosedEmbedding_toGalois_degree (K := K)).isInducing.tendsto_nhds_iff.mpr ?_⟩
  simp only [Function.comp_def, hj, hj'', map_one]
  exact (continuous_subtype_val.tendsto 1).prodMk_nhds tendsto_const_nhds

private lemma near (s : KummerSystem K ℓ) (hs : ‖s.x‖ < 1)
    (hn : (resChar K).val ≠ ℓ)
    (X : FRep (QpBar ℓ) (AbsGal K)) (h : X.IsContinuous) :
    ∃ N : Module.End (QpBar ℓ) X, IsNilpotent N ∧
      ∀ᶠ g : AbsGal.inertia K in 𝓝 1, X.ρ g = endExp (incl (s.c g) • N) := by
  obtain ⟨D,e,he⟩ := exists_deligne s hs (cyclo_char hn) hn h
  change D ≃ₗ[QpBar ℓ] X at e
  let N := (e.conjAlgEquiv (QpBar ℓ)) D.N
  have hN : IsNilpotent N := D.nilpotent.map _
  refine ⟨N,hN,?_⟩
  obtain ⟨j,hj,hc⟩ := liftNear (K := K)
  filter_upwards [hc.eventually (D.openKer.eventually_eq 1)] with g hg
  rw [map_one] at hg
  apply LinearMap.ext
  refine e.surjective.forall.mpr (fun x => ?_)
  have hh := he (j g) x
  rw [parameter, hj, hg, Module.End.one_apply] at hh
  change X.ρ (toGalois K (j g)) (e x) = e _ at hh
  rw [hj] at hh
  rw [hh]
  have comm (x : D) : e (D.N x) = (1 : QpBar ℓ) • N (e x) := by
    rw [one_smul]
    change _ = e (D.N (e.symm (e x)))
    rw [LinearEquiv.symm_apply_apply]
  have h' := commute_exp_smul D.nilpotent hN e.toLinearMap 1 comm (incl (s.c g)) x
  rw [mul_one] at h'
  exact h'

public theorem smolderAPI : SmolderAPI where
  near q ℓ _ _ h := by
    have hn : (resChar ℚ_[q]).val ≠ ℓ := by simpa using h
    obtain ⟨s,hs⟩ := KummerSystem.exists_system (p := ℓ) (q : ℚ_[q])
      (by exact_mod_cast (Fact.out (p := q.Prime)).ne_zero)
    exact ⟨fun g => incl (s.c g),
      fun g hg => by dsimp only; rw [wild_c s hn hg, map_zero],
      near s (by rw [hs]; exact Padic.norm_p_lt_one) hn⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
