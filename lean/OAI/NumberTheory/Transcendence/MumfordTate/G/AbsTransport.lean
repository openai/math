module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.SubTransport
public import OAI.NumberTheory.Transcendence.MumfordTate.G.SysConjugate
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.Groups.BotTwist
import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup
import OAI.NumberTheory.Transcendence.Groups.Group.Basic

/-!
# Comparison implies absolute transport

Transport for conjugate systems, assuming comparison. Here we derive
the results in terms of groups, not yet interpreting Hodge vectors
and Hodge substructures.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MumfordTate

variable {geo : GeoPred} {σ : GalC} {K L : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : Sys K n} {Y : Sys L n} {c : Nat.Primes → GL n ℂ}

namespace Groups.RSys

lemma Comparison.group_le_normalizer_mt (h : X.Comparison) :
    X.group ≤ Subgroup.normalizer (X.mt RI.hod) := by
  rw [h.mt_eq]
  exact Subgroup.le_normalizer.trans (normalizer_le_normalizer_zIdentityComponent _)

lemma Comparison.transport_self (h : X.Comparison) (hs : Fixes σ K) :
    Transport σ X X (fun ℓ => X.rho ℓ hs.resGK) (X.mt RI.hod) (X.mt RI.hod) where
  conj a :=
    (Subgroup.mem_normalizer_iff.mp (h.group_le_normalizer_mt (X.jump_mem_group hs)) a).symm
  twists τ := by rw [h.mt_eq]; exact h.twists (X.jump_mem_group hs) τ
  coset ℓ := by rw [h.mt_eq]; exact h.jump_component ℓ hs

end Groups.RSys

namespace MumfordTate

lemma ComparisonAll.etale_bot (hp : ComparisonAll geo) :
    AllRat geo (fun _ _ _ Z => Z.Etale) :=
  fun X hx => (hp X hx).etale

lemma SysConjugate.transport (h : SysConjugate geo σ X Y c) (hp : ComparisonAll geo) :
    X.Transport σ Y c (X.mt RI.hod) (Y.mt RI.hod) := by
  refine h.transport_restrict le_top le_top RI.hod RI.hod ?_
  rintro _ _ _ _ _ _ ⟨Z, hz, rfl, rfl, he⟩
  rw [funext he]
  exact ((hp Z hz).transport_self (.bot σ)).congr rfl

lemma SysConjugate.subTransport [NumberField L]
    (h : SysConjugate geo σ X Y c) (hp : ComparisonAll geo) (hc : GeoClosed geo)
    (hs : ConjugateField σ K L) :
    RSys.SubTransport σ X Y c := by
  intro U hU
  obtain ⟨hr, _, hd, he⟩ := (h.transport hp).subspace hU.defined
    (fun _ ha => hU.stable_group (X.mt_le_group RI.hod ha))
  let ℓ : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hiff := (hp Y (h.geo_right hc)).toArithmeticComparison.isSub_iff_et ℓ
    (U := glSub (X.bridge Y σ) U)
  refine ⟨hiff.mpr ⟨hr, fun τ' => ?_⟩, hd, he⟩
  obtain ⟨τ, ht⟩ := hs.exists_left τ'
  rw [← he ℓ, matStable_iff_glSub, ← glSub_mul,
    ← h.intertwine hp.etale_bot ℓ ht, glSub_mul, (hU.stable_et ℓ τ).glSub_eq]

lemma ComparisonAll.exists_conjugate [NumberField K] [NumberField L]
    (hp : ComparisonAll geo) (hc : GeoClosed geo)
    (hs : ConjugateField σ K L) (hx : geo K X) :
    ∃ Y : Sys L n, ∃ c, SysConjugate geo σ X Y c := by
  obtain ⟨_, _, hz, hsq⟩ := hc.descend hx
  exact (SysConjugate.of_base K L σ hz).exists_of_subquotient hs
    (fun h => SysConjugate.subTransport h hp hc hs) hsq

lemma SysConjugate.matchedHom [NumberField L] {X' : Sys K m} {Y' : Sys L m} {c'}
    (h : SysConjugate geo σ X Y c)
    (h' : SysConjugate geo σ X' Y' c')
    (hp : ComparisonAll geo) (hc : GeoClosed geo)
    (hs : ConjugateField σ K L)
    {f} (hf : X.IsHom X' f) :
    RSys.MatchedHom σ X Y c X' Y' c' f
      ((X'.bridge Y' σ).val * f * (X.bridge Y σ)⁻¹.val) :=
  RSys.matchedHom_of_sum
    (SysConjugate.subTransport ((SysConjugate.tensorClosed (hc.tens ⊥) σ).sum h h')
      hp hc hs) hf

end MumfordTate
end OAI.NumberTheory.Transcendence
