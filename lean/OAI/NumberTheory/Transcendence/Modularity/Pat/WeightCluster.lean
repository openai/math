module

public import OAI.NumberTheory.Transcendence.Modularity.Residual.Basic
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Frob
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Basic
import OAI.NumberTheory.Transcendence.Modularity.Volume.Coeff

/-!
# Candidate global trace, via Frobenius limits at good primes

For a residual entry, the relation `Candidate e g t` is closed,
nonempty over every Galois element; inherits all closed conditions
satisfied on good Frobenius traces. Single-valued implies continuity.

Uses the Weight.Newform Galois action (weight-two Theory in P2
generalized to all weights): Frobenius values all live in one finite
extension; thus compactness.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Arith Arith.Local Filter Topology
open Nat (Primes)

namespace Pat.Weight

variable {p : Primes}

def samples (p : Primes) (e : Entry) : Filter (GQ × OBar p) where
  sets := {S | ∀ᶠ q in cofinite, ∀ h x, oToC p x = e.T q → (h * FrobQ q * h⁻¹, x) ∈ S}
  univ_sets := by simp
  sets_of_superset hs hst := by
    simp only [Set.mem_ofPred_eq] at *
    exact hs.mono fun _ hq h x hx => hst (hq h x hx)
  inter_sets hs ht := by
    simp only [Set.mem_ofPred_eq] at *
    exact (hs.and ht).mono fun _ ⟨a, b⟩ h x hx => ⟨a h x hx, b h x hx⟩

theorem mem_samples {e : Entry} {S : Set (GQ × OBar p)} :
    S ∈ samples p e ↔
      ∀ᶠ q in cofinite, ∀ h x, oToC p x = e.T q → (h * FrobQ q * h⁻¹, x) ∈ S :=
  Iff.rfl

def Candidate (e : Entry) (g : GQ) (t : OBar p) : Prop :=
  ClusterPt (g, t) (samples p e)

theorem Candidate.mem {e : Entry} {g : GQ} {t : OBar p}
    (ht : Candidate e g t) {S : Set (GQ × OBar p)} (hc : IsClosed S)
    (h : ∀ᶠ q in cofinite, ∀ h x, oToC p x = e.T q → (h * FrobQ q * h⁻¹, x) ∈ S) :
    (g, t) ∈ S :=
  hc.closure_subset <| ClusterPt.mem_closure_of_mem ht _ (mem_samples.mpr h)

theorem Candidate.residue {ρ : Res p} (hc : Continuous ρ) {e : Entry}
    (he : e.Residual ρ) {g : GQ} {t : OBar p}
    (ht : Candidate e g t) :
    IsLocalRing.residue _ t = ρ.toBar.tr g :=
  ht.mem (isClosed_eq ((continuous_residue _).comp continuous_snd)
    ((GR.continuous_tr (Res.continuous_toBar hc)).comp continuous_fst)) <| by
      filter_upwards [he] with q hq h x hx
      change IsLocalRing.residue _ x = ρ.toBar.tr _
      rw [GR.tr_conj, Res.toBar, GR.tr_map, ← Red.oToC_iff, hx]
      exact hq.1

variable [MixedTate.Modular.Weight.Theory]

open IntermediateField in
/-- All prime traces live in a finite extension. -/
theorem finite_T (p : Primes) (e : Entry) :
    ∃ K : IntermediateField ℚ_[p] (Qpbar p), FiniteDimensional ℚ_[p] K ∧
      ∀ q, (ιp p).symm (e.T q) ∈ K := by
  classical
  let O := Set.range (fun σ => (e.gal σ).T) \ {e.T}
  have : O.Finite := ((e.f.finite_gal.image (fun f => (Entry.mk _ e.i f).T)).subset
    (by rintro _ ⟨σ, rfl⟩; exact ⟨_, Set.mem_range_self σ, rfl⟩)).sdiff
  let := this.fintype
  choose q hq using fun t : O => Function.ne_iff.mp (show t.val ≠ e.T from t.prop.2)
  let s := Set.range (fun t => (ιp p).symm (e.T (q t)))
  let K := adjoin ℚ_[p] s

  refine ⟨K, finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x), fun v => ?_⟩
  rw [← InfiniteGalois.fixedField_fixingSubgroup K, mem_fixedField_iff]
  intro σ hσ
  let f := ((ιp p).symm.trans σ.toRingEquiv).trans (ιp p)
  let τ : Gal(ℂ/ℚ) := { f with commutes' := fun x => by simp }

  suffices he : (e.gal τ).T = e.T by
    apply (ιp p).injective
    change τ (e.T v) = _
    rw [← Entry.gal_T, he, RingEquiv.apply_symm_apply]
  by_contra hn
  let t : O := ⟨_, Set.mem_range_self τ, hn⟩
  apply hq t
  change (e.gal τ).T (q t) = _
  rw [Entry.gal_T]
  change ιp p (σ ((ιp p).symm _)) = _
  rw [(K.mem_fixingSubgroup_iff σ).mp hσ _ (subset_adjoin _ _ (Set.mem_range_self t)),
    RingEquiv.apply_symm_apply]

theorem compact_samples (p : Primes) (e : Entry) :
    ∃ S ∈ samples p e, IsCompact S := by
  obtain ⟨K, fd, hK⟩ := finite_T p e
  let i : integers K → OBar p := fun x => ⟨x.val.val, x.prop⟩
  have := FiniteDimensional.proper ℚ_[p] K
  refine ⟨Set.univ ×ˢ Set.range i, mem_samples.mpr ?_,
    isCompact_univ.prod (isCompact_range (by fun_prop))⟩
  refine Eventually.of_forall fun q _ x hx => ⟨Set.mem_univ _, ?_⟩
  have hxK : x.val ∈ K := ((ιp p).symm_apply_apply x.val) ▸ (hx.symm ▸ hK q)
  exact ⟨⟨⟨_, hxK⟩, x.prop⟩, rfl⟩

theorem candidate_exists [FrobeniusDensity] {ρ : Res p} {e : Entry} (he : e.Residual ρ) (g : GQ) :
    ∃ t : OBar p, Candidate e g t := by
  obtain ⟨S, hS, hC⟩ := compact_samples p e
  let f := samples p e ⊓ comap Prod.fst (𝓝 g)
  have : f.NeBot := by
    apply inf_neBot_iff.mpr
    rintro A hA B ⟨V, hV, hVB⟩
    obtain ⟨q, ⟨h, hm⟩, hr, hg⟩ :=
      ((frequently_FrobQ hV).and_eventually (Eventually.and he (mem_samples.mp hA))).exists
    obtain ⟨x, hx, -⟩ := hr.1
    exact ⟨(_, x), hg h x hx, hVB hm⟩
  obtain ⟨⟨g', t⟩, -, h⟩ := hC.exists_clusterPt (f := f)
    (inf_le_left.trans (le_principal_iff.mpr hS))
  have := h.neBot
  have heq : g' = g := tendsto_nhds_unique
    ((continuous_fst.tendsto (g', t)).mono_left (inf_le_left (b := f)))
    (tendsto_iff_comap.mpr (inf_le_right.trans inf_le_right))
  exact heq ▸ ⟨t, h.of_inf_left⟩

theorem candidate_continuous {e : Entry} {t : GQ → OBar p}
    (ht : ∀ g x, Candidate e g x ↔ t g = x) : Continuous t := by
  let K := {a : GQ × OBar p | Candidate e a.1 a.2}
  have hc : IsCompact K := by
    obtain ⟨S, hS, hC⟩ := compact_samples p e
    exact hC.of_isClosed_subset isClosed_setOfPred_clusterPt fun ⟨_, _⟩ h =>
      Candidate.mem h hC.isClosed (mem_samples.mp hS)
  refine continuous_iff_isClosed.mpr fun U hU => ?_
  have he : t ⁻¹' U = Prod.fst '' (K ∩ Prod.snd ⁻¹' U) := by
    ext g
    constructor
    · exact fun h => ⟨(g, t g), ⟨(ht _ _).mpr rfl, h⟩, rfl⟩
    · rintro ⟨⟨g, x⟩, ⟨h, hx⟩, rfl⟩
      exact show t g ∈ U from ((ht _ _).mp h).symm ▸ (show x ∈ U from hx)
  rw [he]
  exact ((hc.inter_right (hU.preimage continuous_snd)).image continuous_fst).isClosed


end Pat.Weight
end OAI.NumberTheory.Transcendence.Modularity
