module

public import OAI.RepresentationTheory.Langlands.SCusp.Frequency
public import OAI.NumberTheory.Langlands.FiniteRS.API
public import OAI.NumberTheory.Langlands.BZ.GenericTheory
import OAI.NumberTheory.Langlands.BZ.WhScale
import OAI.RepresentationTheory.Langlands.SCusp.Hess.Test

/-!
# Matrix frequency lemma (determinant probe), proof
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.SCusp.Hess

open NumberTheory.Langlands

open BZ MGL FiniteRS

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {n : ℕ}

local notation "τ" => UPCusp.triv K

omit [LocalFld K] [IsUltrametricDist K] in
private lemma one_wh (ψ : AddCharacter K) :
    1 ∈ Whittaker ψ (τ).toIrr.rep := by
  change 1 ∈ Whittaker ψ (Irr.triv K 1).rep
  rw [(Irr.rep_triv 1).whittaker_eq]
  let π : SmRep (MGL 1 K) := .trivial _ ℂ
  let L : π →ₗ[ℂ] ℂ := LinearMap.id
  have hl : L ∈ wh ψ π := by
    intro u hu x
    have he : u = 1 := by ext i j; exact mem_unip.mp hu (by simp)
    simp [he, simpleSum_one]
  exact whittaker_mem hl (1:ℂ)

public lemma no_roots [Theory] (π σ : UPCusp K) (h : π.rank ≠ σ.rank) :
    uscRoots π σ = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨s,-,hs⟩ := (Roots.mem π σ x).mp hx
  have := congrArg Irr.rank hs
  exact h this

public lemma pair_degree [Theory] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (σ : UPCusp K) (hr : 1 < σ.rank) :
    (pairGamma ψ σ.toIrr (τ).toIrr).HasDegree (resCard K) (conductor ψ σ) := by
  apply MerUnits.hasDegree_monDegree
  have h := @Factors.degree K _ inferInstance inferInstance _ _ hψ σ τ
  rw [no_roots σ τ hr.ne', no_roots σ.dual (τ).dual hr.ne'] at h
  simpa using h

private lemma degree [Theory] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (σ : UPCusp K) (hr : 1 < σ.rank) :
    (signedGamma ψ σ.toIrr (τ).toIrr).HasDegree (resCard K) (conductor ψ σ) := by
  unfold signedGamma
  rw [← zero_add (conductor ..)]
  apply (MerUnits.hasDegree_const _).mul
  exact pair_degree hψ σ hr

private lemma find [GenericTheory K] {ψ : AddCharacter K} (hψ : ψ ≠ 1)
    (σ : UPCusp K) (v : σ.toIrr.rep) (hv : v ≠ 0) :
    ∃ (l : wh ψ σ.toIrr.rep) (g : MGL σ.rank K), l.val (σ.toIrr.rep.ρ g v) ≠ 0 := by
  obtain ⟨l,hl,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Irr.generic_iff hψ).mp σ.generic)
  refine ⟨⟨l,hl⟩,?_⟩
  by_contra! h
  have le : Submodule.span ℂ (Set.range fun g => σ.toIrr.rep.ρ g v) ≤ LinearMap.ker l := by
    rw [Submodule.span_le]
    rintro _ ⟨g,rfl⟩
    exact h g
  rw [← SmRep.toSubmodule_span_singleton, σ.toIrr.irred.span hv] at le
  exact hne (LinearMap.ker_eq_top.mp (top_unique le))

-- Conjugate the chart to test on the translate where W doesn't vanish.
variable {L : Type} [AddCommGroup L] [TopologicalSpace L]
local notation "Mat" => Matrix (Fin n) (Fin n) K

private def conjChart (g : MGL n K) (t : L →ₜ+ Mat) : L →ₜ+ Mat where
  toFun x := g.val * t x * (g⁻¹).val
  map_add' _ _ := by simp [mul_add,add_mul]
  map_zero' := by simp
  continuous_toFun := by fun_prop

omit [LocalFld K] [IsUltrametricDist K] in
private lemma chartConj {H : Subgroup (MGL n K)} {t : L →ₜ+ Mat}
    (chart : Chart H t) (g : MGL n K) :
    ∃ H', Chart H' (conjChart g t) := by
  let e := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have h (u : MGL n K) (x) (hx : u.val = 1 + t x) :
      (MulAut.conj g u).val = 1 + conjChart g t x := by
    simp [MulAut.conj_apply,hx,mul_add,add_mul,conjChart]
    rfl
  refine ⟨H.map (MulAut.conj g).toMonoidHom, chart.compact.image e.continuous,
    e.isOpenMap _ chart.op, ?_, ?_⟩
  · intro x
    obtain ⟨u,hu,hx⟩ := chart.inwards x
    exact ⟨_, ⟨u,hu,rfl⟩, h u x hx⟩
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨x,hx⟩ := chart.outwards u hu
    exact ⟨x,h u x hx⟩

public theorem frequency [GenericTheory K] [Theory] [MeasurableSpace K] [BorelSpace K]
    (ft : ∀ ψ : AddCharacter K, ψ ≠ 1 → ∀ Φ : (Fin 1 → K) → ℂ,
      IsLocalSB Φ → IsLocalSB (ψ.fourierVec Φ)) :
    Frequency K := by
  constructor
  intro ψ hψ σ hr H hc ho L _ _ _ t hi he χ hlc v hv eig
  let ρ := σ.toIrr.rep.ρ
  obtain ⟨l,g,hne⟩ := find hψ σ v hv
  let W := whFn l (ρ g v)
  have hw : W 1 ≠ 0 := by simpa [W,whFn_apply] using hne
  obtain ⟨H',hc'⟩ := chartConj (show Chart H t from ⟨hc,ho,hi,he⟩) g
  have heig (a : MGL σ.rank K) (x) (h : MGL σ.rank K)
      (hh : h.val = 1 + conjChart g t x) : W (a*h) = χ x * W a := by
    obtain ⟨b,-,hb⟩ := hi x
    have hs : h*g = g*b := by
      apply Units.ext
      change h.val = 1 + g.val * t x * (g⁻¹).val at hh
      rw [Units.val_mul,Units.val_mul,hh,hb,mul_add,add_mul, mul_assoc (_ * t x),
        Units.inv_mul]
      simp
    change l.val (ρ (a*h) (ρ g v)) = χ x * l.val (ρ a (ρ g v))
    have m (a b) (v) : ρ a (ρ b v) = ρ (a*b) v := by rw [map_mul]; rfl
    rw [m,mul_assoc,hs,← m,← m]
    have : ρ b v = _ := eig _ b hb
    rw [this, map_smul, map_smul, map_smul, smul_eq_mul]
  obtain ⟨Z,hZ,htrace⟩ := chart_slice hψ (ft ψ hψ) σ.generic (τ).generic σ.cuspidal
    (degree hψ σ hr) hr rfl rfl (one_wh _) (whFn_mem l _) hw hc' χ hlc heig
  refine ⟨(g⁻¹).val * Z * g.val, ?_, fun x => ?_⟩
  · rw [Matrix.det_mul, mul_comm, ← Matrix.det_mul, ← mul_assoc, Units.mul_inv, one_mul]
    exact hZ
  rw [htrace]
  change (ψ ((g.val * t x * (g⁻¹).val * Z).trace) : ℂ) = _
  rw [← mul_assoc (t x), Matrix.trace_mul_comm _ g.val]
  simp only [mul_assoc]

end OAI.RepresentationTheory.Langlands.SCusp.Hess
