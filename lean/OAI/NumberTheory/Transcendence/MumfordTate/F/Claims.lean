module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Final
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysFacts
public import OAI.NumberTheory.Transcendence.MumfordTate.G.FinalDefs
import OAI.NumberTheory.Transcendence.MumfordTate.F.Trace
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.PeriodPull
import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate

/-!
# The trace statement for geometric systems
-/

public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups Matrix Arith.Local Deep Filter

variable {pp : PP}
variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

lemma crystalData (hx : X.IsDeRham) {p : Nat.Primes} {ι}
    (hu : localField K ι ≤ unram p) (h : X.Crystalline p ι) :
    CrystalData X p ι :=
  ⟨hu, h, h.pci_unit, h.inverse.pci_val hx,
    h.inverse.dcris hx hu, h.inverse.dcris_frob hx hu⟩

omit [DecidableEq n] in
private lemma trace_map {R : Type} [Field R] (f : R →+* ℂ) (M : Matrix n n R) :
    f M.trace = (M.map f).trace := by
  simp [Matrix.trace]

lemma hasTrace (g : G.Final (Geometric pp) tateSys)
    (hx : Geometric pp K X) :
    HasTrace X := by
  classical
  have d := g.deRham _ hx
  obtain ⟨S,hS⟩ := traceConclusion (g.classes _ hx)
  let Nice (p) := X.GoodEtaleAt p ∧ ∀ ι, CrystalData X p ι
  have h : ∀ᶠ p in cofinite, Nice p ∧ p ∉ S := by
    have hS' : ∀ᶠ p in cofinite, p ∉ S := by simp [Filter.eventually_cofinite]
    filter_upwards [g.goodEtale _ hx, g.crystalline _ hx, eventually_localField_le_unram K, hS']
      with p e c u s using ⟨⟨e, fun ι => crystalData d (u ι) (c ι)⟩, s⟩
  have t := Filter.mem_cofinite.mp h
  have ht (p) (hp : p ∉ t.toFinset) : Nice p ∧ p ∉ S := by simpa using hp
  refine ⟨d, t.toFinset, (fun p hp => (ht p hp).1), fun C hC => ?_⟩
  obtain ⟨e,r⟩ := hS _ (isRationalPoint_matrix_iff_range.mpr ⟨C,rfl⟩) hC
  obtain ⟨D,hD⟩ := isRationalPoint_matrix_iff_range.mp e
  refine ⟨D,hD, fun p hp ι => ?_⟩
  obtain ⟨q,hq⟩ := r p (ht p hp).2 ι
  refine ⟨q, fun κ hκ => ⟨?_,fun ℓ hℓ σ hσ => ?_⟩⟩
  · apply (localEmb K κ).injective
    rw [map_ratCast, trace_map, Matrix.map_mul, Matrix.map_map,
      show localEmb K κ ∘ toLocal K κ = algebraMap K ℂ from funext (localEmb_alg κ K),
      hD, ((ht p hp).1.2 κ).crystalline.inverse.crLocal_emb d]
    exact (hq κ hκ).1
  · apply (stdEmb ℓ).injective
    have e : (X.rhoAdic ℓ σ).val.map (stdEmb ℓ) = (X.rho ℓ σ).val :=
      congrArg Units.val (d.etale.map_rhoAdic ℓ σ)
    rw [map_ratCast, trace_map, Matrix.map_mul, Matrix.map_map,
      show stdEmb ℓ ∘ algebraMap ℚ ℚ_[ℓ] = algebraMap ℚ ℂ from funext (map_ratCast (stdEmb ℓ)), e]
    exact (hq κ hκ).2 ℓ hℓ σ hσ

variable {m : Type} [DecidableEq m] [Fintype m] {Y : Sys K m}

lemma hasKernel (hx : Geometric pp K X) (hy : Geometric pp K Y)
    {B D} (hb : X.IsHom Y B) (hd : X.dR Y B = D) :
    HasKernel pp X Y B D := by
  obtain ⟨_,W,i,hi,mi,r⟩ := hb.ker.exists_mono
  refine ⟨hx,hy,hb,hd,_,W,.subquotient hx (.of_mono hi mi), i,hi,mi,r,?_⟩
  rw [← RSys.dRSub_range, r, ← hd, ← RSys.dRSub_ker]

theorem claims [RealizationKit] [SysFacts pp] (g : G.Final (Geometric pp) tateSys) :
    Claims pp where
  trace hx := hasTrace g hx
  kernel {K} _ {_} _ {_} hs _ _ _ f _ _ a b :=
    hasKernel (a.sys_geometric pp (nf_le_qbar K) hs) (b.sys_geometric pp (nf_le_qbar K) hs)
      ((sysRule_natural pp (nf_le_qbar K)).pull hs f a b)
      ((sysRule pp K).dR_pull f a b)
  sum hx hy := .sum hx hy
  twist d hx := (g.tens _).tateTwist hx (g.base g.tate _) d
  base h hx := g.base hx h

end OAI.NumberTheory.Transcendence.MumfordTate.F
