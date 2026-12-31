module

public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.FRep.Exceptional
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.FinPlace.GlobalCyclo
import OAI.NumberTheory.Langlands.DegreeMap
import OAI.NumberTheory.Langlands.RatComp

/-!
# Discharging WeightCyclo from p-adic cyclotomic inertia
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

open ArithmeticGeometry.Langlands

open FRep

theorem weightCyclo
    (loc : ∀ (p : ℕ) [Fact p.Prime], ∃ σ ∈ AbsGal.inertia ℚ_[p],
      cycloQ ℚ_[p] p σ = (p : ℚ_[p]) + 1) : WeightCyclo where
  frob w _ h := FinPlace.cycloPowOver_aFrob _ h _ w
  inertia {p} _ {X} g := by
    obtain ⟨σ,hs,hc⟩ := loc p
    have hp : p.Prime := Fact.out
    let v := FinPlace.ratEquiv.symm ⟨p,hp⟩
    have hv : v.p.val = p :=
      congrArg Subtype.val (FinPlace.ratEquiv.apply_symm_apply ⟨p,hp⟩)
    let : Fact (v.p.val = p) := ⟨hv⟩
    let f := ClosureHom.of (v.ratCompEquiv p).toAlgEquiv.toRingEquiv.toRingHom
    have hf : Continuous f.base := (v.ratCompEquiv p).continuous
    refine ⟨v.loc.galMap (f.galMap σ), ?_, p+1, by have := hp.pos; omega, ?_⟩
    · exact (g v hv).2 _ ((f.galMap_mem_inertia hf _).mpr hs)
    · intro w
      rw [cycloPowOver_apply', cycloQ_galMap, cycloQ_galMap, hc]
      simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
