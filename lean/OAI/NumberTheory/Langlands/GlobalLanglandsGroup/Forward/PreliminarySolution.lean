module

public import OAI.NumberTheory.Langlands.SatakeEq.Motion
public import OAI.NumberTheory.Langlands.ParamBasic

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.TraceFrob
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketEq
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketOrbit
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketRecover
import OAI.NumberTheory.Langlands.PiBoxInsert
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! From a Satake solution to a preliminary parameter. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  [Stabilizers K] [PrimeDistribution K] {n : ℕ} [NeZero n]

open _root_.Filter SatakeEq Module

/-- Parameter construction, eigenvalue formulation of P6 ex:semisimple.
Satake root multisets match at all actual placement elements at almost every place. -/
theorem preliminary_solution {S : FinPlace F → Multiset ℂ}
    (hS : ∀ᶠ v in cofinite, (S v).card = n ∧ 0 ∉ S v)
    {m : (Fin n → ZF K ι) → ℂ} (hne : m ≠ 0)
    (hm : IsSolution (motionPlacements K ι) (firstPowers n) S m) :
    ∃ P : Param (ZF K ι), P.dim = n ∧
      ∀ᶠ v in cofinite, ∀ f ∈ frobs K ι v, P.roots f = S v := by
  obtain ⟨X,hs,hc,u,hu⟩ := exists_packet hm.1 hne
  have hr := FRep.isContinuous_piBox hc
  have he := packetEq (l := cofinite) hm hr u
  have reg := regular_packet hm.1 hr u
  obtain ⟨w, hw, χ, ew⟩ := reg.eigen hr (he.finiteOrbit hS reg hr) hu
  let k : ZF K ι →* KF K ι := MonoidHom.snd _ _
  let c i : ZF K ι →* ℂ := χ.toMonoidHom.comp
    ((MonoidHom.mulSingle _ i).comp (MonoidHom.fst _ _))
  let Y i := ((X i).comp k).twist (c i)
  have ys i : (Y i).Simple :=
    ((hs i).comp_of_surjective (f := k) (fun x ↦ ⟨(1,x),rfl⟩)).twist _
  have yc i : (Y i).IsContinuous :=
    ((hc i).comp k continuous_snd).twist _ (χ.continuous.comp
      ((continuous_mulSingle i).comp continuous_fst))
  refine param_frob S (hS.mono fun _ ↦ And.left) ys yc
    (slotEnd (fun i ↦ X i)) (fun _ _ ne ↦ slotEnd_commute (k := ℂ) (fun i ↦ X i) ne) w hw ?_
  filter_upwards [he] with v hv f hf a ha
  refine Eq.trans ?_ (ew (fun i ↦ Pi.mulSingle i (f ^ a)) _ (hv f hf a ha))
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [tPart_mulSingle, kPart_mulSingle, FRep.ρ_piBox_mulSingle]
  change slotEnd (fun i ↦ (X i : Type)) i
    (c i (f^a) • (X i).ρ ((f^a).2)) w = _
  rw [map_smul, LinearMap.smul_apply]
  rfl

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
