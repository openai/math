module

public import OAI.NumberTheory.Langlands.Jensen.WeakOn
public import OAI.NumberTheory.Langlands.Jensen.Tests

/-! Sample tests from weakly signed generators. -/

public section

namespace OAI.NumberTheory.Langlands.Jensen

open Rack BLine Filter Set Topology

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {S : LMS C}
  {K : Type v} [NontriviallyNormedField K] [IsUltrametricDist K]
  {g g' : Gens S K} {U : Set (BLine K)} {i : Side}

lemma Word.weak {A} {x : K → S A} (hx : Word S g' x)
    (h : ∀ {A u}, u ∈ g' A → WeakOn S U g i u) :
    WeakOn S U g i x := by
  induction hx with
  | var hx => exact h hx
  | mul _ _ hx hy => exact hx.mul hy

variable [IsAlgClosed K] [CompleteSpace K] [NatTransferWorks.{u,v}]

lemma On.sampleTestOn_of_weak (hg : On S U g) (hU : IsOpen U)
    (h : ∀ {A x}, x ∈ g' A → WeakOn S U g i x) :
    SampleTestOn S U g' i := by
  intro A x hx y _ p hp f hf
  obtain ⟨V,hV,hVo,hp⟩ := mem_nhds_iff.mp (inter_mem (hU.mem_nhds hp) hf.eventually)
  have hf : HarmOn V f := fun _ hz => (hV hz).2
  have hVU : V ⊆ U := fun _ hz => (hV hz).1
  have hw := ((hx.weak h).mono hVU).shift hf
  cases i with
  | pos => exact hw.gap (.const y) hVo (hg.mono hVU) p hp
  | neg => exact (WeakOn.const y).gap hw hVo (hg.mono hVU) p hp

lemma On.sampleTestOn_of_signed (hg : On S U g) (hU : IsOpen U)
    (h : ∀ {A x}, x ∈ g' A → SignedOn S U g i x) :
    SampleTestOn S U g' i :=
  hg.sampleTestOn_of_weak hU fun hx => (h hx).weak

end OAI.NumberTheory.Langlands.Jensen
