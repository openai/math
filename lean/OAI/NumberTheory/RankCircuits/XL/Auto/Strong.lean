module

public import OAI.NumberTheory.RankCircuits.XL.Auto.PrimeHat
public import OAI.NumberTheory.RankCircuits.XL.Auto.StrongRes
public import OAI.NumberTheory.RankCircuits.XL.Auto.Contract
public import OAI.NumberTheory.RankCircuits.XL.Auto.Truncate

/-!
# Strong approximation

The closure of positive rational GL₂ is the kernel of positive-normalized
determinant. Use contraction by rational diagonal matrices to generate all
local determinant-one matrices. Also `factor` lemmas with open levels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma mem_of_dpos_one (H : Subgroup GA) (c : IsClosed (H : Set GA))
    (rat : ∀ x, irat x ∈ H) (g : GA) (h : dpos g = 1) : g ∈ H := by
  have k (q : Primes) (x : Kq q) (hx : x.det = 1) : hereK q x ∈ H := by
    rw [← ig_single]
    refine KA.SL_mem_of_sg (H.comap ig) (c.preimage continuous_ig) ?_ _ (by simp [hx])
    intro γ
    change ig (sgK γ) ∈ H
    rw [← irat_sgQ]
    exact rat _
  let d := QG.diagA _ (drat_pos g)
  have det : d.m.det = drat g := by simp [d]
  rw [← H.mul_mem_cancel_left (H.inv_mem (rat d))]
  apply GA.mem_of_components c
  intro q
  apply hereG_SL_of_contract H q (k q) _ (rat (QG.primeA q)) _ Padic.norm_p_lt_one
  · intro x
    rw [evG_irat, qrat_primeA, fieldUnit_primeRat]
    exact GL2.diagA_mul_upper _ _
  rw [map_mul, map_inv, evG_irat, map_mul, map_inv, det_qrat,
    ← drat_mul_dpos, h, Pi.one_apply, map_one, mul_one, det, fieldUnit, inv_mul_cancel]

lemma isClosed_ker_dpos : IsClosed (dpos.ker : Set GA) :=
  isClosed_eq continuous_dpos continuous_const

lemma closure_irat :
    irat.range.topologicalClosure = dpos.ker := by
  apply le_antisymm
  · refine irat.range.topologicalClosure_minimal ?_ isClosed_ker_dpos
    rintro _ ⟨x,rfl⟩
    exact dpos_irat x
  exact fun g h => mem_of_dpos_one _ irat.range.isClosed_topologicalClosure
    (fun x => irat.range.le_topologicalClosure ⟨x,rfl⟩) g h

lemma mem_closure_irat (g : GA) :
    g ∈ closure (Set.range irat) ↔ dpos g = 1 := by
  change g ∈ irat.range.topologicalClosure ↔ _
  rw [closure_irat]
  rfl

lemma exists_irat_mem {g : GA} (h : dpos g = 1)
    {U : Set GA} (m : U ∈ 𝓝 g) : ∃ x, irat x ∈ U := by
  obtain ⟨_,e,x,rfl⟩ := mem_closure_iff_nhds.mp ((mem_closure_irat g).mpr h) U m
  exact ⟨x,e⟩

lemma factor_irat (g : GA) {k : GA} (h : dpos k = dpos g)
    {U : Set GA} (m : U ∈ 𝓝 k) :
    ∃ x, ∃ u ∈ U, irat x * u = g := by
  have t : Tendsto (fun y => y⁻¹ * g) (𝓝 (g * k⁻¹)) (𝓝 k) := by
    simpa using ((continuous_inv.mul continuous_const).tendsto (g * k⁻¹)
      (f := fun y => y⁻¹ * g))
  obtain ⟨x,hx⟩ := exists_irat_mem (by simp [h]) (t m)
  exact ⟨x,_,hx,mul_inv_cancel_left ..⟩

lemma factor_irat_ig_of_mem (g : GA) {k : KA} (h : KA.det k = dpos g)
    {U : Set KA} (m : U ∈ 𝓝 k) :
    ∃ x, ∃ u ∈ U, irat x * ig u = g := by
  obtain ⟨x,_,⟨u,hu,rfl⟩,e⟩ := factor_irat g ((dpos_ig k).trans h)
    (isOpenEmbedding_ig.isOpenMap.image_mem_nhds m)
  exact ⟨x,u,hu,e⟩

lemma factor_irat_ig (g : GA) :
    ∃ x k, irat x * ig k = g := by
  obtain ⟨x,k,_,e⟩ := factor_irat_ig_of_mem g (KA.det_diagA _) univ_mem
  exact ⟨x,k,e⟩

lemma factor_ig_irat (g : GA) :
    ∃ k x, ig k * irat x = g := by
  obtain ⟨x,k,e⟩ := factor_irat_ig g⁻¹
  exact ⟨k⁻¹,x⁻¹,by rw [map_inv,map_inv,← mul_inv_rev,e,inv_inv]⟩

lemma factor_irat_res (g : GA) {N : ℕ} [NeZero N] (r : GL2 (ZMod N))
    (h : r.det = UnitHat.res N (dpos g)) :
    ∃ x k, KA.res N k = r ∧ irat x * ig k = g := by
  obtain ⟨k,rfl,hk⟩ := KA.exists_res_det N _ _ h
  exact factor_irat_ig_of_mem g hk ((KA.continuous_res N).continuousAt
    ((isOpen_discrete {_}).mem_nhds (Set.mem_singleton _)))

namespace Level

/-- Good level with full determinant. -/
structure FullDet (L : Level) : Prop extends Good L where
  det_surjective : ∀ u, ∃ k ∈ L.ka, KA.det k = u

lemma FullDet.factor_ka {L : Level} (h : L.FullDet) (g : GA) :
    ∃ x, ∃ k ∈ L.ka, irat x * ig k = g := by
  obtain ⟨k,m,hk⟩ := h.det_surjective (dpos g)
  exact factor_irat_ig_of_mem g hk (h.toGood.isOpen_ka.mem_nhds m)

lemma FullDet.factor {L : Level} (h : L.FullDet) (g : GA) :
    ∃ x, ∃ k ∈ L.ga, irat x * k = g := by
  obtain ⟨x,k,m,e⟩ := h.factor_ka g
  exact ⟨x,ig k,⟨k,m,rfl⟩,e⟩

lemma diagA_mem_gamma1 (N : ℕ) (u : UnitHat) :
    KA.diagA u ∈ (gamma1 N).ka :=
  (mem_ka ..).mpr fun q => diagA_mem_flagOne q _ _

lemma fullDet_gamma1 (N : ℕ) : (gamma1 N).FullDet :=
  ⟨good_gamma1 N, fun u => ⟨_,diagA_mem_gamma1 N u,KA.det_diagA u⟩⟩

lemma fullDet_gamma0 (N : ℕ) : (gamma0 N).FullDet :=
  ⟨good_gamma0 N, fun u =>
    ⟨_,ka_mono (gamma1_le_gamma0 N) (diagA_mem_gamma1 N u),KA.det_diagA u⟩⟩

end Level

end OAI.NumberTheory.RankCircuits.XL.Auto
