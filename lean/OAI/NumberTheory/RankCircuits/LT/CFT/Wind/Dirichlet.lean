module

public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Gale
public import OAI.NumberTheory.RankCircuits.LT.CFT.Wind.Soft
public import OAI.NumberTheory.RankCircuits.LT.CFT.Rim
public import OAI.NumberTheory.RankCircuits.XL.Seed.Density

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

private lemma finds (tc : AllComplex K) {S : Parcel} (c : ClearSky K S)
    {U : Set (Ide K)} (h : U ∈ head S)
    {J : D K} (j : Away (over K S) J) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), p ∉ S ∧ v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), Ade.diagU a * Ade.postU none z ∈ U ∧
        divisor (a:K) = bill v.P + J := by
  have := allComplex_iff_tc.mp tc
  obtain ⟨_,hd,t⟩ := trim h
  obtain ⟨n,f⟩ := soft_of_near K S hd
  let F := deep (over K S) n
  intro no
  obtain ⟨w, ⟨d,e⟩, nv, hp⟩ := ((F.ray_quot.find (-F.ray J)).and_eventually
    (V.p_cofinite.eventually (no.and (fresh S)))).exists
  generalize hw : w.p = p at nv hp
  obtain ⟨v, rfl⟩ := Spot.prime_onto hw
  apply nv
  refine ⟨v,hp, (glass_deg v (c p hp)).trans d, ?_⟩
  rw [bill_P v (c p hp)]
  have away : Away F.bad (v.prime.atom + J) := by
    rw [show F.bad = over K S from deep_bad ..]
    exact (Away.atom (by simpa)).add j
  obtain ⟨a,r,g⟩ := (D.ray_zero away).mp (by rw [map_add,e,neg_add_cancel])
  obtain ⟨z,l⟩ := t a (f _ r)
  exact ⟨a,z,l,g⟩

lemma dirichlet [Gust] (tc : AllComplex K) (x : Ide K)
    (U : Set (Ide K)) (hU : U ∈ 𝓝 1) :
    ∃ᶠ p in cofinite, ∃ v : Spot K (some p), v.deg = 1 ∧
      ∃ (a : Kˣ) (z : (B K none)ˣ), ∃ u ∈ U,
        Ade.diagU a = v.P * x * Ade.postU none z * u := by
  obtain ⟨S, c, h⟩ := ((late_clear K).and (gale (eventually_mem_set.mpr hU))).exists
  obtain ⟨V, hv, W, hw, g⟩ := mem_prod_iff.mp ((tip_div tendsto_fst tendsto_snd) h)
  obtain ⟨a,m,j⟩ := adjust ((tip_adj (eventually_mem_set.mpr hw)).and calm) x
  refine (finds tc c hv j).mono ?_
  rintro p ⟨v,hp,d,b,z,y,e⟩
  have q : x * Ade.diagU a / v.P⁻¹ ∈ W := m _ (by rw [map_inv,trunk_P hp,inv_one])
  rw [div_inv_eq_mul,mul_comm] at q
  refine ⟨v,d,b/a,z⁻¹,_,g (a:=(_,_)) ⟨y,q⟩ ?_,?_⟩
  · rw [bill_div,bill_mul,bill_arch,add_zero,bill_diag,e,bill_mul v.P,sub_self]
  · rw [map_div,map_inv]
    rw [← mul_div_assoc, ← mul_assoc v.P x (Ade.diagU a), mul_assoc (v.P*x),
      mul_comm (Ade.diagU b), inv_mul_cancel_left, mul_div_mul_left_eq_div]
