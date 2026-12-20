module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Swell
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lantern

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

lemma Swell.against {B C : Line p} (hB : Swell B) (hC : Still C) :
    cup B C ∉ basin p := by
  rintro ⟨u,cu,du⟩
  have law (g j) : u (g*j) = u g + ω p g * u j + B g * C j := by
    have e := congrFun (congrFun du g) j
    rw [delta,cup_val] at e
    rw [← e]
    ring
  obtain ⟨T,ne,tr⟩ := finds_glow (H := inertia p) (c := fun j => u j.val)
    (cu.comp continuous_subtype_val) (fun g j => by
      rw [Subgroup.coe_mul,law,hC.1 _ j.property,mul_zero,add_zero])
  obtain ⟨x,hx,xe⟩ := hB
  let f := frob p
  let y := x*T*μ (u f)
  have inv (g : G p) (hg : g ∈ inertia p) : g (y / f T) = y / f T := by
    let j := f⁻¹ * g * f
    have hj : j ∈ inertia p := by
      simpa only [inv_inv] using Subgroup.Normal.conj_mem inferInstance _ hg f⁻¹
    have e : g * f = f * j := by unfold j; rw [mul_assoc f⁻¹,mul_inv_cancel_left]
    have h : B g + u g + ω p g * u f = ω p f * u j + u f := by
      have hh := congrArg u e
      rw [law,hC.2,mul_one,law,hC.1 _ hj,mul_zero,add_zero] at hh
      rw [add_assoc,add_comm (B g),hh,add_comm]
    have gt : g y = μ (ω p f * u j) * y := by
      unfold y
      rw [map_mul,map_mul,xe,(show g T = μ (u g) * T from tr ⟨_,hg⟩),μ_act,
        mul_mul_mul_comm _ x _ T,mul_right_comm _ (x*T), ← μ_add, ← μ_add,h,μ_add]
      ring
    rw [map_div₀,gt, ← AlgEquiv.mul_apply,e,AlgEquiv.mul_apply,
      (show j T = μ (u j) * T from tr ⟨_,hj⟩),map_mul,μ_act,
      mul_div_mul_left _ _ (μ_ne _)]
  obtain ⟨z,hz⟩ := unram_norm inv
  apply hx z
  unfold y at hz
  rwa [norm_div,norm_gloc,norm_mul,norm_mul,μ_norm,mul_one,
    mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr ne)] at hz

end OAI.NumberTheory.RankCircuits.XL.Pit
