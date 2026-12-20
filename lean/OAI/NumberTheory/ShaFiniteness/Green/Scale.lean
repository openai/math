module

public import OAI.NumberTheory.ShaFiniteness.Green.Height
public import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Adelic.World
import OAI.NumberTheory.RankCircuits.EC.Parameter

/-!
# Scaling by a Green value
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open EC
namespace OAI.NumberTheory.ShaFiniteness

variable {E : Geo} {p : Nat.Primes} {K : Amb} {P : Pt}

/-- At a good place the (patched) Green value belongs to the value group
of the field of definition. -/
lemma green_realize (hp : E.Good p) (e : ℂ ≃+* Cp p) (hP : P ∈ Defined E K) :
    ∃ z ∈ K, (World.fin e).v z = green E (.fin e) P := by
  rcases eq_or_ne P 0 with rfl|hne
  · exact ⟨1,K.one_mem,by simp⟩
  rw [green_of_ne _ _ hne, E.delta_good _ hp]
  rcases (E.rho_le_one (.fin e) P).lt_or_eq with h|h
  · obtain ⟨hx,hy⟩ := mem_defined.mp hP
    exact ⟨E.param P,K.div_mem hx hy,E.v_param _ h⟩
  · exact ⟨1,K.one_mem,(map_one _).trans h.symm⟩

/-- Scale by a single element to absorb a power of Green. -/
lemma green_scale [NumberField K] (S : Finset Nat.Primes)
    (hgood : ∀ p ∉ S, E.Good p)
    (hP : P ∈ Defined E K) (n : ℕ) :
    ∃ z ∈ K, z ≠ 0 ∧ ∀ w : World,
      w.v z ≤ exp (winf (adelicCost K + n * height E P + ∑ p ∈ S, log p.val) w) *
        green E w P ^ n := by
  let f (w : World) := -(n * log (green E w P))
  have hf : WFinite f := ((WFinite.log_green (Defined.algebraic K hP)).const_mul _).neg
  have hsum : asum f = n * height E P := by rw [asum_neg,asum_const_mul,height,mul_neg]
  have hc : ∀ w w', (place K w).abs = (place K w').abs → f w = f w' := by
    intro w w' h
    have hab (x) (hx : x ∈ K) : w.v x = w'.v x := by
      simpa only [place_abs] using DFunLike.congr_fun h (⟨x,hx⟩ : K)
    dsimp only [f]
    rw [green_congr hab hP]
  have hr : ∀ p ∉ S, ∀ e : ℂ ≃+* Cp p, ∃ x : K, ‖e x‖ = exp (f (.fin e)) := by
    intro p hp e
    obtain ⟨z,hz,hv⟩ := green_realize (hgood p hp) e hP
    refine ⟨⟨(z^n)⁻¹,K.inv_mem (K.pow_mem hz n)⟩, ?_⟩
    change (World.fin e).v ((z^n)⁻¹) = _
    rw [map_inv₀,map_pow,hv]
    dsimp only [f]
    rw [exp_neg,exp_nat_mul,exp_log (green_pos ..)]
  obtain ⟨x,hx,h⟩ := exists_scaling K f hf hc S hr
  refine ⟨x,x.property,by simpa,fun w => ?_⟩
  apply (h w).trans_eq
  rw [hsum]
  dsimp only [f]
  rw [sub_neg_eq_add,exp_add,exp_nat_mul,exp_log (green_pos ..)]

end OAI.NumberTheory.ShaFiniteness
