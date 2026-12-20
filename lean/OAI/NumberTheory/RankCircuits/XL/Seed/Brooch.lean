module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Silk
public import OAI.NumberTheory.RankCircuits.XL.Seed.Block

import OAI.NumberTheory.RankCircuits.XL.Seed.Torsion

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

namespace Facet
open scoped ComplexConjugate

section
variable {G : Type} [Group G] [Fintype G] (a : G)

abbrev song := Cant (Subgroup.zpowers a)

def Chant (ν : song a) (g : G) : ℂ :=
  (∑ y, ν.pulse glow (y⁻¹*g*y)) / (orderOf a : ℂ)

private def fog (g x : G) : ℂ := ∑ y : G, if y⁻¹*g*y = x then 1 else 0

private lemma turn (g : G) ( h x) : fog g (h*x*h⁻¹) = fog g x := by
  refine Fintype.sum_equiv (Equiv.mulRight h) _ _ (fun y ↦ ?_)
  rw [Equiv.coe_mulRight]
  congr 1
  have : y⁻¹*g*y = h*x*h⁻¹ ↔ (y*h)⁻¹*g*(y*h) = x := by
    rw [eq_mul_inv_iff_mul_eq,← inv_mul_eq_iff_eq_mul]
    group
  exact propext this

private lemma read (g) (f : G → ℂ) :
    ∑ y, f (y⁻¹*g*y) = ∑ x, f x * fog g x := by
  simp_rw [fog,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp

lemma shortPow {x} (hx : x ∈ Subgroup.zpowers a) :
    ∃ i < orderOf a, a^i = x := by
  obtain ⟨n,rfl⟩ := hx
  have p : 0 < (orderOf a : ℤ) := by exact_mod_cast orderOf_pos a
  have lt := Int.emod_lt_of_pos n p
  exact ⟨(n % (orderOf a : ℤ)).toNat,by omega,by
    rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ p.ne'), zpow_mod_orderOf]⟩

private lemma tally_chant (ν : song a) (g) :
    Chant a ν g =
      (∑ i ∈ Finset.range (orderOf a), glow (ν.val (a^i)) * fog g (a^i)) / orderOf a := by
  rw [Chant,read]
  refine congrArg (· / (orderOf a : ℂ)) ?_
  simp_rw [Cant.pulse,ite_mul,zero_mul,← Finset.sum_filter]
  symm
  apply Finset.sum_bij (fun i _ ↦ a^i)
  · exact fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,Subgroup.npow_mem_zpowers ..⟩
  · exact fun _ hi _ hj ↦ pow_injOn_Iio_orderOf (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro x hx; obtain ⟨i,hi,e⟩ := shortPow a (Finset.mem_filter.mp hx).2
    exact ⟨i,Finset.mem_range.mpr hi,e⟩
  · exact fun _ _ ↦ rfl

private lemma bar_fog (g x : G) : conj (fog g x) = fog g x := by simp [fog]

end

private lemma theta (g) :
    θ g = (2*(fog g 1-fog g z) - 8*(fog g u-fog g v) -
      6*gem*(fog g t-fog g (z*t))) / 48 := by
  have lhs : ∑ y, θ (y⁻¹*g*y) = 48 * θ g := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ θ g) (fun y _ ↦ by simpa using θ_class y⁻¹ g),
      Finset.sum_const,Finset.card_univ,card,nsmul_eq_mul]
    norm_num
  rw [read,tally _ (fun h x ↦ by rw [θ_class,turn]),
    show θ z = -θ 1 by simpa using θ_z 1,θ_one,θ_z,θ_z,θ_u,θ_t,θ_t2,θ_j] at lhs
  rw [v]
  linear_combination -lhs / 48

private lemma duo (g) :
    θ g + conj (θ g) =
      (4*(fog g 1-fog g z) - 16*(fog g u-fog g v))/48 := by
  rw [theta]
  simp only [map_div₀,map_sub,map_mul,bar_fog,map_ofNat,gem_bar]
  ring

theorem chant_pair (g : G) :
    Chant 1 0 g - Chant z 0 g - 2*(Chant u 0 g - Chant v 0 g) =
      2*(θ g + conj (θ g)) := by
  rw [duo,tally_chant,tally_chant,tally_chant,tally_chant,
    orderOf_one,order_z,order_u,order_v]
  simp only [Cant.zero_val,glow_zero,one_mul,Finset.sum_range_succ,Finset.sum_range_zero,
    zero_add]
  norm_num only [pow_zero,pow_one]
  rw [v_sq,v_cube,v_four,← bv,← bu,turn,turn]
  ring

private lemma spin_chant {a : G} (p : Phase) (h : addOrderOf p = orderOf a) :
    ∃ ν : song a, ∀ g, Chant a ν g =
      (∑ i ∈ Finset.range (orderOf a), glow p ^ i * fog g (a^i)) / orderOf a := by
  obtain ⟨ν,_,e⟩ := Cant.spin a p h
  have w (i : ℕ) : glow (ν.val (a^i)) = glow p ^ i := by
    rw [← zpow_natCast,e,natCast_zsmul,glow_nsmul]
  exact ⟨ν,fun g ↦ by simp_rw [tally_chant,w]⟩

private lemma hex_chant :
    ∃ ν : song v, ∀ g, Chant v ν g =
      (fog g 1-fog g z-fog g u+fog g v)/6 := by
  obtain ⟨ν,e⟩ := spin_chant (a := v) (twine 6) (by rw [order_v,twine_order (by decide)])
  refine ⟨ν,fun g ↦ ?_⟩
  let x := glow (twine 6)
  have r : IsPrimitiveRoot x 6 := twine_root (by decide)
  have a : x^3 = -1 := (r.pow (by decide) (show 6 = 3*2 from rfl)).eq_neg_one_of_two_right
  have b : x^2-x = -1 := by
    have n : x+1 ≠ 0 := by
      intro o
      exact (by decide : ¬ (6:ℕ) ∣ 2) (r.dvd_of_pow_eq_one 2 (by
        rw [eq_neg_of_add_eq_zero_left o]; norm_num))
    apply mul_left_cancel₀ n
    linear_combination a
  rw [e, order_v]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num only [pow_zero,pow_one]
  rw [v_sq,v_cube,v_four,← bv,← bu,turn,turn,
    show x^5 = -x^2 by linear_combination x^2*a,
    show x^4 = -x by linear_combination x*a,a]
  linear_combination (fog g u-fog g v)*b/6

private lemma oct_root :
    ∃ p, addOrderOf p = 8 ∧ glow p ^ 4 = -1 ∧ glow p + glow p ^ 3 = gem := by
  let x := glow (twine 8)
  have a : x^4 = -1 := by
    have r : IsPrimitiveRoot x 8 := twine_root (by decide)
    exact (r.pow (by decide) (show 8 = 4*2 from rfl)).eq_neg_one_of_two_right
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (show (x+x^3)^2 = gem^2 by
    rw [gem_sq]; linear_combination (x^2+2)*a) with e|e
  · exact ⟨twine 8,twine_order (by decide),a,e⟩
  exact ⟨-twine 8,by rw [addOrderOf_neg,twine_order (by decide)], by
    rw [glow_neg,← map_pow,a,map_neg,map_one], by
    rw [glow_neg,← map_pow,← map_add,e,map_neg,gem_bar,neg_neg]⟩

private lemma oct_chant :
    ∃ ν : song t, ∀ g, Chant t ν g =
      (fog g 1-fog g z + gem*(fog g t-fog g (z*t)))/8 := by
  obtain ⟨p,h,a,r⟩ := oct_root
  obtain ⟨ν,e⟩ := spin_chant (a := t) p (by rw [order_t,h])
  refine ⟨ν,fun g ↦ ?_⟩
  rw [e, order_t]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  norm_num only [pow_zero,pow_one]
  let x := glow p
  rw [t_four,← bt,← bt_two,← bt_five,turn,turn,turn,t_five,
    show x^5 = -x by linear_combination x*a,
    show x^6 = -x^2 by linear_combination x^2*a,
    show x^7 = -x^3 by linear_combination x^3*a,a,← r]
  ring

theorem chant_main :
    ∃ (ν : song v) (μ : song t), ∀ g, Chant v ν g - Chant t μ g = θ g := by
  obtain ⟨ν,h⟩ := hex_chant
  obtain ⟨μ,e⟩ := oct_chant
  exact ⟨ν,μ,fun g ↦ by rw [h,e,theta]; ring⟩
