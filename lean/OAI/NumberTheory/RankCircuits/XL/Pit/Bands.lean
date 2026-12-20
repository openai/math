module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip
public import OAI.NumberTheory.RankCircuits.XL.Pit.Slim
import Mathlib.NumberTheory.Padics.ProperSpace

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

def Still (C : G p → F p) : Prop :=
  (∀ g ∈ inertia p, C g = 0) ∧ C (frob p) = 1

/-- Normalized onto on inertia. -/
def Wave (A : G p → F p) : Prop :=
  Tip 1 A ∧ ∃ g ∈ inertia p, A g = 1

lemma Wave.withStill {A C : G p → F p} (hA : Wave A) (hC : Tip 1 C) (h : Still C) :
    Wave (A+C) := by
  obtain ⟨g,hg,e⟩ := hA.2
  exact ⟨hA.1.add hC,g,hg,by rw [Pi.add_apply,e,h.1 _ hg,add_zero]⟩

open Polynomial

lemma finds_still (p : Nat.Primes) : ∃ C : G p → F p, Tip 1 C ∧ Still C := by
  let P : Polynomial (kL p) := X ^ (p : ℕ) - (X+C 1)
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (by
    unfold P
    rw [degree_sub_eq_left_of_degree_lt,degree_X_pow]
    · exact_mod_cast p.2.ne_zero
    · rw [degree_X_add_C,degree_X_pow]
      exact_mod_cast p.2.one_lt)
  have he : x ^ (p : ℕ) = x+1 := sub_eq_zero.mp (by simpa [IsRoot,P] using hx)
  let i := algebraMap (F p) (kL p)
  let c (y : kL p) := invFun i (y-x)
  let f (g : G p) := c (air p g x)
  have hf (g : G p) : i (f g) = air p g x - x := invFun_eq (fixed_residue (by
    rw [sub_pow_char, ← map_pow,he,map_add,map_one,add_sub_add_right_eq_sub]))
  refine ⟨f,Tip.horizontal (((locally_eval (F p) x).comp c).continuous.comp
      (continuous_air p)) (fun g h => ?_),fun g hg => ?_,?_⟩
  · have e : air p g (air p h x) - air p g x = i (f h) := by
      rw [← map_sub, ← hf]
      exact AlgEquiv.commutes _ _
    apply i.injective
    rw [hf,map_add,hf,← e,map_mul,AlgEquiv.mul_apply,add_comm,sub_add_sub_cancel]
  · apply i.injective
    rw [hf,map_zero,(air_eq_one p).mpr hg,AlgEquiv.one_apply,sub_self]
  · apply i.injective
    rw [hf,map_one,(air_eq_drift p).mpr (froben_frob p),drift_apply,he,add_sub_cancel_left]

def Rough (x : QL p) : Prop := ∀ y : ℚ_[p], ‖x‖ ≠ ‖y‖

lemma Rough.ne {x : QL p} (h : Rough x) : x ≠ 0 := fun e => h 0 (by rw [e,norm_zero,norm_zero])

namespace Wave
variable {A : G p → F p}

def Calm (A : G p → F p) (x : QL p) : Prop :=
  ∀ g h, A g = A h → g x = h x

lemma shift (h : Wave A) (t : F p) : ∃ g ∈ inertia p, A g = t := by
  obtain ⟨j,hj,ej⟩ := h.2
  exact ⟨_,(inertia p).pow_mem hj t.val,
    by rw [h.1.pow rfl,ej,mul_one,ZMod.natCast_zmod_val]⟩

local notation "inc" => algebraMap ℚ_[p] (QL p)

lemma residue (h : Wave A) {x : QL p} (hc : Calm A x) (hx : ‖x‖ ≤ 1) :
    ∃ y : ℚ_[p], ‖x-inc y‖ < 1 := by
  obtain ⟨j,hj,ej⟩ := h.shift (A (frob p))
  obtain ⟨a,ha⟩ := fixed_residue (x := small p x)
    (by rw [← small_frob, ← hc _ _ ej,small_inertia p hj])
  refine ⟨a.val,?_⟩
  rw [map_natCast]
  have bnd : ‖(a.val : QL p)‖ ≤ 1 := by simpa only [map_natCast] using bound_intQL p a.val
  rw [← small_eq_iff p hx bnd,small_natCast, ← ha, ← map_natCast
    (algebraMap (F p) (kL p)),ZMod.natCast_zmod_val]

lemma minimal_rough (h : Wave A) {x : QL p} (hc : Calm A x) (hx : x ≠ 0)
    (min : ∀ y, ‖x‖ ≤ ‖x-inc y‖) : Rough x := by
  intro y ey
  have n : ‖inc y‖ = ‖x‖ := by rw [norm_ratQL,ey]
  have pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  obtain ⟨z,hz⟩ := h.residue (x := x / inc y) (by
    intro g j e
    rw [map_div₀,map_div₀,AlgEquiv.commutes,AlgEquiv.commutes,hc _ _ e])
    (by rw [norm_div,n,div_self pos.ne'])
  have ne : inc y ≠ 0 := norm_pos_iff.mp (by rwa [n])
  rw [div_sub' ne,norm_div,n,div_lt_one pos,← map_mul] at hz
  exact hz.not_ge (min _)

lemma nearest (x : QL p) : ∃ y, ∀ z, ‖x - inc y‖ ≤ ‖x - inc z‖ := by
  let d (z : ℚ_[p]) := ‖x - inc z‖
  have cd : Continuous d := (continuous_const.sub (continuous_algebraMap _ _)).norm
  let S := Metric.closedBall (0 : ℚ_[p]) (‖x‖ + ‖x‖)
  have hz : 0 ∈ S := Metric.mem_closedBall_self (by positivity)
  obtain ⟨y,_,hy⟩ := (isCompact_closedBall _ _).exists_isMinOn ⟨_,hz⟩ cd.continuousOn
  refine ⟨y,fun z => ?_⟩
  rcases le_total (d 0) (d z) with le|le
  · exact (hy hz).trans le
  · apply hy
    rw [Metric.mem_closedBall,dist_zero_right,← norm_ratQL p z,
      ← sub_sub_cancel x (inc z)]
    exact (norm_sub_le ..).trans (add_le_add le_rfl (le.trans (by simp [d])))

lemma find_rough (h : Wave A) : ∃ x, Calm A x ∧ Rough x := by
  let f : G p →* Multiplicative (F p) :=
    { toFun := fun g => Multiplicative.ofAdd (A g)
      map_one' := congrArg Multiplicative.ofAdd h.1.one
      map_mul' := fun g j => congrArg Multiplicative.ofAdd (h.1.plain g j) }
  obtain ⟨x,hx,hne⟩ : ∃ x : QL p, (∀ g ∈ f.ker, g x = x) ∧ ¬ ∃ y, inc y = x := by
    by_contra n
    have top := whole_of_fixed ℚ_[p] f.ker (isClosed_eq h.1.cont continuous_const)
      (fun x hx => by_contra fun e => n ⟨x,hx,e⟩)
    obtain ⟨g,_,eg⟩ := h.2
    exact one_ne_zero (eg.symm.trans (show g ∈ f.ker by rw [top]; trivial))
  obtain ⟨y,hy⟩ := nearest x
  have calm : Calm A (x-inc y) := by
    intro g j e
    have e' : f g = f j := congrArg Multiplicative.ofAdd e
    rw [map_sub,map_sub,AlgEquiv.commutes,AlgEquiv.commutes]
    have ee := congrArg g (hx (g⁻¹*j) (by rw [MonoidHom.mem_ker,map_mul,map_inv,e',inv_mul_cancel]))
    rw [← AlgEquiv.mul_apply,mul_inv_cancel_left] at ee
    rw [ee]
  exact ⟨_,calm,h.minimal_rough calm (sub_ne_zero.mpr fun e => hne ⟨_,e.symm⟩)
    (fun z => by rw [sub_sub, ← map_add]; exact hy _)⟩

lemma roots (h : Wave A) :
    ∃ r : F p → QL p, (∀ t, r t ≠ 0) ∧ Rough (∏ t, r t) ∧
      ∀ g t, (g (r t)) ^ (p : ℕ) = (r (t+A g)) ^ (p : ℕ) := by
  obtain ⟨x,hc,hx⟩ := h.find_rough
  choose j _ hj using h.shift
  choose r hr using fun t => IsAlgClosed.exists_pow_nat_eq (j t x) p.2.pos
  refine ⟨r,fun t e => ?_, ?_,fun g t => ?_⟩
  · apply (_root_.map_ne_zero (j t)).mpr hx.ne
    rw [← hr,e,zero_pow p.2.ne_zero]
  · have eq : ‖∏ t, r t‖ = ‖x‖ := by
      apply pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) p.2.ne_zero |>.mp
      rw [← norm_pow, ← Finset.prod_pow, norm_prod]
      simp only [hr,norm_gloc,Finset.prod_const,Finset.card_univ,F,ZMod.card]
    intro y
    rw [eq]
    exact hx y
  · rw [← map_pow,hr,hr,← AlgEquiv.mul_apply]
    exact hc _ _ (by rw [h.1.plain,hj,hj,add_comm])

end Wave
end OAI.NumberTheory.RankCircuits.XL.Pit
