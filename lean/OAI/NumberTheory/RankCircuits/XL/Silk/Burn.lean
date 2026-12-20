module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Rotor

/-! # Norm kills residue Kummer classes on a cyclic cover -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk


variable {F : Type*} [Field F]
variable {B G P : Span F} {x y ζ : F} {r n : ℕ} {σ : F ≃+* F}
open Finset

namespace Rotor

def Reach (B G : Span F) (n : ℕ) (x : F) : Prop :=
  ∀ P, Bond G P → ∃ a ∈ B, ∃ b ∈ B, a ^ n = x * b ∧ b ∉ P

variable (c : Rotor B G y ζ r σ)
include c

lemma cycle_iff {i : ℕ} (hi : i < r) : (σ ^ i) x ∈ G ↔ x ∈ G := by
  refine ⟨fun h => ?_,fun h => c.cycle h i⟩
  have g : (σ ^ (r-i) * σ ^ i) x ∈ G := c.cycle h (r-i)
  rw [←pow_add,Nat.sub_add_cancel hi.le,c.order] at g
  exact g

lemma cycle_bond (h : Bond G P) {i : ℕ} (hi : i < r) :
    Bond G (air (σ ^ i).symm P) := by
  have e : air (σ ^ i).symm G = G := Span.ext fun _ => by
    rw [mem_air_equiv,RingEquiv.symm_symm,c.cycle_iff hi]
  simpa only [e] using h.air_bond (σ ^ i).symm

local notation "N" => Twist.run (Twist.norm r) σ

lemma norm_reach (h : CutPower G n x) : Reach B G n (N x) := by
  classical
  intro P hp
  obtain ⟨a,ha,b,hb,e,g⟩ := h ((range r).image fun i => air (σ ^ i).symm P)
    (by
      intro _ h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact c.cycle_bond hp (mem_range.mp hi))
  refine ⟨_,c.norm_mem ha,_,c.norm_mem hb,?_,?_⟩
  · simpa only [Twist.run,map_pow,map_mul,prod_pow,prod_mul_distrib]
      using congrArg N e
  · have : N b ∈ surround G P := by
      change ∏ i ∈ range r, (σ ^ i) b ∈ _
      refine prod_induction _ _ (fun _ _ h => hp.prime.surround.mul h)
        hp.prime.surround.one (fun i hi => ⟨c.cycle hb _,?_⟩)
      exact mt (mem_air_equiv (σ ^ i).symm).mpr (g _ (mem_image_of_mem _ hi))
    exact this.2

lemma reach_mem (noeth : Noeth G G)
    (h : Reach B G n x) (e : σ x = x) : x ∈ B := by
  refine c.fixed (c.box.bond_test noeth (fun P hp => ?_)) e
  obtain ⟨a,ha,b,hb,d,g⟩ := h P hp
  exact ⟨b,c.le hb,g,by rw [←d]; exact c.box.pow_mem (c.le ha) _⟩

lemma reach_power (noeth : Noeth G G) (hn : 0 < n)
    (u : ∀ a, UnitAt B a → ∃ b ∈ B, b ^ n = a)
    (hx : x ∈ B) (nx : x ≠ 0) :
    Reach B G n x → ∃ b ∈ B, b ^ n = x := by
  refine c.base.peel (fun x => Reach B G n x → ∃ b ∈ B, b ^ n = x)
    (fun _ h _ => u _ h) ?_ x hx nx
  intro x hx nx p hp np prime dvd ih h
  have smaller : Reach B G n (x / p ^ n) := by
    intro P hP
    obtain ⟨a,ha,b,hb,e,g⟩ := h P hP
    have : a ∈ ⌜p⌝ * B := by
      by_contra bad
      apply prime.outside_pow ha bad n
      silk
    exact ⟨a/p,by silk,b,hb,by rw [div_pow,e,div_mul_eq_mul_div],g⟩
  have mem := c.reach_mem noeth smaller (by
    rw [map_div₀,map_pow,c.fixes _ hx,c.fixes _ hp])
  obtain ⟨a,ha,e⟩ := ih n hn mem smaller
  exact ⟨a*p,c.base.box.mul_mem ha hp,
    by rw [mul_pow,e, div_mul_cancel₀ _ (pow_ne_zero _ np)]⟩

theorem burns (noeth : Noeth G G) (hn : 0 < n)
    (u : ∀ a, UnitAt B a → ∃ b ∈ B, b ^ n = a) :
    Burns G σ n (Twist.norm r) := by
  intro x hx nx h
  obtain ⟨a,ha,e⟩ := c.reach_power noeth hn u (c.norm_mem hx)
    (Twist.ne _ _ nx) (c.norm_reach h)
  exact ⟨a,c.le ha,e⟩

end Rotor
end OAI.NumberTheory.RankCircuits.XL.Silk
