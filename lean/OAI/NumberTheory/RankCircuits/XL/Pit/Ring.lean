module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Spark

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Loop (p : Nat.Primes) where
  e : ℕ
  d : ℕ
  size : e = d * ((p : ℕ)-1)
  tame : ¬(p : ℕ) ∣ e

namespace Loop
variable (L : Loop p)

lemma ne : L.e ≠ 0 := level_ne_zero L.tame

instance : NeZero L.e := ⟨L.ne⟩

lemma d_pos : 0 < L.d := Nat.pos_of_ne_zero fun h => L.ne (by rw [L.size,h,zero_mul])

def cut := L.d * (p : ℕ)

lemma cut_eq : L.cut = L.d + L.e := by
  rw [cut,L.size,← mul_one_add]
  congr 1
  have := p.2.pos
  omega

def H : Subgroup (G p) where
  carrier := {g | g ∈ inertia p ∧ North.tame p L.e g = 0}
  one_mem' := ⟨one_mem _, tame_one _ _⟩
  mul_mem' := by
    rintro g h ⟨gi,hg⟩ ⟨hi,hh⟩
    exact ⟨mul_mem gi hi, by rw [tame_mul gi hi,hg,hh,zero_add]⟩
  inv_mem' := by
    rintro g ⟨gi,hg⟩
    exact ⟨inv_mem gi, by rw [tame_inv gi,hg,neg_zero]⟩

lemma wild_le : wild p ≤ L.H :=
  fun _ hg => ⟨wild_le_inertia p hg, tame_wild hg _⟩

lemma tau_pow : tau p ^ L.e ∈ L.H :=
  ⟨pow_mem (tau_mem p) _, by rw [tame_pow (tau_mem p), ZMod.natCast_self, zero_mul]⟩

lemma ω_eq {g : G p} (hg : g ∈ L.H) : ω p g = 1 := by
  have d : ((p : ℕ)-1) ∣ L.e := by rw [L.size]; exact dvd_mul_left _ _
  apply (algebraMap (F p) (kL p)).injective
  rw [ω_cycl, cycl₁_inertia p hg.1, ← tame_cast L.tame d, hg.2,
    map_zero, ZMod.val_zero, pow_zero, map_one]

instance : L.H.Normal where
  conj_mem h hh g := by
    have hi : g*h*g⁻¹ ∈ inertia p := Subgroup.Normal.conj_mem inferInstance _ hh.1 _
    refine ⟨hi,?_⟩
    obtain ⟨x,hx⟩ := exists_radical p L.ne
    have hy : (g⁻¹) x ^ L.e = (p : ℕ) := by rw [← map_pow, hx, map_natCast]
    rw [tame_eq_iff hi L.tame hx, ZMod.val_zero, pow_zero, one_mul,
      AlgEquiv.mul_apply, AlgEquiv.mul_apply, tame_action hh.1 L.tame hy, hh.2,
      ZMod.val_zero, pow_zero, one_mul, ← AlgEquiv.mul_apply, mul_inv_cancel]
    rfl

/-- Refine to kill a finite tame action. -/
lemma refine (S : Set (G p)) (ho : IsOpen S) (hw : (wild p : Set (G p)) ⊆ S) :
    ∃ L : Loop p, (L.H : Set (G p)) ⊆ S := by
  by_contra hn
  suffices ∃ g ∈ inertia p, g ∈ Sᶜ ∧ ∀ n, ¬(p : ℕ) ∣ n → North.tame p n g = 0 by
    obtain ⟨g,gi,hg,h⟩ := this
    exact hg (hw (wild_of_tame gi h))

  apply joint_tame ho.isClosed_compl (fun _ => 0) (fun _ _ _ _ => map_zero _)
  intro n nd
  have nt : ¬(p : ℕ) ∣ n * ((p : ℕ)-1) := by
    rw [p.2.dvd_mul]
    have := p.2.two_le
    exact not_or.mpr ⟨nd,Nat.not_dvd_of_pos_of_lt (by omega) (by omega)⟩
  let L : Loop p := ⟨_,n,rfl,nt⟩
  obtain ⟨g,hg,ng⟩ := Set.not_subset.mp (fun h => hn ⟨L,h⟩)
  exact ⟨g,hg.1,ng, by rw [← tame_cast L.tame (dvd_mul_right _ _), hg.2, map_zero]⟩

lemma prod_shift {M : Type*} [CommMonoid M] (f : ℕ → M) {n : ℕ} (h : f n = f 0) :
    ∏ i ∈ Finset.range n, f (i+1) = ∏ i ∈ Finset.range n, f i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.prod_range_succ, h, Finset.prod_range_succ']

private lemma inertia_hold {x : QL p} (hw : ∀ g ∈ wild p, g x = x)
    (ht : tau p x = x) : ∀ g ∈ inertia p, g x = x := by
  let H := MulAction.stabilizer (G p) x
  have hc : IsClosed (H : Set (G p)) :=
    isClosed_eq (locally_eval ℚ_[p] x).continuous continuous_const
  exact fun _ hg => inertia_generates p H hc hw ht hg

lemma norm_e {x : QL p} (hx : x ≠ 0) (h : ∀ g : L.H, g.val x = x) :
    ∃ n : ℤ, ‖x‖ ^ L.e = ‖((p : ℕ) : QL p)‖ ^ n := by
  let y := ∏ i ∈ Finset.range L.e, (tau p ^ i) x
  have hy : ‖y‖ = ‖x‖ ^ L.e := by simp only [y,norm_prod,norm_gloc,Finset.prod_const,Finset.card_range]
  rw [← hy]
  have yn : y ≠ 0 := norm_ne_zero_iff.mp (by rw [hy]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr hx))
  apply unram_zpow yn
  apply inertia_hold
  · intro g hg
    dsimp [y]
    rw [map_prod]
    refine Finset.prod_congr rfl (fun i _ => ?_)
    let t := tau p ^ i
    have hm : t⁻¹*g*t ∈ L.H := by
      simpa only [inv_inv] using Subgroup.Normal.conj_mem inferInstance _ (L.wild_le hg) t⁻¹
    have he : (t⁻¹*g*t) x = x := h ⟨_,hm⟩
    replace he := congrArg t he
    rw [← AlgEquiv.mul_apply, mul_assoc t⁻¹, mul_inv_cancel_left] at he
    exact he
  · dsimp [y]
    rw [map_prod]
    simp only [← AlgEquiv.mul_apply, ← pow_succ']
    apply prod_shift (fun i => (tau p ^ i) x)
    rw [pow_zero]
    exact h ⟨_,L.tau_pow⟩

end Loop
end OAI.NumberTheory.RankCircuits.XL.Pit
