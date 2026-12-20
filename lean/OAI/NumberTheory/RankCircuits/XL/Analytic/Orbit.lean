module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Rational

/-!
# Level fixed fields and the special-linear orbits

In particular, denominators can be chosen light with level one.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve
open scoped LaurentSeries

open Auto

variable {N : ℕ} [NeZero N] {x : X}

lemma Light.weak_of_fixed (hx : Light x)
    (h : ∀ g ∈ GammaQ N, ratAct g x = x) : Weak N 0 (face x) := by
  obtain ⟨m, _, hw⟩ := hx.works.level
  apply hw.level
  intro γ hγ
  have e := hx.face_rat (sgQ γ)⁻¹
  rw [h _ (inv_mem ((GammaQ_compat ..).mpr hγ)), inv_inv] at e
  funext τ
  rw [slash_weight_zero, ← sgQ_smul]
  exact (congrFun e τ).symm

lemma Light.full_of_fixed (hx : Light x)
    (h : ∀ g ∈ GammaQ N, ratAct g x = x) : x ∈ full N :=
  hx.shape_face ▸ shape_full (hx.weak_of_fixed h)

lemma Light.weak (hx : Light x) (hm : x ∈ full N) : Weak N 0 (face x) :=
  hx.weak_of_fixed (fun _ => ratAct_fixed hm)

/-- SL₂(ℤ) action. -/
abbrev sgAct (γ : SG) := ratAct (sgQ γ)

lemma sgAct_mul (γ δ : SG) (x : X) :
    sgAct (γ*δ) x = sgAct γ (sgAct δ x) := by
  rw [sgAct, map_mul, ratAct_mul]

lemma sgAct_one (x : X) : sgAct 1 x = x := by rw [sgAct, map_one, ratAct_one]

lemma sgAct_congr (hx : x ∈ full N) {γ δ}
    (h : sg (ZMod N) γ = sg (ZMod N) δ) : sgAct γ x = sgAct δ x := by
  have e : sgAct (γ⁻¹ * δ) x = x := by
    apply ratAct_fixed hx
    rw [sgQ_mem_GammaQ, map_mul, map_inv, h, inv_mul_cancel]
  calc
    _ = sgAct γ (sgAct (γ⁻¹ * δ) x) := by rw [e]
    _ = _ := by rw [← sgAct_mul, mul_inv_cancel_left]

lemma finite_sg (N : ℕ) [NeZero N] : ∃ s : Finset SG,
    ∀ γ, ∃ δ ∈ s, ∀ x ∈ full N, sgAct γ x = sgAct δ x := by
  classical
  let r := sg (ZMod N)
  let f : GL2 (ZMod N) → SG := Function.invFun r
  have h := Set.finite_range f
  refine ⟨h.toFinset, fun γ => ⟨f (r γ), h.mem_toFinset.mpr ⟨_, rfl⟩, fun x hx =>
    sgAct_congr hx (Function.invFun_eq ⟨γ, rfl⟩).symm⟩⟩

lemma finite_sg_orbit (x : X) : (Set.range (fun γ => sgAct γ x)).Finite := by
  obtain ⟨n, hn, hx⟩ := full_cover x
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨s, hs⟩ := finite_sg n
  refine (s.finite_toSet.image (fun γ => sgAct γ x)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hm, he⟩ := hs γ
  exact ⟨δ, hm, (he x hx).symm⟩

def shell (x : X) := (finite_sg_orbit x).toFinset

lemma mem_shell {y} : y ∈ shell x ↔ ∃ γ, sgAct γ x = y :=
  Set.Finite.mem_toFinset _

lemma mem_shell_self (x : X) : x ∈ shell x :=
  mem_shell.mpr ⟨1, sgAct_one _⟩

omit [NeZero N] in
lemma shell_subset (hx : x ∈ full N) {s : Finset SG}
    (hs : ∀ γ, ∃ δ ∈ s, ∀ y ∈ full N, sgAct γ y = sgAct δ y) :
    (shell x : Set X) ⊆ (fun γ => sgAct γ x) '' (s : Set SG) := by
  intro y hy
  obtain ⟨γ, rfl⟩ := mem_shell.mp hy
  obtain ⟨δ, hm, he⟩ := hs γ
  exact ⟨δ, hm, (he x hx).symm⟩

lemma prod_shell {A : Type*} [CommMonoid A] (f : X → A) (x) (γ : SG) :
    ∏ y ∈ shell x, f (sgAct γ y) = ∏ y ∈ shell x, f y := by
  refine Finset.prod_bij (fun y _ => sgAct γ y) ?_
    (fun _ _ _ _ h => (sgAct γ).injective h) ?_ (fun _ _ => rfl)
  · intro y hy
    obtain ⟨δ, rfl⟩ := mem_shell.mp hy
    exact mem_shell.mpr ⟨_, sgAct_mul ..⟩
  · intro y hy
    obtain ⟨δ, rfl⟩ := mem_shell.mp hy
    exact ⟨sgAct (γ⁻¹ * δ) x, mem_shell.mpr ⟨_, rfl⟩,
      by rw [← sgAct_mul, mul_inv_cancel_left]⟩

lemma denominator_one (x : X) : ∃ d ∈ full 1, Light d ∧ d ≠ 0 ∧ Light (x*d) := by
  classical
  obtain ⟨a, b, ha, hb, hn, e⟩ := light_surj x
  let d := ∏ y ∈ shell b, y
  have l (y) (hy : y ∈ shell b) : Light y := by
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact hb.rat _
  have hd : Light d := lightAlg.prod_mem l
  refine ⟨d, hd.full_of_fixed ?_, hd, Finset.prod_ne_zero_iff.mpr ?_, ?_⟩
  · intro g hg
    obtain ⟨γ, rfl⟩ := GammaQ.exists_sgQ hg
    unfold d; rw [map_prod]
    exact prod_shell id b γ
  · intro y hy
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact (map_ne_zero _).mpr hn
  · have e' : x*b = a := ((div_eq_iff hn).mp e).symm
    unfold d
    rw [← Finset.mul_prod_erase (shell b) (fun y => y) (mem_shell_self b), ← mul_assoc, e']
    exact ha.mul (lightAlg.prod_mem (fun y hy => l y (Finset.mem_of_mem_erase hy)))

lemma full_of_fixed (h : ∀ g ∈ GammaQ N, ratAct g x = x) : x ∈ full N := by
  obtain ⟨d, hd, _, dn, hxd⟩ := denominator_one x
  have hm := full_mono (one_dvd N) hd
  have hx : x*d ∈ full N := hxd.full_of_fixed fun g hg => by
    rw [map_mul, h g hg, ratAct_fixed hm hg]
  simpa only [mul_div_cancel_right₀ _ dn] using div_mem hx hm

lemma full_one_iff : x ∈ full 1 ↔ ∀ γ, sgAct γ x = x := by
  constructor
  · intro h γ
    apply ratAct_fixed h
    rw [GammaQ_compat, CongruenceSubgroup.Gamma_one_top]
    exact Subgroup.mem_top _
  · intro h
    apply full_of_fixed
    intro g hg
    obtain ⟨γ, rfl⟩ := GammaQ.exists_sgQ hg
    exact h γ

lemma sgAct_full (hx : x ∈ full N) (γ : SG) : sgAct γ x ∈ full N := by
  apply full_of_fixed
  intro g hg
  apply (ratAct (sgQ γ⁻¹)).injective
  rw [sgAct, ← ratAct_mul, ← ratAct_mul, ← ratAct_mul]
  have h := ratAct_fixed hx (GammaQ.conj_sgQ γ⁻¹ hg)
  simpa only [map_inv, inv_inv, mul_assoc, inv_mul_cancel, ratAct_one] using h

open Polynomial hiding X

/-- The orbit polynomial (distinct conjugates). -/
def conjugates (x : X) : Polynomial X :=
  ∏ y ∈ shell x, (Polynomial.X - C y)

lemma monic_conjugates (x : X) : (conjugates x).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

lemma natDegree_conjugates (x : X) : (conjugates x).natDegree = (shell x).card := by
  rw [conjugates, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

lemma eval_conjugates (x : X) : (conjugates x).eval x = 0 := by
  rw [conjugates, eval_prod]
  exact Finset.prod_eq_zero (mem_shell_self x) (by simp)

lemma conjugates_full (x : X) (i : ℕ) : (conjugates x).coeff i ∈ full 1 := by
  rw [full_one_iff]
  intro γ
  have e : (conjugates x).map (sgAct γ) = conjugates x := by
    unfold conjugates
    rw [Polynomial.map_prod]
    simpa only [Polynomial.map_sub, map_X, map_C] using
      prod_shell (fun z => Polynomial.X - C z) x γ
  rw [← coeff_map, e]

lemma conjugates_mem (R : Subring X) (h : ∀ γ, sgAct γ x ∈ R) (i : ℕ) :
    (conjugates x).coeff i ∈ R := by
  have he : conjugates x ∈ lifts R.subtype := by
    refine prod_mem (fun y hy => (mem_lifts _).mpr ?_)
    obtain ⟨γ, rfl⟩ := mem_shell.mp hy
    exact ⟨Polynomial.X - C ⟨_, h γ⟩, by rw [Polynomial.map_sub, map_X, map_C]; rfl⟩
  obtain ⟨p, hp⟩ := (mem_lifts _).mp he
  rw [← hp, coeff_map]
  exact (p.coeff i).prop

lemma conjugates_degree (N : ℕ) [NeZero N] :
    ∃ D : ℕ, ∀ x ∈ full N, (conjugates x).natDegree ≤ D := by
  classical
  obtain ⟨s, hs⟩ := finite_sg N
  refine ⟨s.card, fun x hx => ?_⟩
  rw [natDegree_conjugates]
  have sub : shell x ⊆ s.image (fun γ => sgAct γ x) := by
    rw [← Finset.coe_subset, Finset.coe_image]
    exact shell_subset hx hs
  exact (Finset.card_le_card sub).trans Finset.card_image_le

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
