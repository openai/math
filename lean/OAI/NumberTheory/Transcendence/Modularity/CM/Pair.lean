module

public import OAI.NumberTheory.Transcendence.Modularity.CM.Characteristic
public import OAI.NumberTheory.Transcendence.MixedTate.Modular.Hecke

/-!
# Cuspidal unary theta pairs with linear weights

Scale arguments independently by positive integers. Products have finite
weight-two slash orbit: use theta transformations and finite Hecke cosets;
the combined multiplier has only finitely many choices by connectedness.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CM

open Filter
open scoped MatrixGroups
open PadicLogarithms.Gross.Quadratic.Theta UpperHalfPlane

open ModularForm
open scoped Topology

structure Orbit (f : ℍ → ℂ) : Prop where
  finite : (Set.range fun γ : SL(2, ℤ) => f ∣[(2 : ℤ)] γ).Finite
  zero_at (γ : SL(2, ℤ)) : IsZeroAtImInfty (f ∣[(2 : ℤ)] γ)

namespace Θ

open MixedTate.Modular MixedTate.Modular.Weight

variable {q d : ℕ} (N : ℕ)

/-- The finitely many possible target functions. -/
abbrev Targets (q : ℕ) := Index q × Slot N × Slot N

def target (d) (t : Targets N q) (z : ℍ) :=
  fn d (r N t.2.1) (r N t.2.2) (toReal t.1.mat • z : ℍ)

lemma target_limit (hd : d ≤ 1) (t : Targets N q) :
    ∃ c, Tendsto (target N d t) atImInfty (𝓝 c) ∧ (d = 1 → c = 0) := by
  obtain ⟨c,h,he⟩ := limit hd (r N t.2.1) (r N t.2.2)
  exact ⟨c,h.comp (tendsto_smul_atImInfty
    (by simp [Index.mat,val_B t.1.pos_q])), he⟩

open Matrix in
lemma representatives (hq : 0 < q) (γ : SL(2,ℤ)) :
    ∃ (δ : SL(2,ℤ)) (i : Index q), toReal (Vmat q) * SpecialLinearGroup.mapGL ℝ γ =
      SpecialLinearGroup.mapGL ℝ δ * toReal i.mat := by
  let V : Matrix (Fin 2) (Fin 2) ℤ := !![(q : ℤ),0;0,1]
  obtain ⟨δ,i,h⟩ := Index.reps hq (V * γ.val) (by rw [det_mul]; simp [V])
  refine ⟨δ,i,?_⟩
  rw [← toReal_qsl, ← toReal_qsl, ← map_mul, ← map_mul]
  apply congrArg toReal
  apply Units.ext
  have hv : Index.toQ V = (Vmat q).val := by
    rw [val_V hq]
    change V.map Int.cast = _
    rw [Matrix.eta_fin_two (V.map _)]
    simp [V]
  rw [Units.val_mul, Units.val_mul, ← hv, ← i.cast_mat]
  exact (map_mul Index.toQ V γ.val).symm.trans (by rw [h,map_mul]; rfl)

def scalar (d : ℕ) (t : Targets N q) : ℂ :=
  (t.1.d : ℂ)⁻¹ ^ ((1+2*d)*eN N)

variable [NeZero N]

lemma scale_transform (hd : d ≤ 1) (hq : 0 < q) (j) (γ : SL(2,ℤ)) :
    ∃ (t : Targets N q) (F : ℍ → ℂ), Continuous F ∧
      (∀ z, F z ^ (2 * eN N) = denom γ z ^ ((1+2*d)*eN N) * scalar N d t) ∧
      ∀ z, fn d (r N j) 0 (q * ((γ • z : ℍ) : ℂ)) = F z * target N d t z := by
  obtain ⟨δ,i,h⟩ := representatives hq γ
  obtain ⟨k,l,F,c,p,g⟩ := transform_fin N hd δ j 0
  refine ⟨⟨i,k,l⟩, fun z => F (toReal i.mat • z), c.comp (continuous_const_smul _),
    fun z => ?_, fun z => ?_⟩
  · have H := congrArg (fun A => denom A z) h
    rw [cocycle (by simp), cocycle (toReal_pos i.det_pos), denom_toReal,
      val_V hq, denom_toReal, Index.mat, val_B i.pos_q] at H
    simp at H
    rw [p,scalar, ← mul_pow]
    congr 1
    rw [← div_eq_mul_inv, eq_div_iff (by exact_mod_cast i.d_pos.ne')]
    exact H.symm
  · rw [← smul_V hq, show γ • z = Matrix.SpecialLinearGroup.mapGL ℝ γ • z from rfl,
      ← mul_smul,h,mul_smul, show (0 : ℚ) = r N 0 by simp [r]]
    exact g _

def roots (x : ℂ) := {c : ℂ | c ^ (2 * eN N) = x}

lemma finite_roots (x : ℂ) : (roots N x).Finite := by
  have : 0 < 2 * eN N := by have := NeZero.pos N; unfold eN; positivity
  simpa [roots, Polynomial.IsRoot, sub_eq_zero] using
    Polynomial.finite_setOfPred_isRoot (Polynomial.X_pow_sub_C_ne_zero this x)

variable {p : ℕ}

def pair (p q : ℕ) (a b : ℚ) (z : ℍ) : ℂ :=
  fn 1 a 0 (p * (z:ℂ)) * fn 0 b 0 (q * (z:ℂ))

lemma pair_transform (hp : 0 < p) (hq : 0 < q) (j k) (γ : SL(2,ℤ)) :
    ∃ (t : Targets N p) (u : Targets N q),
      ∃ c ∈ roots N (scalar N 1 t * scalar N 0 u),
      pair p q (r N j) (r N k) ∣[(2:ℤ)] γ =
        c • (target N 1 t * target N 0 u) := by
  obtain ⟨t,F,cf,pf,hf⟩ := scale_transform N le_rfl hp j γ
  obtain ⟨u,G,cg,pg,hg⟩ := scale_transform N (Nat.zero_le _) hq k γ
  let H (z : ℍ) := F z * G z / (denom γ z)^2
  have ch : Continuous H := (cf.mul cg).div
    (((continuous_const.mul continuous_coe).add continuous_const).pow 2)
    (fun z => pow_ne_zero _ (denom_ne_zero γ z))
  have sub : Set.range H ⊆ roots N (scalar N 1 t * scalar N 0 u) := by
    rintro _ ⟨z,rfl⟩
    change (_ / _) ^ _ = _
    rw [div_pow, mul_pow, pf, pg, div_eq_iff
      (pow_ne_zero _ (pow_ne_zero _ (denom_ne_zero γ z)))]
    ring
  have eq := (isPreconnected_range ch).isDiscrete_iff_subsingleton.mp
    (((finite_roots N _).subset sub).isDiscrete)
  refine ⟨t,u,H I,sub (Set.mem_range_self _), ?_⟩
  ext z : 1
  rw [eq (Set.mem_range_self I) (Set.mem_range_self z),
    SL_slash_apply, pair, hf, hg, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  unfold H
  rw [zpow_neg, zpow_ofNat]
  ring

lemma orbit_pair' (hp : 0 < p) (hq : 0 < q) (j k) :
    Orbit (pair p q (r N j) (r N k)) where
  finite := by
    refine (Set.finite_iUnion (fun t : Targets N p => Set.finite_iUnion
      (fun u : Targets N q => (finite_roots N (scalar N 1 t * scalar N 0 u)).image
        (fun c => c • (target N 1 t * target N 0 u))))).subset ?_
    rintro _ ⟨γ,rfl⟩
    obtain ⟨t,u,c,h,e⟩ := pair_transform N hp hq j k γ
    exact Set.mem_iUnion.mpr ⟨t,Set.mem_iUnion.mpr ⟨u,c,h,e.symm⟩⟩
  zero_at γ := by
    obtain ⟨t,u,c,-,e⟩ := pair_transform N hp hq j k γ
    obtain ⟨x,hx,h⟩ := target_limit N le_rfl t
    obtain ⟨y,hy,-⟩ := target_limit N (Nat.zero_le _) u
    have l := (hx.mul hy).const_mul c
    rw [h rfl, zero_mul, mul_zero] at l
    rw [e]
    exact l

lemma exists_r (a : ℚ) (h : a.den ∣ N) : ∃ j, r N j = a := by
  obtain ⟨m,e⟩ := h
  refine ⟨2*a.num*m, ?_⟩
  rw [r,div_eq_iff (mul_ne_zero (by decide) (by exact_mod_cast NeZero.ne N)),e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  ring

lemma orbit_pair (hp : 0 < p) (hq : 0 < q) (a b : ℚ) : Orbit (pair p q a b) := by
  let M := a.den * b.den
  have : NeZero M := ⟨mul_ne_zero a.den_nz b.den_nz⟩
  obtain ⟨j,hj⟩ := exists_r M a (dvd_mul_right ..)
  obtain ⟨k,hk⟩ := exists_r M b (dvd_mul_left ..)
  rw [← hj,← hk]
  exact orbit_pair' M hp hq j k

end Θ
end OAI.NumberTheory.Transcendence.Modularity.CM
