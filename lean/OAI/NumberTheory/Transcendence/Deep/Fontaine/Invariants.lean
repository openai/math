module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Embed

import OAI.NumberTheory.Transcendence.Arith.Local.Tate

/-!
# Galois invariants and uniqueness of the algebraic closure map
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.Deep

noncomputable section

open Arith.Local

variable {p : ℕ} [Fact p.Prime]

namespace BD

lemma leading_of_fixed (U : Subgroup (GQp p)) (hU : IsOpen (U : Set (GQp p)))
    (x : BD p) (hx : x ≠ 0) (h : ∀ g ∈ U, act g x = x) :
    x ∈ fil p 0 ∧ θ p x ≠ 0 := by
  let : Tate := Tate.assemblyStep
  obtain ⟨i,hf,hn⟩ := jump hx
  have : i = 0 := by
    by_contra ne
    let e := FontaineBase.root p (integers ℂ_[p])
    apply hn
    rw [← symbol_zero e hf]
    exact Tate.eq_zero_of_weight_ne_zero (neg_ne_zero.mpr ne) U hU _ fun g hg =>
      by rw [symbol_act e hf,h g hg]
  subst i
  exact ⟨hf,fun eq => hn ((θ_zero hf).mp eq)⟩

open IntermediateField

lemma mem_of_fixed (F : IntermediateField ℚ_[p] (Qpbar p))
    [FiniteDimensional ℚ_[p] F] (x : BD p)
    (h : ∀ g ∈ F.fixingSubgroup, act g x = x) :
    ∃ a : F, algebraMap F (BD p) a = x := by
  rcases eq_or_ne x 0 with rfl|hx
  · exact ⟨0,map_zero _⟩
  have hf := (leading_of_fixed _ F.fixingSubgroup_isOpen x hx h).1
  obtain ⟨a,ha⟩ := Arith.Local.mem_of_fixed F (θ p x) (fun g hg =>
    by rw [← θ_act g hf,h g hg])
  refine ⟨a,sub_eq_zero.mp ?_⟩
  change algebraMap (Qpbar p) (BD p) a - x = 0
  by_contra ne
  refine (leading_of_fixed _ F.fixingSubgroup_isOpen _ ne (fun g hg => by
    rw [map_sub,h g hg,act_alg,(F.mem_fixingSubgroup_iff _).mp hg _ a.property])).2 ?_
  rw [map_sub,θ_alg]
  exact sub_eq_zero.mpr ha

lemma mem_local_of_fixed (K : IntermediateField ℚ ℂ) [NumberField K]
    (ι : qbar →+* Qpbar p) (x : BD p)
    (h : ∀ g : localGal K ι, act (g : GQp p) x = x) :
    ∃ a : localField K ι, algebraMap _ (BD p) a = x := by
  apply mem_of_fixed
  rw [fixingSubgroup_localField]
  exact fun g hg => h ⟨g,hg⟩

lemma mem_qp_of_fixed (x : BD p) (h : ∀ g : GQp p, act g x = x) :
    ∃ a : ℚ_[p], algebraMap _ (BD p) a = x := by
  obtain ⟨a,rfl⟩ := mem_of_fixed ⊥ x (fun g _ => h g)
  obtain ⟨b,hb⟩ := (show ∃ b, algebraMap ℚ_[p] (Qpbar p) b = a from a.property)
  exact ⟨b, by rw [IsScalarTower.algebraMap_apply _ (Qpbar p),hb]; rfl⟩

/-! ### Uniqueness via Kummer theory

The usual embedding of Qpbar into BdR is characterized by lifting
the standard embedding into the residue field. Here is a somewhat stronger
characterization by Galois equivariance alone, useful for comparison-map
normalizations.
-/

section
variable {F : Type*} [NormedField F] [ProperSpace F] [IsUltrametricDist F]

private lemma all_powers_unit (x : F) (hx : x ≠ 0) (h₁ : ‖x‖ ≤ 1)
    (h : ∀ n : ℕ, 0 < n → ∃ y, y ^ n = x) :
    x = 1 := by
  apply mul_left_cancel₀ hx
  rw [mul_one]
  symm
  by_contra ne
  let ε := dist x (x*x)
  have he : 0 < ε := dist_pos.mpr ne
  obtain ⟨s,_,hs,hc⟩ := (isCompact_closedBall (0:F) 1).finite_cover_balls he
  let := hs.fintype
  let n := Fintype.card s
  obtain ⟨y,hy⟩ := h _ n.factorial_pos
  have hy1 : ‖y‖ ≤ 1 :=
    le_of_pow_le_pow_left₀ n.factorial_pos.ne' zero_le_one (by rwa [← norm_pow,hy,one_pow])
  have hy' (i : ℕ) : ‖y^i‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1
  have cov (i : Fin (n+1)) : ∃ r : s, dist (y^i.val) r < ε := by
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp (hc (show y^i.val ∈ _ by simpa using hy' i.val))
    obtain ⟨h,hr⟩ := Set.mem_iUnion.mp hr
    exact ⟨⟨r,h⟩,hr⟩
  choose r hr using cov
  obtain ⟨i,j,hij,eq⟩ : ∃ i j, i < j ∧ r i = r j := by
    obtain ⟨i,j,hij,e⟩ := Fintype.exists_ne_map_eq_of_card_lt r (by simp [n])
    exact hij.lt_or_gt.elim (⟨i,j,·,e⟩) (⟨j,i,·,e.symm⟩)
  have close : dist (y^i.val) (y^j.val) < ε :=
    (IsUltrametricDist.dist_triangle_max _ (r i : F) _).trans_lt
      (max_lt (hr i) (by rw [eq,dist_comm]; exact hr j))
  let d := j.val - i.val
  have step (k : ℕ) (hk : i.val ≤ k) : dist (y^k) (y^(k+d)) < ε := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show i.val+b+d = j.val+b by omega,pow_add,pow_add,dist_eq_norm,
      ← sub_mul,norm_mul,← dist_eq_norm]
    exact (mul_le_of_le_one_right dist_nonneg (hy' _)).trans_lt close
  have chain (m : ℕ) : dist (y^n.factorial) (y^(n.factorial+d*m)) < ε := by
    induction m with
    | zero => simpa using he
    | succ m ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact (IsUltrametricDist.dist_triangle_max ..).trans_lt
        (max_lt ih (step _ (by have := n.self_le_factorial; omega)))
  obtain ⟨m,hm⟩ : d ∣ n.factorial := Nat.dvd_factorial (by omega) (by omega)
  have := chain m
  rw [← hm,pow_add,hy] at this
  exact lt_irrefl _ this

private lemma all_powers (x : F) (hx : x ≠ 0)
    (h : ∀ n : ℕ, 0 < n → ∃ y, y ^ n = x) :
    x = 1 := by
  rcases le_total ‖x‖ 1 with h₁|h₁
  · exact all_powers_unit x hx h₁ h
  rw [← inv_eq_one]
  refine all_powers_unit _ (inv_ne_zero hx) (by simpa using inv_le_one_of_one_le₀ h₁) ?_
  intro n hn
  obtain ⟨y,rfl⟩ := h n hn
  exact ⟨_,inv_pow _ _⟩

end

variable (f : Qpbar p →+* BD p)
    (hf : ∀ (g : GQp p) a, act g (f a) = f (g a))

local notation "al" => algebraMap (Qpbar p) (BD p)

include hf

private lemma kumm (n k : ℕ) (hn : 0 < n)
    (hk : ∀ z, z^n = 1 → f z = al z ^ k)
    (a : Qpbar p) (ha : a ≠ 0) :
    ∃ c : BD p, c^n = f a / al a ^ k ∧
      ∀ g : GQp p, g a = a → act g c = c := by
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq a hn
  refine ⟨f b / al b ^ k, ?_, fun g hg => ?_⟩
  · rw [div_pow,pow_right_comm _ k n,← map_pow,← map_pow,hb]
  let z := g b / b
  have hz : z^n = 1 := by rw [show z = _ / b from rfl,div_pow,← map_pow,hb,hg,div_self ha]
  have hb0 : b ≠ 0 := fun h => ha (by rw [← hb,h,zero_pow hn.ne'])
  have hz0 : z ≠ 0 := div_ne_zero ((map_ne_zero g).mpr hb0) hb0
  rw [map_div₀,hf,map_pow,act_alg,show g b = z*b from (div_mul_cancel₀ _ hb0).symm,
    map_mul,map_mul,mul_pow,hk z hz]
  exact mul_div_mul_left _ _ (pow_ne_zero _ ((map_ne_zero al).mpr hz0))

private lemma roots (n : ℕ) (hn : 0 < n) :
    ∀ z, z^n = 1 → f z = al z ^ 1 := by
  rcases eq_or_ne n 1 with rfl|h1
  · simp
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (Qpbar p) n
  obtain ⟨k,hk,e⟩ := (hζ.map_of_injective (al).injective).eq_pow_of_pow_eq_one
    (show f ζ ^ n = 1 by rw [← map_pow,hζ.pow_eq_one,map_one])
  have he (z) (hz : z^n = 1) : f z = al z ^ k := by
    obtain ⟨i,_,rfl⟩ := hζ.eq_pow_of_pow_eq_one hz
    rw [map_pow,map_pow,← e,pow_right_comm]
  have hp := (Fact.out : p.Prime).ne_zero
  obtain ⟨c,hc,hg⟩ := kumm f hf n k hn he p (Nat.cast_ne_zero.mpr hp)
  obtain ⟨b,rfl⟩ := mem_qp_of_fixed c (fun g => hg g (map_natCast _ _))
  have hb : b^n * p^k = p := by
    apply (algebraMap ℚ_[p] (BD p)).injective
    rw [map_mul,map_pow,map_pow,hc,map_natCast,map_natCast,map_natCast,
      div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp))]
  obtain ⟨h,h'⟩ := mul_ne_zero_iff.mp (hb.trans_ne (Nat.cast_ne_zero.mpr hp))
  have hv := congrArg Padic.valuation hb
  rw [Padic.valuation_mul h h',Padic.valuation_pow,Padic.valuation_pow,Padic.valuation_p,
    mul_one] at hv
  have hd : (n : ℤ) ∣ 1 - k := ⟨b.valuation,by omega⟩
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
  obtain rfl : k = 1 := by omega
  exact he

theorem unique_alg (a : Qpbar p) : f a = al a := by
  rcases eq_or_ne a 0 with rfl|ha
  · simp
  let F := ℚ_[p]⟮a⟯
  let : FiniteDimensional ℚ_[p] F :=
    adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral a)
  have fixa (g : GQp p) (hg : g ∈ F.fixingSubgroup) : g a = a :=
    (F.mem_fixingSubgroup_iff _).mp hg _ (mem_adjoin_simple_self ℚ_[p] a)
  obtain ⟨x,hx⟩ := mem_of_fixed F (f a / al a) (fun g hg =>
    by rw [map_div₀,hf,act_alg,fixa g hg])
  have ha' := (map_ne_zero al).mpr ha
  have hx' : x ≠ 0 := (map_ne_zero _).mp (hx.trans_ne (div_ne_zero ((map_ne_zero f).mpr ha) ha'))
  rw [← div_eq_one_iff_eq ha',← hx]
  suffices x = 1 by rw [this,map_one]
  apply all_powers x hx'
  intro n hn
  obtain ⟨c,hc,hg⟩ := kumm f hf n 1 hn (roots f hf n hn) a ha
  obtain ⟨y,rfl⟩ := mem_of_fixed F c (fun g h => hg g (fixa g h))
  exact ⟨y, (algebraMap F (BD p)).injective (by rw [map_pow,hc,hx,pow_one])⟩

end BD

theorem BDPlus.unique_alg (f : Qpbar p →+* BDPlus p)
    (hf : ∀ (g : GQp p) a, act g (f a) = f (g a)) (a) :
    f a = algebraMap _ _ a := by
  apply BD.inj p
  rw [AlgHom.commutes]
  exact BD.unique_alg ((BD.inc p).toRingHom.comp f) (fun g x => by
    change BD.act g (BD.inc p (f x)) = _
    rw [BD.act_inc,hf]; rfl) a

end
end OAI.NumberTheory.Transcendence.Deep
