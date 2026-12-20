module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Finite

/-!
# Width of a finite orbit
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

abbrev Fn := ℍ → ℂ

def act (f : Fn) (γ : SL(2,ℤ)) := f ∣[(2:ℤ)] γ

def orbit (f : Fn) : Set Fn := Set.range (act f)

lemma act_mem (f : Fn) (γ : SL(2,ℤ)) : act f γ ∈ orbit f := ⟨_,rfl⟩

lemma act_mul (f : Fn) (γ x : SL(2,ℤ)) : act f (γ*x) = act (act f γ) x :=
  SlashAction.slash_mul ..

lemma act_one (f : Fn) : act f 1 = f := by simp [act]

lemma act_inj (γ : SL(2,ℤ)) {f g} (h : act f γ = act g γ) : f = g := by
  have e := congrArg (fun a => act a γ⁻¹) h
  simpa [← act_mul,act_one] using e

lemma act_apply (f : Fn) (γ : SL(2,ℤ)) (z : ℍ) :
    act f γ z = f (γ • z) / denom γ z ^ 2 := by
  rw [act,SL_slash_apply,zpow_neg,zpow_ofNat,div_eq_mul_inv]

lemma act_T (f : Fn) (n : ℤ) (z : ℍ) :
    act f (T^n) z = f ((n:ℝ) +ᵥ z) := by
  rw [act_apply,modular_T_zpow_smul]
  rw [sl_denom]
  simp [coe_T_zpow]

lemma S_arg (z : ℍ) : ↑(S • z : ℍ) = (-1:ℂ) / z := by
  rw [sl_action,denom_S]; simp [S]

lemma act_S (f : Fn) (z : ℍ) : act f S z = f (S • z) / (z:ℂ)^2 := by
  rw [act_apply,denom_S]

variable {f g h : Fn}

lemma orbit_act (hg : g ∈ orbit f) (γ : SL(2,ℤ)) : act g γ ∈ orbit f := by
  obtain ⟨x,rfl⟩ := hg
  rw [← act_mul]
  exact act_mem ..

lemma exists_T (ho : (orbit f).Finite) :
    ∃ n : ℕ, 0 < n ∧ ∀ g ∈ orbit f, act g (T^n) = g := by
  have := ho.fintype
  let P (a : ℕ) (g : orbit f) : orbit f := ⟨_,orbit_act g.property (T^a)⟩
  obtain ⟨a,b,h,e⟩ : ∃ a b, a < b ∧ P a = P b := by
    obtain ⟨a,b,n,e⟩ := Finite.exists_ne_map_eq_of_infinite P
    exact n.lt_or_gt.elim (fun l => ⟨_,_,l,e⟩) (fun l => ⟨_,_,l,e.symm⟩)
  refine ⟨b-a,by omega,fun g hg => act_inj (T^a) ?_⟩
  rw [← act_mul, ← pow_add,Nat.sub_add_cancel h.le]
  exact congrArg Subtype.val (congrFun e.symm ⟨g,hg⟩)

structure Family (f : Fn) (n : ℕ) : Prop where
  fin : (orbit f).Finite
  pos : 0 < n
  width : ∀ g ∈ orbit f, act g (T^n) = g
  shows : ∀ g ∈ orbit f, Shows n (qExpansion n g) g

lemma T_apply (n : ℕ) (hg : act g (T^n) = g) (z : ℍ) :
    g ((n:ℝ) +ᵥ z) = g z := by
  rw [← zpow_natCast] at hg
  simpa only [act_T,Int.cast_natCast] using congrFun hg z

lemma family (ho : FiniteOrbit f) (hm : Moderate f) (hd : MDiff f) : ∃ n, Family f n := by
  obtain ⟨n,p,e⟩ := exists_T ho
  refine ⟨n, ho,p,e,?_⟩
  rintro _ ⟨γ,rfl⟩
  have hp := Moderate.periodic_of_shift (act f γ) (n:ℝ) (fun z w hw => by
    have : z = (n:ℝ) +ᵥ w := UpperHalfPlane.ext (by rw [coe_vadd,hw,add_comm])
    rw [this,T_apply n (e _ (act_mem ..))])
  have np := Nat.cast_pos (α := ℝ) |>.mpr p
  exact hasSum_qExpansion np hp (hd.slash 2 γ) (hm.slash_bounded hd 2 γ np hp)

namespace Family

variable {n : ℕ}

lemma no_constant (F : Family f n) (hg : g ∈ orbit f) (hh : h ∈ orbit f)
    (c : ℂ) (hc : ∀ z, g z - h z = c) : g = h := by
  have diff z : act g S z - act h S z = c / (z:ℂ)^2 := by
    rw [act_S,act_S,← sub_div,hc]
  have e := diff ((n:ℝ) +ᵥ UpperHalfPlane.I)
  rw [T_apply n (F.width _ (orbit_act hg S)),T_apply n (F.width _ (orbit_act hh S)),
    diff,coe_vadd] at e
  have zero : c = 0 := by
    by_contra nz
    rw [div_eq_mul_inv,div_eq_mul_inv] at e
    have i := congrArg Complex.im (inv_inj.mp (mul_left_cancel₀ nz e))
    simp [sq] at i
    have : (0:ℝ) < n := Nat.cast_pos.mpr F.pos
    linarith
  exact funext fun z => sub_eq_zero.mp ((hc z).trans zero)

lemma separate (F : Family f n) (hg : g ∈ orbit f) (hh : h ∈ orbit f)
    (e : ∀ m : ℕ, m ≠ 0 → coeff m (qExpansion n g) = coeff m (qExpansion n h)) :
    g = h := by
  let s := qExpansion n g - qExpansion n h
  refine F.no_constant hg hh (coeff 0 s) (fun z => ?_)
  refine (((F.shows _ hg).sub (F.shows _ hh)) z).unique ?_
  have term (m : ℕ) (hm : m ≠ 0) : coeff m s = 0 := by
    unfold s; rw [map_sub,e m hm,sub_self]
  refine (hasSum_ite_eq 0 (coeff 0 s)).congr_fun (fun i => ?_)
  change coeff i s * _ = _
  by_cases hi : i = 0
  · simp [hi]
  · simp [term i hi,hi]

end Family
end Flow
end OAI.NumberTheory.RankCircuits.XL.Quasi
