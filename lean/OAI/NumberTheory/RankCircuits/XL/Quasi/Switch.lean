module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Width

/-!
# Hecke equation after S
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi



namespace Flow
open UpperHalfPlane hiding I
open CongruenceSubgroup PowerSeries Complex ModularForm
open scoped MatrixGroups Real Manifold Topology


open ModularGroup

structure Switch (n l : ℕ) where
  j : ℕ → ℕ
  mat : ℕ → SL(2,ℤ)
  j_zero : j 0 = 0
  zero : mat 0 = S
  entries : ∀ i < l, i ≠ 0 →
    mat i 0 0 = j i ∧ mat i 1 0 = l ∧ mat i 1 1 = -(n:ℤ)*i
  perm : Set.BijOn j (Finset.range l) (Finset.range l)

variable {n l : ℕ}

open Matrix in
lemma switch_exists (hn : 0 < n) (hl : l.Prime) (h : n < l) :
    Nonempty (Switch n l) := by
  classical
  have : Fact l.Prime := ⟨hl⟩
  have nz (i : ℕ) (hi : 0 < i) (hi' : i < l) : (i : ZMod l) ≠ 0 :=
    fun e => hi'.not_ge (Nat.le_of_dvd hi ((CharP.cast_eq_zero_iff _ l i).mp e))
  have nn := nz n hn h
  let j (i : ℕ) := (-((n : ZMod l) * i)⁻¹).val
  have j0 : j 0 = 0 := by simp [j]
  have lt i : j i < l := ZMod.val_lt _
  have inv (i) (hi : i < l) : j (j i) = i := by
    unfold j
    rw [ZMod.natCast_zmod_val,mul_neg,inv_neg,neg_neg,
      mul_inv,inv_inv, ← mul_assoc,inv_mul_cancel₀ nn,one_mul,
      ZMod.val_natCast_of_lt hi]
  have ex (i : ℕ) : ∃ g : SL(2,ℤ), (i = 0 → g = S) ∧ (i < l → i ≠ 0 →
      g 0 0 = j i ∧ g 1 0 = l ∧ g 1 1 = -(n:ℤ)*i) := by
    by_cases b : i < l ∧ i ≠ 0
    · have dvd : (l:ℤ) ∣ (j i:ℤ) * (-(n:ℤ)*i) - 1 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
        unfold j
        push_cast
        rw [neg_mul,ZMod.natCast_zmod_val,neg_mul_neg,inv_mul_cancel₀ (mul_ne_zero nn (nz i (by omega) b.1)),sub_self]
      obtain ⟨k,e⟩ := dvd
      refine ⟨⟨!![j i,k;l,-(n:ℤ)*i],?_⟩,fun z => (b.2 z).elim,fun _ _ => by simp⟩
      simp only [det_fin_two_of]
      linear_combination e
    · exact ⟨S,fun _ => rfl,fun a c => (b ⟨a,c⟩).elim⟩
  choose g z e using ex
  refine ⟨j,g,j0,z 0 rfl,e,?_⟩
  exact ⟨fun i _ => Finset.mem_range.mpr (lt i),
    fun i hi k hk p => (inv i (Finset.mem_range.mp hi)).symm.trans
      ((congrArg j p).trans (inv k (Finset.mem_range.mp hk))),
    fun i hi => ⟨j i,Finset.mem_range.mpr (lt i),inv i (Finset.mem_range.mp hi)⟩⟩

def stretch (m : ℕ) (hm : m ≠ 0) := (Aff.dil m hm).move
def shift (m : ℕ) (hm : m ≠ 0) (a : ℕ) := (Aff.twist m hm a).move

lemma stretch_coe (m : ℕ) (hm : m ≠ 0) (z : ℍ) : (stretch m hm z : ℂ) = m*z := by
  simp [stretch,Aff.coe_move,Aff.dil]

lemma shift_coe (m : ℕ) (hm : m ≠ 0) (a : ℕ) (z : ℍ) :
    (shift m hm a z : ℂ) = z + a/m := by simp [shift,Aff.coe_move,Aff.twist]

lemma shift_zero (m : ℕ) (hm : m ≠ 0) (z : ℍ) : shift m hm 0 z = z :=
  UpperHalfPlane.ext (by simp [shift_coe])

namespace Switch
variable (s : Switch n l) (hl : l ≠ 0)

lemma interchange (f : Fn) (z : ℍ) (i : ℕ) (hi : i < l) (hn : i ≠ 0) :
    act f (s.mat i) (shift l hl (n*i) z) =
      f (shift l hl (s.j i) (S • stretch (l^2) (pow_ne_zero _ hl) z)) / ((l:ℂ)*z)^2 := by
  obtain ⟨a,c,d⟩ := s.entries i hi hn
  have nl : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have de : denom (s.mat i) (shift l hl (n*i) z) = (l:ℂ)*z := by
    rw [sl_denom,c,d,shift_coe]
    push_cast
    field_simp
    ring
  have arg : s.mat i • shift l hl (n*i) z =
      shift l hl (s.j i) (S • stretch (l^2) (pow_ne_zero _ hl) z) := by
    apply UpperHalfPlane.ext
    rw [sl_action,de,a,shift_coe,shift_coe,S_arg,stretch_coe]
    have det := (s.mat i).property
    rw [Matrix.det_fin_two,a,c,d] at det
    have p := congrArg (Int.cast (R := ℂ)) det
    push_cast at *
    have nz := z.ne_zero
    field_simp
    linear_combination -p
  rw [act_apply,arg,de]

lemma switch_sum (f : Fn) (z : ℍ) :
    (∑ i ∈ Finset.range l, act f (s.mat i) (shift l hl (n*i) z)) -
      (∑ j ∈ Finset.range l,
        f (shift l hl j (S • stretch (l^2) (pow_ne_zero _ hl) z))) / ((l:ℂ)*z)^2 =
    act f S z - (l:ℂ)^2 * act f S (stretch (l^2) (pow_ne_zero _ hl) z) := by
  have perm (g : ℕ → ℂ) : ∑ i ∈ Finset.range l, g (s.j i) = ∑ i ∈ Finset.range l, g i :=
    Finset.sum_nbij _ (fun _ h => s.perm.1 h) s.perm.2.1 s.perm.2.2 (fun _ _ => rfl)
  rw [Finset.sum_div, ← perm (fun j => f (shift l hl j _) / _), ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hl))]
  · rw [s.zero,s.j_zero,mul_zero,shift_zero,shift_zero,
      act_S f (stretch _ _ z),stretch_coe,Nat.cast_pow]
    congr 1
    have nz := z.ne_zero
    field_simp
  · intro i hi hn
    rw [s.interchange hl f z i (Finset.mem_range.mp hi) hn,sub_self]

variable {B : ℕ} {a : ℕ → ℤ} {f : Fn}

lemma sum_eq (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f)
    (p : l.Prime) (hb : B < l) :
    (∑ i ∈ Finset.range l, act f (s.mat i) ∘ shift l hl (n*i)) =
      a l • (l • (act f S ∘ stretch l hl)) -
        l^2 • (act f S ∘ stretch (l^2) (pow_ne_zero _ hl)) := by
  funext z
  simp only [Finset.sum_apply,Function.comp_apply,Pi.sub_apply,Pi.smul_apply]
  rw [sub_eq_iff_eq_add.mp (s.switch_sum hl f z)]
  let w := S • stretch (l^2) (pow_ne_zero _ hl) z
  have nl : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have nz := z.ne_zero
  have one : stretch l hl w = S • stretch l hl z := by
    apply UpperHalfPlane.ext
    unfold w; rw [stretch_coe,S_arg,S_arg,stretch_coe,stretch_coe,Nat.cast_pow]
    field_simp
  have two : stretch (l^2) (pow_ne_zero _ hl) w = S • z := by
    apply UpperHalfPlane.ext
    unfold w; rw [stretch_coe,S_arg,S_arg,stretch_coe,Nat.cast_pow]
    field_simp
  have e := congrFun (h.trace_fn hf p hb) w
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply,Function.comp_apply] at e
  simp only [zsmul_eq_mul,nsmul_eq_mul,Nat.cast_pow] at e ⊢
  change _ * (_ * f (stretch l hl w)) = _ * f (stretch (l^2) (pow_ne_zero _ hl) w) +
    ∑ j ∈ Finset.range l, f (shift l hl j w) at e
  rw [one,two] at e
  rw [show ∑ j ∈ Finset.range l, f (shift l hl j w) = _ from (sub_eq_of_eq_add' e).symm,
    act_S f z, act_S f (stretch l hl z),stretch_coe]
  field_simp
  ring

local notation "qp" => Function.Periodic.qParam

lemma vanished (h : RoughHecke B a) (hf : Shows 1 (intSeries a) f) (F : Family f n)
    (p : l.Prime) (hb : B < l) (m : ℕ) (hm : ¬l ∣ m) :
    (∑ i ∈ Finset.range l,
      (root l ^ m)^i * coeff m (qExpansion n (act f (s.mat i)))) = 0 := by
  let series (γ : SL(2,ℤ)) := qExpansion n (act f γ)
  have showγ γ : Shows n (series γ) (act f γ) := F.shows _ (act_mem ..)
  have dil (r) (hr : r ≠ 0) : Shows n (expand r hr (series S)) (act f S ∘ stretch r hr) := by
    simpa [rescale_one] using (showγ S).substitute n (stretch r hr) 1 r hr (fun z => by
      rw [one_mul,stretch_coe]
      unfold Function.Periodic.qParam
      rw [← exp_nat_mul]; congr 1; ring)
  have tr i : Shows n (rescale (root l ^ i) (series (s.mat i)))
      (act f (s.mat i) ∘ shift l p.ne_zero (n*i)) := by
    have nz : (n:ℂ) ≠ 0 := by exact_mod_cast F.pos.ne'
    simpa using (showγ (s.mat i)).substitute n (shift l p.ne_zero (n*i)) (root l^i)
      1 one_ne_zero (fun z => by
        rw [pow_one,shift_coe]
        unfold Function.Periodic.qParam root
        rw [← exp_nat_mul,← exp_add]
        congr 1
        push_cast
        have : (l:ℂ) ≠ 0 := by exact_mod_cast p.ne_zero
        field_simp
        ring)
  have sum := Shows.sum (Finset.range l) _ _ (fun i _ => tr i)
  rw [s.sum_eq p.ne_zero h hf p hb] at sum
  have e := congrArg (coeff m) (sum.series_unique
    ((((dil l p.ne_zero).nsmul l).zsmul (a l)).sub
      ((dil (l^2) (pow_ne_zero _ p.ne_zero)).nsmul (l^2))) (Nat.cast_pos.mpr F.pos))
  rw [map_sub,map_zsmul,map_nsmul,map_nsmul,coeff_expand,coeff_expand,
    ite_eq_right hm,ite_eq_right (fun d => hm ((dvd_pow_self _ (by decide)).trans d)),
    smul_zero,smul_zero,smul_zero,sub_self,map_sum] at e
  exact (Finset.sum_congr rfl (fun i _ => by rw [coeff_rescale,pow_right_comm])).trans e

end Switch
end Flow
end OAI.NumberTheory.RankCircuits.XL.Quasi
