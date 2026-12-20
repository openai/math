module
public import OAI.NumberTheory.RankCircuits.Crystal.Frost
public import OAI.NumberTheory.RankCircuits.Crystal.Burst
public import OAI.NumberTheory.RankCircuits.Crystal.Bubbles
public import OAI.NumberTheory.RankCircuits.EC.Ratio

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Rain
variable {E : Env} {J : Job E} (r : Rain J)
local notation "ρ" => E.rho r.w
local notation "v" => r.w.v
local notation "ε" => r.w.v r.s

open Series Sheet Deck
local notation "G" => Grid J.d

structure Winter where
  σ : ℂ ≃+* ℂ
  tr : ℤ
  hasse : tr^2 + 1 ≤ 4*(r.q.val : ℤ)
  frost : r.Frost σ
  char : ∀ P ∈ J.full,
    r.Deep (tr • E.auto σ P - r.q.val • P - E.auto σ (E.auto σ P))
  kummer : ∀ i j : ℤ,
    let d := (i^2+tr*i*j+r.q.val*j^2).toNat
    ∃ A B : Polynomial ℂ, A.natDegree ≤ d ∧ B.natDegree ≤ d ∧
      (∀ k, v (A.coeff k) ≤ 1) ∧ (∀ k, v (B.coeff k) ≤ 1) ∧
      ∀ P ∈ grid J.fullN, P ≠ 0 → ∀ Q, Q = i • P + j • E.auto σ P → Q ≠ 0 →
        r.p.Tight 0 (B.eval (E.T.x P)) ∧
          r.p.Same 16 (B.eval (E.T.x P) * E.T.x Q) (A.eval (E.T.x P))

namespace Winter
variable {r} (w : Winter r)
open scoped SumMist

abbrev b : Burst where
  q := r.q.val
  tr := w.tr
  hasse := w.hasse

abbrev F := E.auto w.σ
def vert (y : Pt) :=
  w.tr • w.F y - r.q.val • y - w.F (w.F y)

def raw (α : w.b.Order) : Pt →+ Pt :=
  α.re • AddMonoidHom.id Pt + α.im • w.F.toAddMonoidHom

lemma raw_eq (α : w.b.Order) (P) :
    w.raw α P = α.re • P + α.im • w.F P := rfl

lemma dry_eq {x} (tiny : r.Deep x) (hx : x ∈ grid J.fullN) : x = 0 := by
  by_contra ne
  unfold Deep at tiny
  rw [r.dry hx ne] at tiny
  exact (pow_lt_one₀ r.small.1.le r.small.2 (show 16 ≠ 0 by decide)).not_ge tiny

lemma char_eq {P} (hp : P ∈ grid J.fullN) :
    w.F (w.F P) = w.b.tr • w.F P - (w.b.q:ℤ) • P := by
  rw [natCast_zsmul,eq_comm,←sub_eq_zero]
  apply dry_eq (w.char P (E.grid_level _ hp))
  have h := (E.auto_grid w.σ).mpr hp
  exact (grid _).sub_mem ((grid _).sub_mem ((grid _).zsmul_mem h _)
    ((grid _).nsmul_mem hp _)) ((E.auto_grid _).mpr h)

lemma raw_mul (α β : w.b.Order) {P} (hp : P ∈ grid J.fullN) :
    w.raw (α*β) P = w.raw α (w.raw β P) := by
  simp only [raw_eq, map_add,map_zsmul, w.char_eq hp, QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]
  module

lemma raw_grid (α : w.b.Order) {P n} (hp : P ∈ grid n) :
    w.raw α P ∈ grid n := by rw [mem_grid,←map_nsmul, mem_grid.mp hp, map_zero]

lemma raw_norm (α : w.b.Order) {P} (hp : P ∈ grid J.fullN) :
    w.raw (star α) (w.raw α P) = w.b.size α • P := by
  rw [← w.raw_mul _ _ hp, mul_comm, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
    ← w.b.size_int,raw_eq]
  simp

def level {n} (dvd : n ∣ J.fullN) : w.b.Order →+* Module.End ℤ (Grid n) where
  toFun α := {
    toFun t := ⟨w.raw α t, w.raw_grid α t.property⟩
    map_add' t u := Subtype.ext (map_add (w.raw _) t.val u.val)
    map_smul' i t := Subtype.ext (map_zsmul (w.raw _) i t.val)
  }
  map_one' := LinearMap.ext fun t => Subtype.ext (show w.raw 1 t = t by simp [raw_eq,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one])
  map_zero' := LinearMap.ext fun t => Subtype.ext (show w.raw 0 t = 0 by simp [raw_eq])
  map_mul' α β := LinearMap.ext fun t => Subtype.ext (w.raw_mul _ _ (grid_mono dvd t.property))
  map_add' α β := LinearMap.ext fun t => Subtype.ext
    (show w.raw (α+β) t = w.raw α t + w.raw β t by simp [raw_eq,add_smul]; abel)

abbrev action := w.level (J.d_dvd.trans J.main_dvd)

abbrev pi := w.action w.b.gen
abbrev bar := w.action (star w.b.gen)

lemma pi_val (t) : (w.pi t).val = w.F t.val := by
  change w.raw w.b.gen t = _
  simp [raw_eq, Burst.gen]

lemma pi_eq : ⇑w.pi = r.spin w.σ := funext fun _ => Subtype.ext (w.pi_val _)

lemma action_apply (α : w.b.Order) (t) :
    w.action α t = α.re • t + α.im • w.pi t := by
  apply Subtype.ext
  rw [AddSubgroup.coe_add,AddSubgroup.coe_zsmul,AddSubgroup.coe_zsmul,pi_val]
  rfl

lemma bar_apply (t) : w.bar t = w.tr • t - w.pi t := by
  unfold bar; rw [action_apply]
  simp [Burst.gen, sub_eq_add_neg]

lemma bubbly_div {a c} (h : r.p.Same 16 a c) (u : r.p.Tight 0 c) :
    r.Bubbly (a/c) := by
  unfold Bubbly Fog.Same
  rw [div_sub_one u.ne]
  exact h.div u

lemma pi_bijective : Function.Bijective w.pi := by
  apply Finite.injective_iff_bijective.mp
  intro x y h; exact Subtype.ext (w.F.injective (by rw [←pi_val,←pi_val,h]))

local notation "χ" => Grid.chi J.d

lemma chi_pi (x y) :
    χ (w.pi x) (w.pi y) = χ x y ^ r.q.val := by
  have near : r.p.Same 16 (w.σ (χ x y)) (χ x y ^ r.q.val) :=
    w.frost _ (J.chi_mem (J.d_dvd.trans J.main_dvd) ..) (by simp)
  rw [E.chi_natural (w.pi_val x).symm (w.pi_val y).symm] at near
  have t := r.p.teq.mpr (show v (χ x y ^ r.q.val)=1 by simp)
  have e := r.mul_exact (bubbly_div near t).wet J.d
  rw [div_pow,Grid.chi_pow,pow_right_comm,Grid.chi_pow,one_pow,div_one,
    sub_self,map_zero,r.unitM,one_mul,eq_comm, map_eq_zero,sub_eq_zero] at e
  exact (div_eq_one_iff_eq t.ne).mp e

lemma chi_left (x y) :
    χ (w.pi x) y = χ x (w.bar y) := by
  obtain ⟨y,rfl⟩ := w.pi_bijective.2 y
  have eq : w.bar (w.pi y) = r.q.val • y := by
    apply Subtype.ext
    change w.raw (star w.b.gen) (w.raw w.b.gen y) = _
    rw [w.raw_norm w.b.gen (gridL y), Burst.size_gen]
    rfl
  rw [w.chi_pi,eq,Bichar.nsmul_right]

lemma dual (α : w.b.Order) (x y) :
    χ (w.action α x) y = χ x (w.action (star α) y) := by
  have eq : w.action (star α) y = α.re • y + α.im • w.bar y := by
    rw [w.action_apply, w.bar_apply]
    simp
    module
  rw [eq,w.action_apply,Bichar.add_left,Bichar.zsmul_left,Bichar.zsmul_left,w.chi_left,
    Bichar.add_right,Bichar.zsmul_right,Bichar.zsmul_right]

end Winter
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
