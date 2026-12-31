module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Satchel.Cart
import Mathlib.Tactic.FieldSimp

/-!
# Diamond revenue 
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic
open Mirror

variable [GenericKit.{0}] {I : Type} {C : I → Ac.{0}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LengthComplete (C i)]
open Filter
open scoped Ac Topology

variable {U : UFrame I}



namespace Satchel

variable {X : Satchel C} {Y : Satchel C} {Z : Satchel C}
variable {f : X.S → ℝ} {g : Y.S → ℝ} {c : Z.S → ℝ} {W : I → ℝ}

private lemma opens_list (cart : Cart U X Y Z) (trade : Opens U X Y Z W f g c)
    {l : X.CashList} {k : Y.CashList} (vl : X.Valid U l) (vk : Y.Valid U k) :
    ∃ p : Z.CashList, Z.Valid U p ∧
      ∀ᶠ i in U.f, Trades (Z := Z) W f g c l k i (p i) := by
  classical
  obtain ⟨n,a,ha,x⟩ := vl
  obtain ⟨m,b,hb,y⟩ := vk
  obtain ⟨q,hq⟩ := trade n m
  obtain ⟨M,hM,mass⟩ := cart.mass
  let P (i) (p : Finset (Z.sites i)) :=
    ((∀ z ∈ p, z ∈ Z.s.tier i q) ∧
      p.card * Z.c.mass i ≤ (M * (a*b)) * Z.c.unit i) ∧
      Trades (Z := Z) W f g c l k i p
  have almost : ∀ᶠ i in U.f, ∃ p, P i p := by
    filter_upwards [x,y,hq,mass,cart.unit] with i xi yi qi mm unit
    obtain ⟨p,z,count,h⟩ := qi l k xi.1 yi.1
    refine ⟨p, ⟨z,?_⟩, h⟩
    calc
      _ ≤ ((l i).card : ℝ) * (k i).card * (M * (X.c.mass i * Y.c.mass i)) :=
        mul_le_mul (by exact_mod_cast count) mm (Z.c.mass_pos i).le
          (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      _ = M * (((l i).card * X.c.mass i) * ((k i).card * Y.c.mass i)) := by ring
      _ ≤ M * ((a*X.c.unit i)*(b*Y.c.unit i)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul xi.2 yi.2
          (mul_nonneg (Nat.cast_nonneg _) (Y.c.mass_pos i).le)
          (mul_nonneg ha (X.c.unit_pos i).le)) hM
      _ = _ := by rw [unit]; ring
  choose! p hp using (fun i (h : ∃ p, P i p) => h)
  exact ⟨p,⟨q,_,mul_nonneg hM (mul_nonneg ha hb),almost.mono fun i h => (hp i h).1⟩,
    almost.mono fun i h => (hp i h).2⟩

private def vol (X : Satchel C) (K : X.Reserve) (i) := rk (K i) / X.c.unit i

private lemma vol_nonneg (K : X.Reserve) (i) : 0 ≤ X.vol K i :=
  div_nonneg ((len _).sb_nonneg _) (X.c.unit_pos i).le

private lemma price_list (cart : Cart U X Y Z) (trade : Opens U X Y Z W f g c)
    {d : ℝ} (eq : ∀ᶠ i in U.f, W i = Z.s.width i * d)
    {l : X.CashList} {k : Y.CashList} (vl : X.Valid U l) (vk : Y.Valid U k)
    (K : X.Reserve) (L : Y.Reserve) :
    ∃ p : Z.CashList, Z.Valid U p ∧
      ∀ᶠ i in U.f, Y.vol L i * X.net W f l K i + X.vol K i * Y.net W g k L i -
        d * X.vol K i * Y.vol L i ≤ Z.cost W c p i := by
  obtain ⟨p,v,h⟩ := opens_list cart trade vl vk
  refine ⟨p,v,?_⟩
  filter_upwards [h,eq,cart.unit,cart.width] with i hi ei unit width
  apply le_trans _ (div_le_div_of_nonneg_right (hi (K i) (L i)) (Z.rate_pos i).le)
  apply le_of_eq
  unfold vol net rate
  rw [unit,width.1,width.2]
  conv_rhs => lhs; rhs; lhs; lhs; rw [ei]
  have hx := X.c.unit_pos i
  have hy := Y.c.unit_pos i
  have hz := Z.s.width_pos i
  field_simp

lemma price (cart : Cart U X Y Z) (trade : Opens U X Y Z W f g c)
    {d : ℝ} (eq : ∀ᶠ i in U.f, W i = Z.s.width i * d)
    {x y z r t : ℝ} (ex : X.Earns U W f x r) (ey : Y.Earns U W g y t)
    (ez : Z.Upper U W c z) :
    t*x + r*y - d*r*t ≤ z := by
  obtain ⟨K,hK,xl⟩ := ex
  obtain ⟨L,hL,yk⟩ := ey
  change Tendsto (X.vol K) _ _ at hK
  change Tendsto (Y.vol L) _ _ at hL
  have aux (ε : ℝ) (he : 0 < ε) :
      t*(x-ε) + r*(y-ε) - d*r*t ≤ z + ε := by
    obtain ⟨l,vl,lo⟩ := xl ε he
    obtain ⟨k,vk,ko⟩ := yk ε he
    obtain ⟨p,v,h⟩ := price_list cart trade eq vl vk K L
    apply le_of_tendsto (((hL.mul_const _).add (hK.mul_const _)).sub
      ((hK.const_mul d).mul hL))
    filter_upwards [lo,ko,h,ez p v ε he] with i li ki hi zi
    apply le_trans _ (hi.trans zi)
    exact sub_le_sub (add_le_add
      (mul_le_mul_of_nonneg_left li (vol_nonneg L i))
      (mul_le_mul_of_nonneg_left ki (vol_nonneg K i))) le_rfl
  let F (ε : ℝ) := t*(x-ε) + r*(y-ε) - d*r*t - ε
  have ct : Continuous F := by unfold F; fun_prop
  have : F 0 ≤ z := by
    apply le_of_tendsto ((ct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0)))
    filter_upwards [self_mem_nhdsWithin] with ε he using sub_le_iff_le_add.mpr (aux _ he)
  simpa only [F,sub_zero] using this

end Satchel
end OAI.NumberTheory.Langlands.LatticeModifications.Epic
