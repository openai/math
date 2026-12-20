module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Adj
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.GroupTheory.PGroup

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]
local notation "k" => ZMod p

abbrev Gl (p : Nat.Primes) := (Mat (ZMod p))ˣ

def dm : Gl p →* kˣ := Matrix.GeneralLinearGroup.det

lemma dm_val (x : Gl p) : (dm x).val = x.val.det := rfl

structure Spy (p : Nat.Primes) (G : Type) [Group G] where
  R : G →* Gl p
  mono : Injective R
  det : Surjective (dm.comp R)
  wide : Submodule.span (ZMod p)
    ((fun g ↦ (R g).val) '' {g | dm (R g) = 1}) = ⊤
  hp : (p:ℕ) = 3 ∨ (p:ℕ) = 5

namespace Spy
variable (S : Spy p G)

lemma reach (P : Mat k → Prop) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (gen : ∀ g, dm (S.R g) = 1 → P (S.R g).val) (x : Mat k) : P x := by
  refine Submodule.span_induction (p := fun y _ ↦ P y)
    (by rintro _ ⟨g,hg,rfl⟩; exact gen g hg) zero
    (fun _ _ _ _ ↦ add _ _) ?_ (S.wide.ge (show x ∈ ⊤ from trivial))
  · intro a y _ hy
    rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul]
    induction a.val with
    | zero => simpa using zero
    | succ n ih => rw [succ_nsmul]; exact add _ _ ih hy

def up (x : k) : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,x; 0,1] (by simp [Matrix.det_fin_two])

lemma up_val (x : k) : (up x).val = !![1,x;0,1] := rfl

lemma dm_up (x : k) : dm (up x) = 1 :=
  Units.ext (by simp [dm_val,up_val,Matrix.det_fin_two])


lemma up_zero : up (0:k) = 1 := Units.ext (by
  rw [up_val,Units.val_one]; exact Matrix.one_fin_two.symm)

lemma up_add (x y : k) : up (x+y) = up x * up y := Units.ext (by
  simp [up_val,add_comm])

lemma up_inj : Injective (up (p := p)) :=
  fun _ _ h ↦ congrArg (fun u : Gl p ↦ u.val 0 1) h

def us (p : Nat.Primes) : Multiplicative (ZMod p) →* Gl p where
  toFun x := up x.toAdd
  map_one' := up_zero
  map_mul' _ _ := up_add _ _

lemma south_ne {x : Gl p} (z : x.val 1 0 = 0) :
    x.val 0 0 ≠ 0 ∧ x.val 1 1 ≠ 0 := by
  have h := (dm x).ne_zero
  rwa [dm_val,Matrix.det_fin_two,z,mul_zero,sub_zero,mul_ne_zero_iff] at h

lemma fill {H : Subgroup (Gl p)} (U : ∀ x, up x ∈ H)
    (g : Gl p) (mem : g ∈ H) (dg : dm g = 1) (low : g.val 1 0 ≠ 0)
    (x : Gl p) (dx : dm x = 1) : x ∈ H := by
  have base (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 = 0)
      (r : y.val 1 1 = 1) : y ∈ H := by
    have eq := congrArg Units.val dy
    rw [dm_val,Matrix.det_fin_two,l,r,mul_one,mul_zero,sub_zero,Units.val_one] at eq
    have : y = up (y.val 0 1) := Units.ext (by
      ext i j
      fin_cases i <;> fin_cases j
      · exact eq
      · rfl
      · exact l
      · exact r)
    rw [this]; exact U _
  have base' (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 = g.val 1 0)
      (r : y.val 1 1 = g.val 1 1) : y ∈ H := by
    have eq (j) : (y * g⁻¹).val 1 j = (1 : Mat k) 1 j := by
      rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,l,r,← Units.mul_inv g]
      rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact (H.mul_mem_cancel_right (H.inv_mem mem)).mp (base _ (by simp [dg,dy]) (eq 0) (eq 1))
  have tune (y : Gl p) (l : y.val 1 0 ≠ 0) (z : k) :
      ∃ u, (y * up u).val 1 0 = y.val 1 0 ∧ (y * up u).val 1 1 = z := by
    refine ⟨(z - y.val 1 1) / y.val 1 0,?_⟩
    simp [up_val,Matrix.mul_apply,Fin.sum_univ_two,mul_div_cancel₀ _ l]
  have split (y : Gl p) (dy : dm y = 1) (l : y.val 1 0 ≠ 0) : y ∈ H := by
    obtain ⟨u,c,d⟩ := tune y l ((g.val 1 0 - y.val 1 0 * g.val 0 0) / g.val 1 0)
    have e : (y * up u * g).val 1 0 = g.val 1 0 := by
      rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,c,d,
        div_mul_cancel₀ _ low,add_sub_cancel]
    obtain ⟨w,c',d'⟩ := tune _ (e ▸ low) (g.val 1 1)
    rw [← H.mul_mem_cancel_right (U u),← H.mul_mem_cancel_right mem,
      ← H.mul_mem_cancel_right (U w)]
    exact base' _ (by simp [dy,dm_up,dg]) (c'.trans e) d'
  by_cases z : x.val 1 0 = 0
  · refine (H.mul_mem_cancel_right mem).mp (split _ (by simp [dg,dx]) ?_)
    rw [Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,z,zero_mul,zero_add]
    exact mul_ne_zero (south_ne z).2 low
  · exact split _ dx z

lemma up_card : Nat.card (us p).range = p :=
  (Nat.card_range_of_injective
    (show Injective (us p) from fun _ _ h ↦ Multiplicative.toAdd.injective (up_inj h))).trans
    ((Nat.card_congr Multiplicative.toAdd).trans (by simp [Nat.card_eq_fintype_card,ZMod.card]))

lemma full (dvd : (p:ℕ) ∣ Nat.card G) : Surjective S.R := by
  have nd : ¬ (p:ℕ) ∣ S.R.range.index := by
    intro d
    have size : Nat.card (Gl p) = _ := Matrix.card_GL_field (𝔽 := k) 2
    have d2 : (p:ℕ) * p ∣ Nat.card (Gl p) := by
      rw [← S.R.range.index_mul_card,
        show Nat.card S.R.range = _ from Nat.card_range_of_injective S.mono]
      exact mul_dvd_mul d dvd
    rw [size,Fin.prod_univ_two,ZMod.card] at d2
    rcases S.hp with hp | hp <;> rw [hp] at d2 <;> revert d2 <;> decide
  have pg := IsPGroup.of_card (p := p) (G := (us p).range) (n := 1) (by rw [up_card,pow_one])
  obtain ⟨a,ha⟩ := pg.nonempty_fixed_point_of_prime_not_dvd_card (Gl p ⧸ S.R.range) nd
  obtain ⟨w,rfl⟩ := QuotientGroup.mk_surjective a
  let c := MulAut.conj w⁻¹
  let H := S.R.range.comap c.toMonoidHom
  have U (x) : up x ∈ H := by
    change w⁻¹ * _ * w⁻¹⁻¹ ∈ S.R.range
    rw [inv_inv,mul_assoc,← QuotientGroup.eq]
    exact (ha ⟨_,Multiplicative.ofAdd x,rfl⟩).symm
  let flip := MulAut.conj w
  have ff (x) : c (flip x) = x := by simp [c,flip,MulAut.conj_apply,mul_assoc]
  have df (x) : dm (flip x) = dm x := by simp [flip,MulAut.conj_apply]
  have : ∃ g, dm (S.R g) = 1 ∧ (flip (S.R g)).val 1 0 ≠ 0 := by
    by_contra! z
    let y := Matrix.single (α := k) (1 : Fin 2) (0 : Fin 2) 1
    have b := S.reach (fun x ↦ (w.val * x * (w⁻¹).val) 1 0 = 0)
      (by simp) (fun _ _ a b ↦ by rw [mul_add,add_mul,Matrix.add_apply,a,b,add_zero])
      z ((w⁻¹).val * y * w.val)
    simp [mul_assoc,y] at b
  obtain ⟨g,dg,hg⟩ := this
  have mg : flip (S.R g) ∈ H := ⟨_,(ff _).symm⟩
  intro x
  obtain ⟨h,dh⟩ := S.det (dm x)
  change dm (S.R h) = dm x at dh
  have hx := fill U _ mg ((df _).trans dg) hg (flip (x / S.R h))
    (by rw [df,map_div,dh,div_self'])
  change c _ ∈ S.R.range at hx
  rw [ff] at hx
  exact div_mul_cancel x (S.R h) ▸ S.R.range.mul_mem hx ⟨h,rfl⟩

include S

lemma either : p = ⟨3,by decide⟩ ∨ p = ⟨5,by decide⟩ :=
  S.hp.imp (fun h ↦ Subtype.ext h) (fun h ↦ Subtype.ext h)

lemma two : (2:k) ≠ 0 := by
  rcases S.either with rfl | rfl <;> decide

lemma cop : Nat.Coprime 4 p := by
  rcases S.hp with h | h <;> rw [h] <;> decide

def pair : kˣ := Units.mk0 2 S.two

lemma pair_val : (S.pair).val = 2 := rfl

lemma pair_four : S.pair^4 = 1 := Units.ext (by
  rw [Units.val_pow_eq_pow_val,S.pair_val,Units.val_one]
  rcases S.either with rfl | rfl <;> decide)

lemma pair_gen (u : kˣ) : ∃ n : ℕ, S.pair ^ n = u := by
  have : ∀ x : k, x ≠ 0 → ∃ i : Fin 4, (2:k) ^ i.val = x := by
    rcases S.either with rfl | rfl <;> decide
  obtain ⟨i,hi⟩ := this _ u.ne_zero
  exact ⟨_,Units.ext ((Units.val_pow_eq_pow_val S.pair i.val).trans hi)⟩

omit S

structure Broad (p : Nat.Primes) (G : Type) [Group G] extends Spy p G where
  onto : Surjective R

namespace Broad
variable (F : Broad p G)

def lift : Gl p →* G :=
  (MulEquiv.ofBijective _ ⟨F.mono,F.onto⟩).symm.toMonoidHom

lemma peek (x : Gl p) : F.R (F.lift x) = x :=
  (MulEquiv.ofBijective _ ⟨F.mono,F.onto⟩).apply_symm_apply x

lemma inj : Injective F.lift := (show LeftInverse F.R F.lift from F.peek).injective

end Broad
