module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Spy
public import OAI.NumberTheory.RankCircuits.XL.Seed.Duet

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]
local notation "k" => ZMod p

namespace Spy

def pr : Mat k →+ sl p where
  toFun x := ⟨(2:k) • x - x.trace • 1,(mem_sl _).mpr (by simp [mul_comm])⟩
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by
    simp only [Matrix.trace_add,smul_add,add_smul,Submodule.coe_add]
    abel)

lemma pr_val (x : Mat k) :
    (pr x).val = (2:k) • x - x.trace • 1 := rfl

lemma pale_sl (p : Nat.Primes) : Pale p (sl p) :=
  ⟨inferInstance,fun x ↦ by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]⟩

lemma card_sl (p : Nat.Primes) : Nat.card (sl p) = (p:ℕ)^3 := by
  rw [Module.natCard_eq_pow_finrank (K := ZMod p),finrank_sl,Nat.card_eq_fintype_card,ZMod.card]

def flash : sl p →+ sl p →+ k where
  toFun x :=
    { toFun := fun y ↦ (x.val * y.val).trace
      map_zero' := by simp
      map_add' := fun _ _ ↦ by simp [mul_add] }
  map_zero' := DFunLike.ext _ _ fun _ ↦ by change ((0:sl p).val * _).trace = 0; simp
  map_add' x y := DFunLike.ext _ _ fun _ ↦ by simp [add_mul]

lemma flash_val (x y : sl p) : flash x y = (x.val * y.val).trace := rfl

lemma anti (x y : sl p) :
    x.val * y.val + y.val * x.val = flash x y • (1 : Mat k) := by
  have d (z : sl p) : z.val 1 1 = -z.val 0 0 :=
    eq_neg_of_add_eq_zero_right (by rw [← Matrix.trace_fin_two]; exact sl_trace z)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [flash_val,Matrix.trace_fin_two,Matrix.mul_apply,Fin.sum_univ_two,d] <;> ring

lemma pr_sq (x : Mat k) :
    (pr x).val * (pr x).val = (x.trace^2 - 4*x.det) • (1 : Mat k) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pr_val,Matrix.trace_fin_two,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply] <;> ring

variable (S : Spy p G)

include S in
lemma pr_onto : Surjective (pr (p := p)) := by
  intro x
  exact ⟨(2:k)⁻¹ • x.val, Subtype.ext (by
    rw [pr_val,Matrix.trace_smul,sl_trace,smul_zero,zero_smul,sub_zero,
      smul_smul,mul_inv_cancel₀ S.two,one_smul])⟩

include S in
lemma flash_inj : Injective (flash (p := p)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
  have e : flash x (pr (Matrix.single j i 1)) = 0 := by rw [hx]; rfl
  rw [flash_val,pr_val,mul_sub,mul_smul_comm,mul_smul_comm,mul_one,
      Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_smul,sl_trace,smul_zero,sub_zero,
      Matrix.trace_mul_single,MulOpposite.op_one,one_smul] at e
  exact (smul_eq_zero.mp e).resolve_left S.two

def beat : Dance G (sl p) where
  act g := (dm (S.R g)).val • (slAdj p (S.R g)).toAddMonoidHom
  one x := by
    change (_:k) • slAdj p (S.R _) x = _
    rw [map_one,map_one,map_one,Units.val_one,one_smul]; rfl
  mul g h x := by
    change (_:k) • slAdj p (S.R _) x = (_:k) • slAdj p (S.R g) ((_:k) • slAdj p (S.R h) x)
    rw [map_mul,map_mul,map_mul,map_smul,smul_smul,Units.val_mul]; rfl

lemma beat_do (g : G) (x : sl p) :
    S.beat g x = (dm (S.R g)).val • slAdj p (S.R g) x := rfl

lemma flash_map (g : G) (x y : sl p) :
    flash (slAdj p (S.R g) x) (S.beat g y) = (dm (S.R g)).val * flash x y := by
  rw [beat_do,flash_val,flash_val,Submodule.coe_smul_of_tower,mul_smul_comm,Matrix.trace_smul]
  simp [slAdj_val,mul_assoc,Matrix.trace_mul_comm (S.R g).val]

lemma beat_mul {g : G} (d : dm (S.R g) = 1) (x : sl p) :
    (S.beat g x).val * (S.R g).val = (S.R g).val * x.val := by
  rw [beat_do,d,Units.val_one,one_smul,slAdj_val]
  simp [mul_assoc]

lemma beat_pr {g : G} (d : dm (S.R g) = 1) (x : Mat k) :
    S.beat g (pr x) =
      pr ((S.R g).val * x * ((S.R g)⁻¹).val) := by
  rw [beat_do,d,Units.val_one,one_smul]
  apply Subtype.ext
  rw [slAdj_val,pr_val,pr_val,Matrix.trace_units_conj,mul_sub,sub_mul]
  simp

lemma pr_fixed {g : G} (d : dm (S.R g) = 1) :
    S.beat g (pr (S.R g).val) = pr (S.R g).val := by
  simp [S.beat_pr d,mul_assoc]

lemma coin {A : Type} [AddCommGroup A] (f : sl p →+ A)
    (h : ∀ g x, f (S.beat g x) = f x) (x : sl p) :
    f x = 0 := by
  have swap (a b : Mat k) : f (pr (a*b)) = f (pr (b*a)) := by
    refine S.reach (fun y ↦ f (pr (y*b)) = f (pr (b*y))) (by rw [zero_mul,mul_zero])
      (fun y z hx hz ↦ by rw [add_mul,mul_add,map_add,map_add,map_add,map_add,hx,hz])
      (fun g d ↦ ?_) a
    rw [← h g (pr (b*(S.R g).val)),beat_pr S d]
    simp [mul_assoc]
  let half := (2:k)⁻¹
  have xx : x = pr ((half • x).val) := Subtype.ext (by
    rw [pr_val,sl_trace,zero_smul,sub_zero,Submodule.coe_smul_of_tower,
      smul_smul,show (2:k)*half = 1 from mul_inv_cancel₀ S.two,one_smul])
  rw [xx]
  generalize half • x = y
  let top : Mat k := !![1,0;0,0]
  let rt : Mat k := !![0,1;0,0]
  let D : Mat k := !![0,0;y.val 0 0,0]
  let e : Mat k := !![0,y.val 0 1;-y.val 1 0,0]
  have rel : y.val = (top*e-e*top)+(rt*D-D*rt) := by
    have m := sl_trace y
    rw [Matrix.trace_fin_two,add_comm,← eq_neg_iff_add_eq_zero] at m
    ext i j; fin_cases i <;> fin_cases j <;> simp [top,rt,D,e,m]
  rw [rel,map_add,map_add,map_sub,map_sub,map_sub,map_sub,swap top,swap rt,
    sub_self,sub_self,add_zero]

lemma string {g : G} (d : dm (S.R g) = 1) (x : sl p) (hx : S.beat g x = x) :
    (2*((S.R g).val.trace^2-4)) • x = flash (pr (S.R g).val) x • pr (S.R g).val := by
  let b := pr (S.R g).val
  have eg := S.beat_mul d x
  rw [hx] at eg
  have c : x.val * b.val = b.val * x.val := by
    rw [show b = pr (S.R g).val from rfl,pr_val]
    simp [mul_sub,sub_mul,eg]
  have e := congrArg (b.val * ·) (anti b x)
  have sq : b.val * b.val = ((S.R g).val.trace^2-4) • (1 : Mat k) := by
    rw [pr_sq,← dm_val,d,Units.val_one,mul_one]
  rw [c,mul_add,← mul_assoc,sq,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one] at e
  exact Subtype.ext (by rw [Submodule.coe_smul_of_tower,mul_smul,two_smul k]; exact e)

lemma detects {g : G} (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (f : sl p →+ k) (fix : ∀ x, f (S.beat g x) = f x)
    (nil : ∀ x, S.beat g x = x → f x = 0) : f = 0 := by
  let H : Subgroup G :=
    { carrier := {a | ∀ x, f (S.beat a x) = f x}
      one_mem' := fun x ↦ by rw [Dance.one]
      mul_mem' := fun {a b} ha hb x ↦ by rw [Dance.mul,ha,hb]
      inv_mem' := fun {a} ha x ↦ by rw [← ha (S.beat _ x),Dance.act_inv] }
  let Q := Subgroup.zpowers g
  have le : Q ≤ H := Subgroup.zpowers_le.mpr fix
  apply DFunLike.ext
  intro x
  let _ := Fintype.ofFinite Q
  have e := nil (S.beat.sweep Q x) (S.beat.sweep_fixed Q x _ (Subgroup.mem_zpowers _))
  rw [Dance.sweep_apply,map_sum,Finset.sum_congr rfl (fun a _ ↦ le a.2 x),
    Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,Nat.card_zpowers,
    nsmul_eq_mul] at e
  have nz : (orderOf g : k) ≠ 0 :=
    fun z ↦ p.2.coprime_iff_not_dvd.mp cop.symm ((ZMod.natCast_eq_zero_iff ..).mp z)
  exact (mul_eq_zero.mp e).resolve_left nz

lemma dim_probe {g : G} (d : dm (S.R g) = 1)
    (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (reg : (S.R g).val.trace^2 ≠ 4)
    (f : sl p →+ k) (fix : ∀ x, f (S.beat g x) = f x)
    (nil : f (pr (S.R g).val) = 0) : f = 0 := by
  refine S.detects cop f fix (fun x hx ↦ ?_)
  have e := congrArg f (S.string d x hx)
  rw [ZMod.map_smul f (_ : k),ZMod.map_smul f (_ : k),nil,smul_zero] at e
  exact (smul_eq_zero.mp e).resolve_left (mul_ne_zero S.two (sub_ne_zero.mpr reg))

lemma repeated {g : G} (d : dm (S.R g) = 1)
    (cop : Nat.Coprime (orderOf g) p) [Finite G]
    (bad : (S.R g).val.trace^2 = 4) : pr (S.R g).val = 0 := by
  by_contra ne
  refine ne (S.flash_inj ?_)
  rw [map_zero]
  apply S.detects cop
  · intro x
    have e := S.flash_map g (pr (S.R g).val) x
    have p := S.pr_fixed d
    rw [beat_do,d,Units.val_one,one_smul] at p
    rwa [p,d,Units.val_one,one_mul] at e
  · intro x hx
    have e := S.string d x hx
    rw [bad,sub_self,mul_zero,zero_smul] at e
    exact (smul_eq_zero.mp e.symm).resolve_right ne

def hi (p : Nat.Primes) : sl p := ⟨!![0,1;0,0],(mem_sl _).mpr (by simp [Matrix.trace_fin_two])⟩
def lo (p : Nat.Primes) : sl p := ⟨!![0,0;1,0],(mem_sl _).mpr (by simp [Matrix.trace_fin_two])⟩

lemma days_probe {g : G} (day : (S.R g).val = !![1,0;0,-1])
    (f : sl p →+ k) (fix : ∀ x, f (S.beat g x) = f x)
    (hh : f (hi p) = 0) (hl : f (lo p) = 0) : f = 0 := by
  have iv : (S.R g)⁻¹ = S.R g :=
    inv_eq_of_mul_eq_one_left (Units.ext (by simp [day,Matrix.one_fin_two]))
  apply DFunLike.ext
  intro x
  have rel : x + S.beat g x =
      (2*x.val 0 1) • hi p + (2*x.val 1 0) • lo p := by
    apply Subtype.ext
    rw [beat_do]
    ext i j
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, slAdj_val,
      Matrix.add_apply,Matrix.smul_apply,Matrix.mul_apply,Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [hi,lo,dm_val,day,iv,Matrix.det_fin_two,two_mul]
  have e := congrArg f rel
  rw [map_add,fix,← two_mul,map_add,ZMod.map_smul f (_ : k),
    ZMod.map_smul f (_ : k),hh,hl,smul_zero,smul_zero,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left S.two
