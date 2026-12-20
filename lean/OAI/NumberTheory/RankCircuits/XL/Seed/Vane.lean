module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Spy
public import OAI.NumberTheory.RankCircuits.XL.Seed.Fan

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open scoped Classical

open Gal Function
open scoped Matrix

variable {p : Nat.Primes} {G : Type} [Group G]
local notation "k" => ZMod p

namespace Spy

def rob : kˣ →* Gl p :=
  Units.map (algebraMap k (Mat k)).toMonoidHom

lemma rob_val (u : kˣ) : (rob u).val = u.val • (1 : Mat k) :=
  Algebra.algebraMap_eq_smul_one _

lemma rob_comm (u : kˣ) (x : Gl p) : Commute (rob u) x :=
  Units.ext (Algebra.commutes _ _)

def sw : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0,1;1,0] (by simp [Matrix.det_fin_two])

lemma sw_val : (sw : Gl p).val = !![0,1;1,0] := rfl

lemma sw_inv : (sw : Gl p)⁻¹ = sw := inv_eq_of_mul_eq_one_left (Units.ext
  (by simp [sw_val,Matrix.one_fin_two]))

def band (u : kˣ) : Gl p :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;0,u.val] (by simp [Matrix.det_fin_two])

lemma band_val (u : kˣ) : (band u).val = !![1,0;0,u.val] := rfl

def drum : kˣ →* Gl p where
  toFun := band
  map_one' := Units.ext (by simp [band_val,Matrix.one_fin_two])
  map_mul' u v := Units.ext (by simp [band_val])

lemma drum_mul (u : kˣ) (x : k) :
    (drum u)⁻¹ * up x * drum u = up (x * u.val) := by
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  change _ * band u = band u * _
  exact Units.ext (by simp [band_val,up_val])

namespace Broad
variable (F : Broad p G)

def pupil : Eye p G where
  z := F.lift (rob F.pair)
  central g := F.mono (by rw [map_mul,map_mul,F.peek]; exact rob_comm ..)
  order := by rw [← map_pow,← map_pow,F.pair_four,map_one,map_one]
  cop := F.cop

def sky : Subgroup G where
  carrier := {g | (F.R g).val 1 0 = 0}
  one_mem' := by rw [Set.mem_ofPred,map_one]; rfl
  mul_mem' := fun {g h} (x : _ = _) (y : _ = _) ↦ by
    rw [Set.mem_ofPred,map_mul,Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,x,y]
    simp
  inv_mem' := fun {g} (x : _ = _) ↦ by
    rw [Set.mem_ofPred,map_inv]
    have eq : ((F.R g).val * ((F.R g)⁻¹).val) 1 0 = 0 := by rw [Units.mul_inv]; rfl
    rw [Matrix.mul_apply,Fin.sum_univ_two,x,zero_mul,zero_add] at eq
    exact (mul_eq_zero.mp eq).resolve_left (south_ne x).2

def wing := (F.lift.comp (us p)).range

lemma wing_mem (x : k) : F.lift (up x) ∈ F.wing := ⟨Multiplicative.ofAdd x,rfl⟩

lemma wing_pre {g : G} (h : g ∈ F.wing) : ∃ x, F.lift (up x) = g := by
  obtain ⟨x,hx⟩ := h; exact ⟨x.toAdd,hx⟩

def drumG := F.lift.comp drum

lemma sky_gen (H : Subgroup G) (q : F.wing ≤ H) (t : ∀ u, F.drumG u ∈ H)
    (z : F.pupil.z ∈ H) : F.sky ≤ H := by
  intro g (hg : _ = _)
  let a := Units.mk0 _ (south_ne hg).1
  let d := Units.mk0 _ (south_ne hg).2
  let x := (F.R g).val 0 1 / a.val
  have hz : F.lift (rob a) ∈ H := by
    obtain ⟨n,e⟩ := F.pair_gen a
    rw [← e,map_pow,map_pow]
    exact pow_mem z _
  have eq : g = F.lift (rob a) * F.drumG (d/a) * F.lift (up x) := by
    apply F.mono
    rw [map_mul,map_mul,F.peek,F.peek,drumG,MonoidHom.comp_apply,F.peek]
    apply Units.ext
    change (F.R g).val = (rob a).val * (band (d/a)).val * (up x).val
    rw [rob_val,smul_mul_assoc,smul_mul_assoc,one_mul,band_val,up_val]
    ext i j; fin_cases i <;> fin_cases j
    · simp [a]
    · simpa [x] using (mul_div_cancel₀ ((F.R g).val 0 1) a.ne_zero).symm
    · simp [hg]
    · simpa [d] using (mul_div_cancel₀ d.val a.ne_zero).symm
  exact eq.symm ▸ H.mul_mem (H.mul_mem hz (t _)) (q (F.wing_mem x))

def branch (x : k) : F.wing := ⟨_,F.wing_mem x⟩

lemma branch_surj : Surjective F.branch := by
  intro q
  obtain ⟨x,hx⟩ := F.wing_pre q.2
  exact ⟨_,Subtype.ext hx⟩

lemma cells (g : G) :
    ∃! j : Option F.wing, (fanStep (F.lift sw) j)⁻¹ * g ∈ F.sky := by
  let P (j : Option F.wing) := (fanStep (F.lift sw) j)⁻¹ * g ∈ F.sky
  let a := (F.R g).val 0 0
  let c := (F.R g).val 1 0
  have no : P none ↔ c = 0 := by
    rw [show P none = (1⁻¹ * g ∈ F.sky) from rfl,inv_one,one_mul]
    rfl
  have yes (x) : P (some (F.branch x)) ↔ x*c = a := by
    change (F.R ((F.lift (up x) * F.lift sw)⁻¹ * g)).val 1 0 = 0 ↔ _
    have iv : (up x)⁻¹ = up (-x) :=
      inv_eq_of_mul_eq_one_left (by rw [← up_add,neg_add_cancel,up_zero])
    rw [map_mul,map_inv,map_mul,F.peek,F.peek,mul_inv_rev,iv,sw_inv,
      Units.val_mul,Matrix.mul_apply,Fin.sum_univ_two,Units.val_mul,sw_val,up_val]
    simp [a,c,← sub_eq_add_neg,sub_eq_zero]
    exact eq_comm
  change ∃! j, P j
  by_cases z : c = 0
  · refine ⟨none,no.mpr z,?_⟩
    rintro (_ | q) h
    · rfl
    · obtain ⟨x,rfl⟩ := F.branch_surj q
      have e := (yes x).mp h
      rw [z,mul_zero] at e
      exact ((south_ne z).1 e.symm).elim
  · refine ⟨some (F.branch (a/c)),(yes _).mpr (div_mul_cancel₀ _ z),?_⟩
    rintro (_ | q) h
    · exact (z (no.mp h)).elim
    · obtain ⟨x,rfl⟩ := F.branch_surj q
      rw [(eq_div_iff z).mpr ((yes x).mp h)]

lemma swap_up (u) (x) :
    (F.drumG u)⁻¹ * F.lift (up x) * F.drumG u = F.lift (up (x * u.val)) := by
  rw [drumG,MonoidHom.comp_apply,← map_inv,← map_mul,← map_mul,drum_mul]

lemma branch_inj : Injective F.branch :=
  fun _ _ e ↦ up_inj (F.inj (congrArg Subtype.val e))

def fan : Fan p G where
  eye := F.pupil
  Q := F.wing
  ord := by
    rw [← Nat.card_congr (Equiv.ofBijective _ ⟨F.branch_inj,F.branch_surj⟩),
        Nat.card_eq_fintype_card,ZMod.card]
  t := F.drumG
  norm u g h := by
    obtain ⟨x,rfl⟩ := F.wing_pre h; rw [F.swap_up]; exact F.wing_mem _
  q := F.branch 1
  ne := by
    change F.lift (up 1) ≠ 1
    rw [← F.lift.map_one,← up_zero]
    exact F.inj.ne (up_inj.ne one_ne_zero)
  orbit g h ne := by
    obtain ⟨x,rfl⟩ := F.wing_pre h
    have x0 : x ≠ 0 := by rintro rfl; rw [up_zero,map_one] at ne; contradiction
    change ∃! u, _ * F.lift (up 1) * _ = _
    simp only [swap_up,one_mul,F.inj.eq_iff,up_inj.eq_iff]
    exact ⟨Units.mk0 x x0,rfl,fun _ h ↦ Units.ext h⟩
  B := F.sky
  tq := by
    intro g h; obtain ⟨x,rfl⟩ := F.wing_pre h
    change (F.R _).val 1 0 = _
    rw [F.peek]; rfl
  tt u := by
    change (F.R (F.lift _)).val 1 0 = _
    rw [F.peek]; rfl
  gen := F.sky_gen
  w := F.lift sw
  cell := F.cells
