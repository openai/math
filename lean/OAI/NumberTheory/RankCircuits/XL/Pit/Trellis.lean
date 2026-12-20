module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Sight
public import OAI.NumberTheory.RankCircuits.XL.Pit.Falls
public import OAI.NumberTheory.RankCircuits.XL.Pit.Lock

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Woven (T : Sheet p) : Prop where
  warp (g) : Tip 1 (T g)
  weft (h) : Tip (ω p) (fun g => T g h)

def flipSheet : Sheet p →ₗ[F p] Sheet p where
  toFun T g h := ω p g * T h g
  map_add' _ _ := funext₂ fun _ _ => mul_add ..
  map_smul' _ _ := funext₂ fun _ _ => mul_left_comm ..

lemma flip_val (T : Sheet p) (g h) : flipSheet T g h = ω p g * T h g := rfl

lemma flip_cup (B A : Line p) : flipSheet (cup B A) = cap A B := by
  funext g h
  rw [flip_val,cup_val,cap]
  ring

namespace Lock

private lemma expand {σ : G p →* F p} {q} (probe : Probes σ q)
    (x : Idx → Line p) (tip : ∀ i, Tip σ (x i))
    (val : ∀ i j, x i (q j) = if i = j then 1 else 0)
    {y : Line p} (hy : Tip σ y) (g) :
    ∑ i, y (q i) * x i g = y g := by
  have eq : ∑ i, y (q i) • x i = y := by
    apply sub_eq_zero.mp
    apply probe
    · exact (tips σ).sub_mem ((tips σ).sum_mem (fun i _ => (tips σ).smul_mem _ (tip i))) hy
    · intro j
      simp only [Pi.sub_apply,sub_eq_zero,Finset.sum_apply,Pi.smul_apply,val,smul_eq_mul,
        mul_ite,mul_one,mul_zero]
      rw [Fintype.sum_ite_eq']
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun eq g

variable (L : Lock p) {T : Sheet p}

lemma resolve (h : Woven T) :
    T = ∑ j, ∑ i, T (L.high i) (L.flat j) • cup (L.B i) (L.A j) := by
  funext g k
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,cup_val,
    ← mul_assoc, ← Finset.sum_mul]
  rw [← expand L.flat_ok L.A L.ah L.flat_val (h.warp g) k]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [expand L.high_ok L.B L.bh L.high_val (h.weft (L.flat j)) g]

lemma read (h : Woven T) :
    L.readout T = ∑ i, T (L.high i) (L.flat i) := by
  conv => lhs; rw [L.resolve h]
  simp only [map_sum,map_smul,L.orth,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Fintype.sum_ite_eq']

lemma read_flip (h : Woven T) :
    L.readout (flipSheet T) = -(∑ i, T (L.high i) (L.flat i)) := by
  conv => lhs; rw [L.resolve h]
  simp only [map_sum,map_smul,flip_cup,L.opposite,smul_eq_mul,mul_neg,mul_ite,mul_one,
    mul_zero,Finset.sum_neg_distrib,Fintype.sum_ite_eq']

section vert

variable {R : Type} [AddCommGroup R] [Module ℤ_[p] R] [TopologicalSpace R]

lemma see_two {U V : Submodule ℤ_[p] R} (s : Sight U V)
    {x : Idx → R} (hx : ∀ i, x i ∈ U) :
    s.see (∑ i, x i) = ∑ i, s.see (x i) := by
  rw [Fin.sum_univ_two,Fin.sum_univ_two,s.add (hx _) (hx _)]

variable [IsTopologicalAddGroup R] [ContinuousSMul ℤ_[p] R] [T2Space R]

/-- Readout kills χ-differences in a narrower band.
Subtract exact lifts to access it. -/
lemma kills_diff (U : Submodule ℤ_[p] R) {V W : Submodule ℤ_[p] R}
    (fg : U.FG) (span : ∀ x ∈ U, 𝔭 p • x ∈ V) (s : Sight V W)
    {y : G p → R} (cy : Continuous y) (hy : ∀ g, y g ∈ U)
    (pin : y (tau p) ∈ V)
    (law : ∀ g h, diff (χ p) y g h ∈ V) :
    L.readout (fun g h => s.see (diff (χ p) y g h)) = 0 := by
  choose b cb rb eb using fun i => (L.bh i).rise
  let z (g) := ∑ i, b i g • y (L.high i)
  have cz : Continuous z :=
    continuous_finsetSum _ (fun i _ => (cb i).smul continuous_const)
  have hz (g) : z g ∈ U := U.sum_mem (fun _ _ => U.smul_mem _ (hy _))
  have ez (g h) : diff (χ p) z g h = 0 := by
    rw [diff,sub_sub,sub_eq_zero]
    simp only [z,eb,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]
  have hsub (g) : (y-z) g ∈ V := by
    refine Sight.detect fg span (sub_mem (hy _) (hz _)) (fun t => ?_)
    rw [Pi.sub_apply,t.sub (hy _) (hz _), sub_eq_zero]
    have tt := t.tip (ω p) _ red_χ y cy hy law (fun _ => pin)
    refine (expand L.high_ok _ L.bh L.high_val tt g).symm.trans ?_
    unfold z
    rw [see_two t (fun i => U.smul_mem _ (hy _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [t.scale _ (hy _),show 𝔯 p (b i g) = _ from rb i g,mul_comm]
    rfl
  refine LinearMap.mem_ker.mp (L.kills ?_)
  refine ⟨s.see ∘ (y-z), s.cont.comp_continuous (cy.sub cz) hsub, ?_⟩
  funext g h
  rw [delta, ← sub_zero (diff _ _ _ _), ← ez g h, ← diff_sub,s.bend _ hsub]
  rfl

end vert
end Lock
end OAI.NumberTheory.RankCircuits.XL.Pit
