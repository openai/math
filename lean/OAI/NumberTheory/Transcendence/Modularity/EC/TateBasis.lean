module

public import OAI.NumberTheory.Transcendence.Modularity.EC.Tate
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Bases of Tate modules and bases on torsion. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.TateModule

open Function Module PadicInt

variable {G : Type*} [AddCommGroup G] {p : ℕ} [Fact p.Prime] {ι : Type*}

lemma red_eq_zero_iff (x : TateModule G p) (n : ℕ) :
    red n x = 0 ↔ ∃ y, x = (p : ℤ_[p]) ^ n • y := by
  simpa only [← Subtype.coe_inj,red_val,ZeroMemClass.coe_zero,← Nat.cast_pow,
    Nat.cast_smul_eq_nsmul] using ev_eq_zero_iff x n


lemma p_injective : Injective ((p : ℤ_[p]) • · : TateModule G p → _) := by
  simpa only [Nat.cast_smul_eq_nsmul] using show Injective (p • · : TateModule G p → _) from
    fun x y he => ext fun n => by simpa only [eval_apply,nsmul_ev,step] using congrArg (eval (n+1)) he

lemma cast_zero_iff (x : ℤ_[p]) (n : ℕ) : toZModPow n x = 0 ↔ (p : ℤ_[p]) ^ n ∣ x := by
  rw [← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]

lemma red_sum_smul (n : ℕ) (s : Finset ι) (c : ι → ℤ_[p]) (b : ι → TateModule G p) :
    red n (∑ i ∈ s, c i • b i) = ∑ i ∈ s, toZModPow n (c i) • red n (b i) := by
  rw [map_sum]; simp_rw [red_smul]

lemma red_dvd_of_le {m n : ℕ} (h : m ≤ n) {x : TateModule G p} (hxn : red n x = 0) :
    red m x = 0 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y,rfl⟩ := (red_eq_zero_iff _ _).mp hxn
  exact (red_eq_zero_iff _ _).mpr ⟨_ , by rw [pow_add,mul_smul]⟩

variable [Fintype ι]

lemma coeff_dvd (b : ι → TateModule G p)
    (hb : LinearIndependent (ZMod (p^1)) (fun i => red 1 (b i)))
    (n : ℕ) (c : ι → ℤ_[p]) (hc : red n (∑ i, c i • b i) = 0) (i) :
    (p : ℤ_[p]) ^ n ∣ c i := by
  induction n generalizing c with
  | zero => simp
  | succ n ih =>
    have hr := red_dvd_of_le (Nat.succ_pos n) hc
    rw [red_sum_smul] at hr
    have hd (j) : (p : ℤ_[p]) ∣ c j := by
      simpa only [cast_zero_iff,pow_one] using Fintype.linearIndependent_iff.mp hb _ hr j
    choose a ha using hd
    obtain ⟨y,hy⟩ := (red_eq_zero_iff _ _).mp hc
    rw [ha,pow_succ']
    refine mul_dvd_mul_left _ (ih a ((red_eq_zero_iff _ _).mpr ⟨y,p_injective ?_⟩))
    simpa only [ha,pow_succ',mul_smul, Finset.smul_sum] using hy


lemma independent_of_red (b : ι → TateModule G p)
    (hb : LinearIndependent (ZMod (p^1)) (fun i => red 1 (b i))) :
    LinearIndependent ℤ_[p] b :=
  Fintype.linearIndependent_iff.mpr fun c hc i =>
    ext_of_toZModPow.mp fun n => by
      rw [map_zero,cast_zero_iff]
      exact coeff_dvd b hb n c (by rw [hc,map_zero]) i

lemma cast_surjective (n : ℕ) :
    Surjective (toZModPow n (p := p)) :=
  fun x => ⟨x.val, by simp⟩

section Lift

variable (a : Basis ι (ZMod (p^1)) (torsion G (p^1)))
    (b : ι → TateModule G p) (h : ∀ i, red 1 (b i) = a i)
include h

lemma approx_one (x : TateModule G p) :
    ∃ c : ι → ℤ_[p], red 1 (∑ i, c i • b i) = red 1 x := by
  choose c hc using fun i => cast_surjective 1 (a.repr (red 1 x) i)
  exact ⟨c, by simp only [red_sum_smul,hc,h,a.sum_repr]⟩

lemma approx (x : TateModule G p) (n : ℕ) :
    ∃ c : ι → ℤ_[p], red n (∑ i, c i • b i) = red n x := by
  induction n with
  | zero => exact ⟨0,Subtype.ext (by rw [red_val,red_val,ev_zero,ev_zero])⟩
  | succ n ih =>
    obtain ⟨c,hc⟩ := ih
    rw [← sub_eq_zero,← map_sub,red_eq_zero_iff] at hc
    obtain ⟨y,hy⟩ := hc
    obtain ⟨d,hd⟩ := approx_one a b h y
    rw [eq_comm,← sub_eq_zero,← map_sub,red_eq_zero_iff,pow_one] at hd
    obtain ⟨z,hz⟩ := hd
    refine ⟨fun i => c i - p ^ n * d i, ?_⟩
    rw [← sub_eq_zero,← map_sub,red_eq_zero_iff]
    refine ⟨z,?_⟩
    simp_rw [sub_smul,mul_smul]
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum,sub_right_comm,hy,
      ← smul_sub,hz,pow_succ,mul_smul]

lemma span (x : TateModule G p) : ∃ c : ι → ℤ_[p], ∑ i, c i • b i = x := by
  choose c hc using approx a b h x
  have hi : LinearIndependent (ZMod (p^1)) (fun i => red 1 (b i)) := by
    simp only [h]
    exact a.linearIndependent
  have comp (i : ι) {m n : ℕ} (le : m ≤ n) : (p : ℤ_[p]) ^ m ∣ c m i - c n i := by
    refine coeff_dvd b hi m (fun j => c m j - c n j) ?_ i
    simp only [sub_smul,Finset.sum_sub_distrib]
    rw [map_sub,hc,← map_sub]
    exact red_dvd_of_le le (by rw [map_sub,hc,sub_self])
  have pre (i : ι) := IsPrecomplete.prec (f := fun n => c n i) (inferInstance : IsPrecomplete (IsLocalRing.maximalIdeal ℤ_[p]) ℤ_[p])
  simp only [maximalIdeal_eq_span_p, Ideal.span_singleton_pow, SModEq.sub_mem,
    smul_eq_mul, Ideal.mul_top, Ideal.mem_span_singleton] at pre

  choose d hd using fun i => pre i (comp i)
  refine ⟨d,ext_red (fun n => ?_)⟩
  rw [← hc,red_sum_smul,red_sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_eq_zero, ← sub_smul, ← map_sub, (cast_zero_iff _ _).mpr
    (dvd_sub_comm.mp (hd i n)), zero_smul]

lemma lift : ∃ e : Basis ι ℤ_[p] (TateModule G p), ∀ i, e i = b i := by
  have hi : LinearIndependent (ZMod (p^1)) (fun i => red 1 (b i)) := by
    simp only [h]
    exact a.linearIndependent
  refine ⟨Basis.mk (independent_of_red b hi) (fun x _ => ?_), by simp⟩
  obtain ⟨c,rfl⟩ := span a b h x
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Set.mem_range_self _)))

end Lift

lemma nonempty_basis (hp : Surjective (fun z : G => p • z))
    (h : Nonempty (Basis ι (ZMod p) (torsion G p))) :
    Nonempty (Basis ι ℤ_[p] (TateModule G p)) := by
  obtain ⟨a⟩ : Nonempty (Basis ι (ZMod (p^1)) (torsion G (p^1))) := by rw [pow_one]; exact h
  choose b hb using fun i => red_surjective hp 1 (a i)
  exact (lift a b hb).nonempty

lemma nonempty_basis_of_card (hp : Surjective (fun z : G => p • z))
    (hc : Nat.card (torsion G p) = p ^ Fintype.card ι) :
    Nonempty (Basis ι ℤ_[p] (TateModule G p)) := by
  apply nonempty_basis hp
  have hpp := (Fact.out : p.Prime).one_lt
  have hfin : _root_.Finite (torsion G p) := Nat.finite_of_card_ne_zero
    (hc.symm ▸ pow_ne_zero _ (by omega))

  let := Fintype.ofFinite (torsion G p)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod p), ZMod.card] at hc
  exact ⟨(finBasisOfFinrankEq _ _ ((pow_right_strictMono₀ hpp).injective hc)).reindex
    (Fintype.equivFin ι).symm⟩

variable (b : Basis ι ℤ_[p] (TateModule G p))

omit [Fintype ι] in
lemma cast_repr_zero_of_red_eq_zero (x : TateModule G p) (n)
    (h : red n x = 0) (i) : toZModPow n (b.repr x i) = 0 := by
  obtain ⟨y,rfl⟩ := (red_eq_zero_iff x n).mp h
  rw [cast_zero_iff,map_smul,Finsupp.smul_apply,smul_eq_mul]
  exact dvd_mul_right ..

lemma independent_red (n) :
    LinearIndependent (ZMod (p^n)) (fun i => red n (b i)) := by
  refine Fintype.linearIndependent_iff.mpr (fun c hc i => ?_)
  choose d hd using fun j => cast_surjective n (c j)
  have := cast_repr_zero_of_red_eq_zero b (∑ j, d j • b j) n
    (by simp only [red_sum_smul,hd,hc]) i
  rwa [b.repr_sum_self,hd] at this

variable (hp : Surjective (fun z : G => p • z))

include hp in
lemma span_red (n) :
    ⊤ ≤ Submodule.span (ZMod (p^n)) (Set.range fun i => red n (b i)) := by
  intro x _
  obtain ⟨y,rfl⟩ := red_surjective hp n x
  rw [← b.sum_repr y,red_sum_smul]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i,rfl⟩))


def redBasis (n) : Basis ι (ZMod (p^n)) (torsion G (p^n)) :=
  Basis.mk (independent_red b n) (span_red b hp n)

@[simp] lemma redBasis_apply (n) (i) :
    redBasis b hp n i = red n (b i) := by simp [redBasis]

lemma redBasis_repr (n) (x) (i) :
    (redBasis b hp n).repr (red n x) i = toZModPow n (b.repr x i) := by
  conv_lhs => rw [← b.sum_repr x, red_sum_smul]; simp only [← redBasis_apply b hp]
  exact congrFun ((redBasis b hp n).repr_sum_self _) _

lemma ev_eq_iff (x y) (n) :
    x.ev n = y.ev n ↔
      ∀ i, toZModPow n (b.repr x i) = toZModPow n (b.repr y i) := by
  constructor
  · intro h i
    rw [← sub_eq_zero, ← map_sub, ← Finsupp.sub_apply, ← map_sub]
    exact cast_repr_zero_of_red_eq_zero b (x-y) n
      (Subtype.ext (by rw [red_val,sub_ev,h,sub_self]; rfl)) i
  · intro h
    change (red n x : G) = (red n y : G)
    apply congrArg
    rw [← b.sum_repr x, ← b.sum_repr y, red_sum_smul, red_sum_smul]
    simp only [h]

variable {H : Type*} [AddCommGroup H] {κ : Type*} [Fintype κ] (d : Basis κ ℤ_[p] (TateModule H p))
    (hq : Surjective (fun z : H => p • z))


lemma toMatrix_redBasis [DecidableEq ι] (n) (f : G →+ H) :
    LinearMap.toMatrix (redBasis b hp n) (redBasis d hq n) (torMap _ f) =
      (LinearMap.toMatrix b d (induced p f)).map (toZModPow n) := by
  ext i j
  rw [LinearMap.toMatrix_apply,redBasis_apply, ← red_induced,
    redBasis_repr,Matrix.map_apply, LinearMap.toMatrix_apply]

end OAI.NumberTheory.Transcendence.Modularity.TateModule
