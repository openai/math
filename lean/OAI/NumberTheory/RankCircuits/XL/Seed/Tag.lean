module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Salute
public import OAI.NumberTheory.RankCircuits.XL.Seed.Hum
import OAI.NumberTheory.RankCircuits.XL.North.Current

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Topology Filter
open scoped ComplexOrder ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

lemma norm_QB (x : K) :
    algebraMap ℚ QB (Algebra.norm ℚ x) = ∏ a : Emb K, a x := by
  rw [Algebra.norm_eq_prod_embeddings]
  exact (Fintype.prod_equiv Emb.alg _ _ (fun _ ↦ rfl)).symm

lemma norm_nn [IsTotallyComplex K] (x : K) : 0 ≤ Algebra.norm ℚ x := by
  let c : Equiv.Perm (Emb K) := MulAction.toPerm conjInf
  have cc (a) : c (c a) = a := by
    change conjInf • conjInf • a = a
    rw [← mul_smul, ← pow_two, conjInf_sq,one_smul]
  let i := Fintype.equivFin (Emb K)
  let f (a : Emb K) := if i (c a) < i a then arch (a x) else 1
  have pair (a) : f a * conj (f (c a)) = arch (a x) := by
    have ne : c a ≠ a := dark.mp ‹_› a
    rcases lt_or_gt_of_ne (i.injective.ne ne) with e|e
    · simp [f,e,cc,not_lt.mpr e.le]
    · have mirror : arch (c a x) = (starRingEnd ℂ) (arch (a x)) := arch_conjInf _
      simp [f,e,cc,not_lt.mpr e.le,mirror]
  have : 0 ≤ arch (algebraMap ℚ QB (Algebra.norm ℚ x)) := by
    rw [norm_QB,map_prod]
    simp_rw [← pair]
    rw [Finset.prod_mul_distrib, ← map_prod, Equiv.prod_comp c f, Complex.mul_conj]
    exact ⟨Complex.normSq_nonneg _,rfl⟩
  simpa using this.1

variable {S : Finset Nat.Primes}

lemma Soft.prod_near {L : Type} [Field L] {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    {ι} (s : Finset ι) (f : ι → L) (h : ∀ i, Soft S r (f i - 1)) :
    Soft S r ((∏ i ∈ s, f i)-1) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,sub_self]; exact .zero hr
  | @insert i s e ih =>
    rw [Finset.prod_insert e, show ∀ a b : L, a*b-1=(a-1)+(b-1)*a from fun _ _ ↦ by ring]
    exact (h i).add (ih.mul' ((h i).calm hr').soft)

lemma Soft.norm_near {x : K} {r : ℝ} (h : Soft S r (x-1)) (hr : 0 ≤ r) (hr' : r < 1) :
    Soft S r (Algebra.norm ℚ x - 1) := by
  have lift : Soft S r (algebraMap ℚ QB (Algebra.norm ℚ x - 1)) := by
    rw [map_sub,map_one,norm_QB]
    exact prod_near hr hr' _ _ (fun i ↦ by simpa using h.map i.hom)
  intro p hp a
  rw [show a = (algebraMap ℚ QB : Emb ℚ) from Subsingleton.elim (α := ℚ →+* QB) ..]
  exact lift hp (RingHom.id _)

structure Tag where
  n : ℕ+
  key : Additive (ZMod n)ˣ →+ Phase

namespace Tag
variable (t : Tag)

def bad := locked t.n
def say (g : GQ) := t.key (.ofMul (salute t.n g))

lemma say_one : t.say 1 = 0 := by simp [say]
lemma say_mul (g h : GQ) : t.say (g*h) = t.say g + t.say h := by simp [say]
lemma say_inv (g : GQ) : t.say g⁻¹ = -t.say g := by simp [say]

def hum (K : Type) [Field K] : Hum K where
  val _ := t.say
  mul _ _ := say_mul ..
  move _ _ _ := by rw [say_mul, say_mul, say_inv]; abel
  quiet _ := by
    filter_upwards [(continuous_salute t.n).continuousAt.eventually
      (show ∀ᶠ x in 𝓝 (salute t.n 1), x = 1 by simp)] with g e _
    simp [say,e]

omit [NumberField K] in
lemma pure {p} (g : Glassy K p) (hp : p ∉ t.bad) : (t.hum K).Pure p := by
  intro x hx a
  refine ⟨g x hx a,?_⟩
  change t.say _ = 0
  simp [say,salute_inertia _ hp hx]

lemma ping (v : V K) (g : Glassy K v.p) :
    (t.hum K).ping v = t.say (fr v.p ^ v.f) := by
  rw [Hum.ping,ite_eq_left g]; rfl

/-- Divisors realize simultaneous abelian Frobenius data. -/
lemma calls (g : ClearSky K S) {J : D K} (hj : Away (over K S) J) :
    ∃ x : GQ, (∀ p ∈ S, ((cycl p x : ℤ_[p]) : ℚ_[p]) = J.norm) ∧
      (t.hum K).tint J = t.say x := by
  apply D.span_ind J
  · exact ⟨1,by simp,by simp [say_one]⟩
  · rintro I J ⟨x,e,a⟩ ⟨y,f,b⟩
    exact ⟨x*y,fun p hp ↦ by simp [D.norm_add,e p hp,f p hp],by rw [map_add,a,b,say_mul]⟩
  · rintro I ⟨x,e,a⟩
    refine ⟨x⁻¹,fun p hp ↦ ?_,by rw [map_neg,a,say_inv]⟩
    rw [map_inv,D.norm_neg,Rat.cast_inv, ← e p hp]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← PadicInt.coe_mul, Units.inv_mul, PadicInt.coe_one]
  · intro v hv
    have fresh : v.p ∉ S := mt mem_over.mpr (hj.notMem hv)
    refine ⟨_,fun p hp ↦ ?_, (t.hum K).atom v |>.trans (t.ping v (g _ fresh))⟩
    rw [map_pow,Units.val_pow_eq_pow_val,fr,cycl_frob (ne_of_mem_of_not_mem hp fresh),D.norm_atom]
    simp [v.q_eq]

lemma smooth [IsTotallyComplex K] (g : ClearSky K S) (le : t.bad ⊆ S) :
    Smooth (over K S) (t.hum K).tint := by
  obtain ⟨r,pos,s⟩ := salute_ball t.n
  let d := min r (1/2)
  have pd : 0 < d := lt_min pos (by norm_num)
  have d1 : d < 1 := (min_le_right ..).trans_lt (by norm_num)
  obtain ⟨n,h⟩ := soft_of_near K S pd
  refine ⟨n,fun x hx ↦ ?_⟩
  obtain ⟨y,e,a⟩ := t.calls g (J := divisor x.val) (by simpa using hx.away)
  rw [a]
  have f := s y 1 (fun p hp ↦ by
    have b := Soft.rat.mp ((h _ hx).norm_near pd.le d1) p (le hp)
    have z := e p (le hp)
    rw [D.norm_divisor x,abs_of_nonneg (norm_nn _)] at z
    change ‖(((cycl p y : ℤ_[p]) - (↑(1:ℤ))) : ℤ_[p])‖ ≤ _
    rw [Int.cast_one,PadicInt.norm_def,PadicInt.coe_sub,z]
    simpa using b.trans (min_le_left ..))
  have : salute t.n y = 1 := Units.ext (by simpa using f)
  simp [say,this]

end Tag
