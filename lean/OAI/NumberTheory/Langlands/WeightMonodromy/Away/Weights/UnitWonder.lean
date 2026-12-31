module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.NumberInput
public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Rational
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.StableRoots

/-!
# A balanced tensor-power eigenvalue at special primes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

open scoped Classical

private lemma prod_bound {s : Multiset (AlgClosure ℚ)} {r : ℝ}
    (h : ∀ x ∈ s, HasAllNorm x r ∧ IsIntegral ℤ x) :
    HasAllNorm s.prod (r ^ s.card) ∧ IsIntegral ℤ s.prod := by
  induction s using Multiset.induction with
  | empty => simpa using (show HasAllNorm _ _ ∧ _ from ⟨hasAllNorm_one, isIntegral_one⟩)
  | cons x s ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h
    rw [Multiset.prod_cons, Multiset.card_cons, pow_succ']
    exact ⟨h.1.1.mul (ih h.2).1, h.1.2.mul (ih h.2).2⟩

def Combo (X : FRep (QpBar p) (AbsGal ℚ)) (f : Fraction β) (v : FinPlace ℚ)
    (y : QpBar p) : Prop :=
  ∃ s : Multiset (QpBar p), y ∈ s ∧ (∀ x ∈ s, x ∈ X.aFrobRoots v) ∧
    s.card = f.d ∧ s.prod = v.q ^ f.n

lemma gather (num : NumberInput) (att : Attainment)
    (h : Extremal X ι E β) (hb : 0 < β) :
    ∃ (f : Fraction β) (U : Set (AbsGal ℚ)), IsOpen U ∧ U.Nonempty ∧
      ∀ᶠ v : FinPlace ℚ in cofinite, ∀ g, g * v.aFrob * g⁻¹ ∈ U →
        ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ)^β) → Combo X f v x := by

  let := h.normal
  let := h.finite
  obtain ⟨m,hm,U,ho,hn,unit⟩ := (num E).2
  obtain ⟨f⟩ := rational att h hb
  let D := X.dim.factorial
  refine ⟨⟨m * (D * f.d), m * (D * f.n), Nat.mul_pos hm (Nat.mul_pos X.dim.factorial_pos f.pos),
    by push_cast; rw [← f.eq]; ring⟩, U,ho,hn,?_⟩
  filter_upwards [h.good] with v hv g hg x hx pure
  obtain ⟨s,hs,eq⟩ := h.stable hv
  let r := (v.q : ℝ) ^ β
  let t := s.filter fun x => HasAllNorm x r
  rw [← eq] at hx
  obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hx
  have atT : a ∈ t := Multiset.mem_filter.mpr ⟨ha,(hasAllNorm_map_iff ι).mp pure⟩
  have tle : t.card ≤ X.dim := calc
    _ ≤ s.card := Multiset.card_le_card (Multiset.filter_le ..)
    _ = _ := by simpa [FRep.aFrobRoots] using congrArg Multiset.card eq
  obtain ⟨e,he⟩ : t.card ∣ D := Nat.dvd_factorial (Multiset.card_pos_iff_exists_mem.mpr ⟨a,atT⟩) tle
  let u := (e * f.d) • t
  have card : u.card = D * f.d := by rw [he, Multiset.card_nsmul]; ring
  have pE : u.prod ∈ E := by
    rw [Multiset.prod_nsmul]
    exact pow_mem (hs.pure r).prod _

  have mem x (hx : x ∈ u) : ι x ∈ X.aFrobRoots v ∧ HasAllNorm x r := by
    have : x ∈ t := Multiset.mem_of_mem_nsmul hx
    obtain ⟨xs,p⟩ := Multiset.mem_filter.mp this
    rw [← eq]
    exact ⟨Multiset.mem_map.mpr ⟨_,xs,rfl⟩,p⟩
  have bound := prod_bound (s := u) (r := r) (fun x hx =>
    ⟨(mem x hx).2, (integral_image ι _).mp (h.integral v hv _ (mem x hx).1)⟩)
  have pos : 0 < (v.q : ℝ) := by exact_mod_cast v.q_pos
  rw [card, pow_mul' r, f.clear pos.le, ← pow_mul'] at bound
  let y := (v.q : AlgClosure ℚ) ^ (D * f.n)
  have yn : y ≠ 0 := pow_ne_zero _ (by exact_mod_cast v.q_pos.ne')
  have hor : (u.prod / y) ^ m = 1 := by
    refine unit v g hg _ (E.div_mem pE (pow_mem (E.natCast_mem _) _)) ?_ ⟨D * f.n,?_⟩
    · rw [div_eq_mul_inv]
      simpa only [mul_inv_cancel₀ (pow_ne_zero _ pos.ne')] using bound.1.mul ((hasAllNorm_natCast v.q).pow (D * f.n)).inv
    · simpa only [show (v.q : AlgClosure ℚ) ^ (D * f.n) = y from rfl, div_mul_cancel₀ _ yn] using bound.2
  rw [div_pow, div_eq_one_iff_eq (pow_ne_zero _ yn)] at hor

  refine ⟨(m • u).map ι, ?_, ?_, ?_, ?_⟩
  · have posE : 0 < e := Nat.pos_of_ne_zero (fun h => X.dim.factorial_pos.ne' (by
      change D = 0
      rw [he,h,mul_zero]))
    apply Multiset.mem_map.mpr
    refine ⟨_,?_,rfl⟩
    simp [u,Multiset.mem_nsmul,hm.ne',posE.ne',f.pos.ne',atT]
  · intro x hx'
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hx'
    exact (mem x (Multiset.mem_of_mem_nsmul hx)).1
  · rw [Multiset.card_map, Multiset.card_nsmul, card]
  · rw [← map_multiset_prod, Multiset.prod_nsmul, hor]
    simp [y, pow_mul']

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
