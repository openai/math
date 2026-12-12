module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LWDefs
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import OAI.NumberTheory.Transcendence.MumfordTate.J.LWJet
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Algebra.Polynomial.Basis

/-!
# Extracting the osculating system

Dual Wronskian construction for the LW certificate.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.J.LW

variable {K F ι : Type} [Field K] [Field F] [Algebra K F]

section Wronskian

variable (D : Derivation K F F) [Fintype ι]

def osum (v c : ι → F) (a b : ℕ) :=
  ∑ j, dn D a (v j) * dn D b (c j)

theorem osum_step (v c : ι → F) (a b : ℕ) :
    D (osum D v c a b) = osum D v c a (b+1) + osum D v c (a+1) b := by
  rw [osum, map_sum, osum, osum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Derivation.leibniz, dn_succ', dn_succ', smul_eq_mul, smul_eq_mul, mul_comm _ (D (dn D a _))]

theorem osum_mul (v c : ι → F) (a : ℕ) (y : F) :
    osum D v (fun j => y * c j) a 0 = y * osum D v c a 0 := by
  simp only [osum, dn_zero, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

variable {D}

/-- The Wronskian has full column rank: relations supported on S
are detected by the first #S rows. -/
theorem osum_inj (v : ι → F)
    (hl : ∀ c : ι → F, (∀ j, D (c j) = 0) → ∑ j, v j * c j = 0 → c = 0)
    (s : Finset ι) (c : ι → F)
    (hs : ∀ j ∉ s, c j = 0)
    (h : ∀ i < s.card, osum D v c i 0 = 0) : c = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty =>
    funext j
    exact hs j (by simp)
  | @insert j s hj ih =>
    rw [Finset.card_insert_of_notMem hj] at h
    by_cases he : c j = 0
    · apply ih c _ (fun i hi => h i (by omega))
      intro k hk
      by_cases e : k = j
      · exact e ▸ he
      · exact hs k (by simp [hk,e])
    let u (k : ι) := (c j)⁻¹ * c k
    have hu : u j = 1 := inv_mul_cancel₀ he
    have hv (a : ℕ) (ha : a < s.card + 1) : osum D v u a 0 = 0 := by
      rw [osum_mul, h a ha, mul_zero]
    have hd : (fun k => D (u k)) = 0 := by
      apply ih
      · intro k hk
        by_cases e : k = j
        · rw [e, hu, D.map_one_eq_zero]
        · rw [show u k = (c j)⁻¹ * c k from rfl, hs k (by simp [hk,e]), mul_zero, map_zero]
      · intro i hi
        change osum D v u i (0+1) = 0
        have := osum_step D v u i 0
        rw [hv i (by omega), map_zero, hv (i+1) (by omega), add_zero] at this
        exact this.symm
    have hu0 := hl u (congrFun hd) (hv 0 (by omega))
    rw [hu0, Pi.zero_apply] at hu
    exact (zero_ne_one hu).elim

theorem osum_surj (v : ι → F)
    (hl : ∀ c : ι → F, (∀ j, D (c j) = 0) → ∑ j, v j * c j = 0 → c = 0)
    {m : ℕ} (hm : Fintype.card ι = m+1) :
    ∃ c, ∀ a ≤ m, (osum D v c a 0 ≠ 0 ↔ a = m) := by
  let T : (ι → F) →ₗ[F] (Fin (m+1) → F) :=
    { toFun := fun c i => osum D v c i.val 0
      map_add' := by
        intro c c'
        funext i
        simp only [Pi.add_apply, osum, dn_zero, mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro y c
        funext i
        exact osum_mul D v c i y }
  have hi : Function.Injective T := by
    rw [injective_iff_map_eq_zero]
    intro c hc
    refine osum_inj v hl Finset.univ c (by simp) ?_
    rw [Finset.card_univ, hm]
    exact fun i hi => congrFun hc ⟨i,hi⟩
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [hm])).mp hi
  obtain ⟨c,hc⟩ := hs (fun i => if i.val = m then 1 else 0)
  exact ⟨c, fun a ha => by
    have he : osum D v c a 0 = _ := congrFun hc ⟨a,by omega⟩
    rw [he]
    simp⟩

theorem osum_transpose (v c : ι → F) {m : ℕ}
    (h : ∀ a ≤ m, (osum D v c a 0 ≠ 0 ↔ a = m))
    (b : ℕ) : ∀ a, a+b ≤ m → (osum D v c a b ≠ 0 ↔ a+b = m) := by
  induction b with
  | zero => exact h
  | succ b ih =>
    intro a ha
    have hz : osum D v c a b = 0 := not_not.mp (mt (ih a (by omega)).mp (by omega))
    have hs := osum_step D v c a b
    rw [hz, map_zero, eq_comm, add_eq_zero_iff_eq_neg] at hs
    rw [hs, neg_ne_zero, ih (a+1) (by omega), show a+1+b = a+(b+1) by omega]

end Wronskian

open IntermediateField MvPolynomial

variable {d k r m : ℕ}

theorem detect {β : Type} [Fintype β] (B : IntermediateField K F) (v : β → F)
    (hv : LinearIndependent B v)
    (c : β → F) (hc : ∀ j, c j ∈ B)
    (h : ∑ j, v j * c j = 0)
    (j : β) : c j = 0 := by
  have hs := Fintype.linearIndependent_iff.mp hv
    (fun j => ⟨_,hc j⟩) (by
      rw [← h]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _) j
  exact congrArg Subtype.val hs

theorem trans_pow (x : F) (hx : Transcendental K x) (k : ℕ) :
    LinearIndependent K (fun i : Fin k => x ^ i.val) := by
  have hi := ((Polynomial.basisMonomials K).linearIndependent.map'
    (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.mpr
      (transcendental_iff_injective.mp hx))).comp (Fin.val : Fin k → ℕ) Fin.val_injective
  simpa [Polynomial.coe_basisMonomials, Function.comp_def] using hi

variable (x : Var d → F)

theorem v_indep [CharZero F] (B : IntermediateField K F)
    (t : Fin d) (xt : x (some t) ∈ B)
    (hy : LinearIndependent B (fun j : Fin r => x none ^ j.val))
    (D : Derivation K F F) (hd : D (x (some t)) ≠ 0) (hB : ∀ z, D z = 0 → z ∈ B)
    (c : Rect k r → F) (hc : ∀ j, D (c j) = 0)
    (he : ∑ j, aeval x (vmon (K := K) t j) * c j = 0) :
    c = 0 := by
  let g (j : Fin r) := ∑ i : Fin k, x (some t) ^ i.val * c (i,j)
  have hg (j : Fin r) : g j ∈ B :=
    B.sum_mem (fun i _ => B.mul_mem (B.toSubalgebra.pow_mem xt i.val) (hB _ (hc _)))
  have hs : ∑ j : Fin r, x none ^ j.val * g j = 0 := by
    rw [← he, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show g j = ∑ i : Fin k, x (some t) ^ i.val * c (i,j) from rfl, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by
      rw [vmon, map_mul, map_pow, map_pow, aeval_X, aeval_X, ← mul_assoc,
        mul_comm (x none ^ j.val)]
  let L := adjoin K (Set.range c)
  have ht : Transcendental L (x (some t)) := by
    intro ha
    exact hd (FieldDerivation.deriv_zero_of_isAlgebraic_adjoin ha
      (by rintro _ ⟨j,rfl⟩; exact hc j))
  funext ⟨i,j⟩
  exact detect L _ (trans_pow _ ht k) (fun a => c (a,j))
    (fun _ => subset_adjoin _ _ ⟨_,rfl⟩) (detect B _ hy g hg hs j) i

/-- Simultaneously clear finitely many denominators. -/
theorem clear_all [Finite ι]
    (hx : adjoin K (Set.range x) = ⊤)
    (f : ι → F) :
    ∃ (b : Poly d K) (g : ι → Poly d K),
      aeval x b ≠ 0 ∧ ∀ j, aeval x (g j) = aeval x b * f j := by
  classical
  cases nonempty_fintype ι
  have h (j : ι) : ∃ b g : Poly d K, aeval x b ≠ 0 ∧ aeval x g = aeval x b * f j := by
    have hmem : f j ∈ adjoin K (Set.range x) := by rw [hx]; trivial
    obtain ⟨a,ha,b,hb,he⟩ := mem_adjoin_iff_div.mp hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨a,rfl⟩ := ha
    obtain ⟨b,rfl⟩ := hb
    change f j = aeval x a / aeval x b at he
    by_cases h0 : aeval x b = 0
    · rw [he,h0,div_zero]
      exact ⟨1,0,by simp,by simp⟩
    · exact ⟨b,a,h0,by rw [he, mul_comm, div_mul_cancel₀ _ h0]⟩
  choose b g hb hg using h
  refine ⟨∏ j, b j, fun j => (∏ i ∈ Finset.univ.erase j, b i) * g j, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hb j
  · intro j
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      map_mul, hg, map_mul, mul_assoc]

theorem eval_iter (D : Derivation K F F) (δ : Derivation K (Poly d K) (Poly d K))
    (h : ∀ i, aeval x (δ (X i)) = D (x i))
    (n : ℕ) (g : Poly d K) :
    aeval x (δ^[n] g) = dn D n (aeval x g) := by
  have hstep (p : Poly d K) : aeval x (δ p) = D (aeval x p) := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [show C a = algebraMap K (Poly d K) a from rfl, Derivation.map_algebraMap, map_zero,
        AlgHom.commutes, Derivation.map_algebraMap]
    | add p q hp hq =>
      rw [map_add,map_add,map_add,map_add,hp,hq]
    | mul_X p i hp =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, map_mul,
        h, hp, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', hstep, ih, dn_succ']

/-- Constructing the oscillator at the generic point.
Here x includes t,x,y; B the rational function field on the base.
In addition to the dual tuple, ensure that every polynomial relation, such as
the designated monic relation, holds along the vector field to all orders. -/
public theorem osculate [CharZero F] (hx : adjoin K (Set.range x) = ⊤)
    (B : IntermediateField K F)
    (t : Fin d) (xt : x (some t) ∈ B)
    (hy : LinearIndependent B (fun j : Fin r => x none ^ j.val))
    (D : Derivation K F F) (hd : ∀ i, D (x (some i)) = if i = t then 1 else 0)
    (hB : ∀ z, D z = 0 → z ∈ B)
    (hm : k*r = m+1) :
    ∃ (dt dy : Poly d K) (c : Rect k r → Poly d K),
      aeval x dt ≠ 0 ∧
      (∀ (g : Poly d K), aeval x g = 0 → ∀ i, aeval x (vfIt t dt dy i g) = 0) ∧
      (∀ i < m, aeval x (pairing t dt dy c i) = 0) ∧
      aeval x (pairing t dt dy c m) ≠ 0 := by
  -- Clear the vector field denominators.
  obtain ⟨dt,g,ht,hg⟩ := clear_all x hx (fun _ : Unit => D (x none))
  let dy := g ()
  let d' := aeval x dt • D
  have hd' (z : F) : d' z = aeval x dt * D z := rfl
  have hbas (z : F) (hz : d' z = 0) : z ∈ B := by
    rw [hd', mul_eq_zero] at hz
    exact hB z (hz.resolve_left ht)
  have hder : ∀ i, aeval x (vf t dt dy (X i)) = d' (x i) := by
    rintro (_|i)
    · simpa [vf, dy, hd'] using hg ()
    · rw [hd',hd]
      split
      · rename_i h; subst i; simp [vf]
      · rename_i h; simp [vf,h]

  -- Solve for dual at field level; clear denominators before transposing.
  let v (j : Rect k r) := aeval x (vmon (K := K) t j)
  have hn : d' (x (some t)) ≠ 0 := by rw [hd',hd,ite_eq_left rfl,mul_one]; exact ht
  obtain ⟨w,hw⟩ := osum_surj v (v_indep x B t xt hy d' hn hbas)
    (m := m) (by simp [Rect,hm])
  obtain ⟨b,c,hb,hc⟩ := clear_all x hx w
  have hadj (i : ℕ) (hi : i ≤ m) :
      osum d' v (fun j => aeval x (c j)) i 0 ≠ 0 ↔ i = m := by
    simp_rw [hc]
    rw [osum_mul,mul_ne_zero_iff,hw i hi]
    exact and_iff_right hb
  have hdual (i : ℕ) (hi : i ≤ m) :
      aeval x (pairing t dt dy c i) ≠ 0 ↔ i = m := by
    have h := osum_transpose _ _ hadj i 0 (by omega)
    rw [pairing,map_sum]
    simp only [map_mul, vfIt, eval_iter x _ _ hder]
    rw [zero_add] at h
    exact h

  refine ⟨dt,dy,c,ht,?_,?_,(hdual m le_rfl).mpr rfl⟩
  · intro p hp i
    rw [vfIt, eval_iter x _ _ hder, hp, map_zero]
  · exact fun i hi => not_not.mp (mt (hdual i hi.le).mp hi.ne)

end OAI.NumberTheory.Transcendence.MumfordTate.J.LW
