module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.BettiParameter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Block
import OAI.NumberTheory.Langlands.GaloisReciprocity.HodgeBlock.Arch
import OAI.NumberTheory.Langlands.ArchBlocks
import OAI.AlgebraicGeometry.Langlands.Betti.Traces

/-!
# Archimedean action formula versus blocks
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.BP

open AlgebraicGeometry.Langlands.Betti LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {k : ℕ} (C : Colors k V)
  (bar : absDegree K = 1 → Module.End ℂ V)

private def mid (k : ℕ) (z : ℂˣ) : ℂ :=
  (-1:ℂ)^((k:ℤ)/2) * pow k z ((k:ℤ)/2)

omit [LocalFld K] [IsArch K] in
private lemma trace_neg (g : Good C bar) (h : absDegree K = 1) (z : ℂˣ) :
    LinearMap.trace ℂ V (onZ C z * onJ K C bar) =
    mid k z * LinearMap.trace ℂ V (bar h) := by
  let f := onZ C z * onJ K C bar
  have ff a x (hx : x ∈ C.sector a) :
      f x = ((-1:ℂ)^a * pow k z (k-a)) • bar h x := by
    rw [show f x = onZ C z (onJ K C bar x) from rfl,
      onJ_sector _ _ h hx,map_smul,onZ_sector _ _ (g.swap _ _ _ hx),smul_smul]
  rw [← smul_eq_mul (mid k z),← map_smul]
  refine C.trace_eq_of_sectors f _ ?_
  intro a

  by_cases ne : a ≠ (k:ℤ)-a
  · rw [C.trace_swap_piece _ _ _ _ ne, C.trace_swap_piece _ _ _ _ ne]
    · exact fun _ hx => Submodule.smul_mem _ _ (g.swap _ _ _ hx)
    · intro x hx
      rw [ff _ _ hx]
      exact Submodule.smul_mem _ _ (g.swap _ _ _ hx)
  · congr 1
    ext x
    rw [LinearMap.comp_apply,ff _ _ (C.p_mem _ _)]
    unfold mid
    rw [show (k:ℤ)/2 = a by omega, ← not_ne_iff.mp ne]
    rfl

open HodgeBlock

private lemma weight_pow (a : ℤ) (z : ℂˣ) :
    ArchBlock.weightChar (angle k a) z = pow k z (-a) := by
  unfold ArchBlock.weightChar angle pow

  dsimp only
  have hr := norm_pos_iff.mpr z.ne_zero
  have hn : (‖(z:ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs : star (z:ℂ) = (‖(z:ℂ)‖:ℂ)^(2:ℤ) / z.val := by
    rw [eq_div_iff z.ne_zero, mul_comm]
    simp [Complex.mul_conj, ← Complex.sq_norm]
  rw [show -(((k:ℤ):ℂ))/2 * (2 * Real.log ‖(z:ℂ)‖) =
      ((-(k:ℤ) : ℤ) : ℂ) * Real.log ‖(z:ℂ)‖ by push_cast; ring,
    Complex.exp_int_mul, ← Complex.ofReal_exp, Real.exp_log hr,
    hs, div_zpow, div_zpow, ← zpow_mul, neg_neg]
  simp only [div_eq_mul_inv, ← zpow_neg]

  rw [mul_assoc, ← zpow_add₀ hn,
    show -((k:ℤ)+2*a) + -k = 2*(-a-k) by omega,
    show (k:ℤ)+2*a = a + -(-a-k) by omega,
    zpow_add₀ z.ne_zero]
  ring

private lemma block_pos (B : HodgeBlock) (hw : B.weight = k) (z : ℂˣ) :
    B.arch.complexChar z = (B.labels.map (fun a => pow k z (-a))).sum := by
  simp [ArchBlock.complexChar, weights_arch, hw, weight_pow]

private lemma block_neg (B : HodgeBlock) (hd : B.degree = 1) (hw : B.weight = k) (z : ℂˣ) :
    B.arch.jChar z = mid k z * (2 * (B.plus:ℂ) - (B.labels.card:ℂ)) := by
  cases B with
  | complex => simp [HodgeBlock.degree] at hd
  | plane => norm_num [arch, ArchBlock.jChar, plus, labels]
  | real a δ =>
    change -2*a = k at hw
    change (real a δ).arch.complexChar z * (-1:ℂ)^(switch a δ).val = _
    rw [block_pos (real a δ) hw, mid, show (k:ℤ)/2 = -a by omega]

    have he := zpow_add₀ (by norm_num : (-1:ℂ) ≠ 0) (2*((-a)/2)) ((-a)%2)
    rw [show 2*((-a)/2)+(-a)%2 = -a by omega,zpow_mul] at he
    rw [he]

    unfold switch
    split
    · rw [show (-a)%2 = 0 by omega]
      fin_cases δ <;> norm_num [labels, plus]
    · rw [show (-a)%2 = 1 by omega]
      fin_cases δ <;> norm_num [labels, plus, Fin.rev]


private lemma counted (L : Multiset ℤ)
    (h : ∀ a, L.count (-a) = Module.finrank ℂ (C.sector a))
    (z : ℂˣ) :
    (L.map (fun a => pow k z (-a))).sum = LinearMap.trace ℂ V (onZ C z) := by
  let M := L.map (fun a => -a)
  have hm (a) : M.count a = Module.finrank ℂ (C.sector a) := by
    rw [← h]
    simpa [M] using Multiset.count_map_eq_count' (f := fun a => -a) L neg_injective (-a)
  have sub : M.toFinset ⊆ Finset.Icc 0 (k:ℤ) := by
    intro a ha
    by_contra hn
    have pos := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp ha)
    have hz : (Module.finrank ℂ (C.sector a):ℂ) = 0 := by
      rw [← C.trace_p, show C.p a = 0 from LinearMap.ext (C.out _ hn), map_zero]
    rw [hm, Nat.cast_eq_zero.mp hz] at pos
    exact Nat.lt_irrefl _ pos
  rw [show L.map _ = M.map (pow k z) by rw [show M = _ from rfl, Multiset.map_map]; rfl,
    Finset.sum_multiset_map_count, Finset.sum_subset sub]
  · change _ = LinearMap.trace ℂ V (C.scale _)
    rw [C.trace_scale]
    simp [hm, mul_comm]
  · intro a _ ha
    rw [Multiset.count_eq_zero.mpr (mt Multiset.mem_toFinset.mpr ha), zero_smul]


private lemma blocks (l : Multiset HodgeBlock) (d : ℕ)
    (h : ∀ b ∈ l, b.degree = d) (hw : ∀ b ∈ l, b.weight = k) (z : ℂˣ) :
    (((l.map arch).map (·.complexChar z)).sum =
      ((l.bind labels).map (fun a => pow k z (-a))).sum) ∧
    (d = 1 → ((l.map arch).map (·.jChar z)).sum =
      mid k z * (2 * ((l.map plus).sum:ℂ) - (l.bind labels).card)) := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons b l ih =>
    simp only [Multiset.mem_cons, forall_eq_or_imp] at h hw
    obtain ⟨a,c⟩ := ih h.2 hw.2
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.cons_bind, Multiset.map_add,
      Multiset.sum_add, Multiset.card_add, Nat.cast_add]
    constructor
    · rw [block_pos _ hw.1, a]
    · intro hd
      rw [block_neg b (h.1.trans hd) hw.1, c hd]
      ring


/-- A HodgeBlock presentation for Betti data really presents the intended
Weil representation, including the sign in the action of j. -/
theorem iff_archBlocks (g : Good C bar)
    (l : Multiset HodgeBlock) (L : Multiset ℤ) (p : ℕ)
    (hl : Presents l (absDegree K) k L p)
    (hc : ∀ a, L.count (-a) = Module.finrank ℂ (C.sector a))
    (ht : ∀ h, LinearMap.trace ℂ V (bar h) = 2*(p:ℂ)-L.card)
    (P : Param (LocalWeil K)) :
    BettiParameter C bar P ↔ l.map arch = P.archBlocks := by
  rw [iff_trace _ _ g]
  have suff (Q : Param (LocalWeil K)) (hQ : l.map arch = Q.archBlocks) (z : ℂˣ) :
      Q.char (ofComplex K z) = LinearMap.trace ℂ V (onZ C z) ∧
      (absDegree K = 1 → Q.char (ofComplex K z * j K) =
        LinearMap.trace ℂ V (onZ C z * onJ K C bar)) := by
    obtain ⟨a,b⟩ := blocks l _ hl.degree hl.weight z
    constructor
    · rw [Param.char_ofComplex, ← hQ, a, hl.labels, counted C L hc]
    · intro h
      rw [Param.char_arch_neg, ← hQ, b h, trace_neg C bar g h, ht, hl.labels, hl.plus]
  refine ⟨?_, fun e => ⟨fun z => (suff P e z).1, fun h z => (suff P e z).2 h⟩⟩
  rintro ⟨H,J⟩
  let Q := ((l.map arch).map (fun b => b.param K)).sum
  have e : l.map arch = Q.archBlocks := by
    refine (Q.archBlocks_eq ?_ rfl).symm

    intro _ hb
    obtain ⟨b,h,rfl⟩ := Multiset.mem_map.mp hb
    rw [degree_arch, hl.degree b h]
  have eq : P = Q := by
    ext w
    cases w using arch_cases with
    | pos z => rw [H,(suff Q e z).1]
    | neg h z => rw [J h,(suff Q e z).2 h]
  rw [eq]
  exact e

end OAI.NumberTheory.Langlands.GaloisReciprocity.BP
