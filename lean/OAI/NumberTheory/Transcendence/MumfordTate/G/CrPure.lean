module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Cr
public import OAI.NumberTheory.Transcendence.Groups.Spectrum
import OAI.NumberTheory.Transcendence.MumfordTate.F.Spectral

/-!
# Purity and algebraicity for crystalline Frobenius

Closure properties of `X.CrPure φ w` and `X.CrBoundedDeg φ`.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence

open Arith.Local Groups Matrix MumfordTate Filter

variable {K L : IntermediateField ℚ ℂ} {φ : Phi}

/-- Relative Frobenius eventually fixes K (single field version of `Phi.Valid`). -/
abbrev MumfordTate.Phi.ValidAt (φ : Phi) (K : IntermediateField ℚ ℂ) : Prop :=
  ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, Fixes (φ.over K p ι) K

lemma MumfordTate.Phi.validAt_bot (φ : Phi) : φ.ValidAt ⊥ :=
  .of_forall fun _ _ => .bot _

variable {n m k : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  [DecidableEq k] [Fintype k]
variable {X : Sys K n} {Y : Sys K m} {Z : Sys K k} {t : Sys K Unit}
variable {w w' : ℤ}

namespace Groups.RSys

section

variable {p : Nat.Primes} {ι : qbar →+* PadicAlgCl p}

variable (X φ p ι) in
lemma charpoly_crBetti : (X.crBetti φ p ι).val.charpoly = (X.cr φ p ι).val.charpoly := by
  rw [crBetti, Units.val_mul, charpoly_mul_comm, ← Units.val_mul, mul_inv_cancel_left]

lemma Subquotient.charpoly_cr_dvd (h : X.Subquotient Y)
    (hv : Fixes (φ.over K p ι) K) :
    (X.cr φ p ι).val.charpoly ∣ (Y.cr φ p ι).val.charpoly := by
  rw [← charpoly_crBetti, ← charpoly_crBetti]
  obtain ⟨_, _, _, _, hf, hi, hg, hs⟩ := h
  exact (charpoly_dvd_of_surjective (hg.crBetti_comm _ _ _ hv) hs).trans
    (charpoly_dvd_of_injective (hf.crBetti_comm _ _ _ hv) hi)

lemma charpoly_cr_dvd_exact {f g} (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (hex : Function.Exact f.mulVec g.mulVec) (hv : Fixes (φ.over K p ι) K) :
    (Y.cr φ p ι).val.charpoly ∣ (X.cr φ p ι).val.charpoly * (Z.cr φ p ι).val.charpoly := by
  simp only [← charpoly_crBetti]
  exact charpoly_dvd_exact (hf.crBetti_comm _ _ _ hv) (hg.crBetti_comm _ _ _ hv) hex

end

/-! ## Purity -/

lemma CrPure.subquotient (hy : Y.CrPure φ w) (hv : φ.ValidAt K)
    (h : X.Subquotient Y) : X.CrPure φ w :=
  (hy.and hv).mono fun _ hp ι _ ha =>
    hp.1 ι _ (ha.dvd (h.charpoly_cr_dvd (hp.2 ι)))

lemma CrPure.of_exact (hx : X.CrPure φ w) (hz : Z.CrPure φ w)
    (hv : φ.ValidAt K) {f g} (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (hex : Function.Exact f.mulVec g.mulVec) : Y.CrPure φ w := by
  unfold CrPure at *
  filter_upwards [hx, hz, hv] with p hx' hz' hp ι a ha
  have h := ha.dvd (charpoly_cr_dvd_exact hf hg hex (hp ι))
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at h
  exact h.elim (hx' ι a) (hz' ι a)

lemma crPure_of_isEmpty [IsEmpty n] : X.CrPure φ w :=
  .of_forall fun _ _ _ ha => (not_isRoot_charpoly_of_isEmpty ha).elim

lemma trivialSys_crPure : (trivialSys K (RI K) n).CrPure φ 0 := by
  refine .of_forall fun p ι a ha => ?_
  rw [trivialSys_cr, Units.val_one, isRoot_charpoly_one] at ha
  simp [ha.2]

lemma unit_crPure : (unit K (RI K)).CrPure φ 0 := trivialSys_crPure

lemma sum_crPure :
    (X.sum Y).CrPure φ w ↔ X.CrPure φ w ∧ Y.CrPure φ w := by
  simp only [CrPure, sum_cr, isRoot_charpoly_glSum, or_imp, forall_and, eventually_and]

lemma CrPure.sum (hx : X.CrPure φ w) (hy : Y.CrPure φ w) : (X.sum Y).CrPure φ w :=
  sum_crPure.mpr ⟨hx, hy⟩

lemma reindex_crPure (e : n ≃ m) :
    (X.reindex e).CrPure φ w ↔ X.CrPure φ w := by
  simp only [CrPure, reindex_cr, glReindex_val, charpoly_reindex]

lemma CrPure.dual (hx : X.CrPure φ w) : X.dual.CrPure φ (-w) := by
  refine hx.mono fun p hp ι a ha => ?_
  rw [dual_cr, isRoot_charpoly_glDual] at ha
  rw [zpow_neg, ← hp ι _ ha, norm_inv, inv_pow, inv_inv]

section

variable [NumberField K]

private lemma card_gt (p : Nat.Primes) (ι : qbar →+* PadicAlgCl p) :
    (1 : ℝ) < resCard K ι := by exact_mod_cast one_lt_resCard K ι

lemma CrPure.tens (hx : X.CrPure φ w) (hy : Y.CrPure φ w') :
    (X.tens Y).CrPure φ (w + w') := by
  refine (hx.and hy).mono fun p hp ι a ha => ?_
  rw [tens_cr, isRoot_charpoly_glTens] at ha
  obtain ⟨b, c, hb, hc, rfl⟩ := ha
  rw [norm_mul, mul_pow, hp.1 ι _ hb, hp.2 ι _ hc, zpow_add₀ (zero_lt_one.trans (card_gt p ι)).ne']

lemma CrPure.lineTwist (hx : X.CrPure φ w) (ht : t.CrPure φ w') :
    (X.lineTwist t).CrPure φ (w + w') := by
  rw [lineTwist_eq_tens, reindex_crPure]
  exact hx.tens ht

omit [NumberField K] in
lemma CrPure.linePow (ht : t.CrPure φ w) (n : ℤ) :
    (t.linePow n).CrPure φ (w * n) := by
  refine ht.mono fun p hp ι a ha => ?_
  rw [linePow_cr, isRoot_charpoly_unit, ← gl1_val, map_zpow, Units.val_zpow_eq_zpow_val] at ha
  rw [ha, norm_zpow, gl1_val, zpow_mul, ← hp ι _ (isRoot_charpoly_unit.mpr rfl), sq, sq, mul_zpow]

omit [NumberField K] in
lemma CrTate.crPure (ht : t.CrTate φ) : t.CrPure φ (-2) := by
  refine ht.mono fun p hp ι a ha => ?_
  rw [isRoot_charpoly_unit] at ha
  rw [ha, hp, norm_inv, Complex.norm_natCast, inv_pow, zpow_neg, zpow_ofNat]

lemma CrPure.tateTwist (hx : X.CrPure φ w) (ht : t.CrTate φ) (a : ℤ) :
    (X.tateTwist t a).CrPure φ (w - 2 * a) := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact hx.lineTwist (ht.crPure.linePow a)

lemma CrPure.base [NumberField L] (hx : X.CrPure φ w) (hfix : X.CrFixed φ) (h : K ≤ L) :
    (X.base h).CrPure φ w := by
  refine (hx.and hfix).mono fun p hp ι a ha => ?_
  rw [base_cr _ _ _ _ _ (hp.2 ι), Units.val_pow_eq_pow_val, isRoot_charpoly_pow] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  rw [norm_pow, pow_right_comm, hp.1 ι _ hb, resCard_eq_pow_div ι h, Nat.cast_pow]
  simp only [← zpow_natCast]
  rw [← zpow_mul, ← zpow_mul, mul_comm]

end

lemma CrPure.unique [NumberField K] [Nonempty n]
    (hx : X.CrPure φ w) (hy : X.CrPure φ w') : w = w' := by
  obtain ⟨p, h, h'⟩ := (hx.and hy).exists
  obtain ⟨ι⟩ := (inferInstance : Nonempty (qbar →+* PadicAlgCl p))
  have hd : 0 < (X.cr φ p ι).val.charpoly.natDegree := by
    rw [charpoly_natDegree_eq_dim]; exact Fintype.card_pos
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root (X.cr φ p ι).val.charpoly
    (Polynomial.natDegree_pos_iff_degree_pos.mp hd).ne'
  exact (zpow_right_strictMono₀ (card_gt p ι)).injective
    ((h ι a ha).symm.trans (h' ι a ha))

lemma CrPure.weight_zero_of_fixed [NumberField K] (hx : X.CrPure φ w)
    {v : n → ℂ} (hv : v ≠ 0)
    (hfix : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι,
      (X.crBetti φ p ι).val *ᵥ v = v) : w = 0 := by
  obtain ⟨p, h, h'⟩ := (hx.and hfix).exists
  obtain ⟨ι⟩ := (inferInstance : Nonempty (qbar →+* PadicAlgCl p))
  have ha : (X.cr φ p ι).val.charpoly.IsRoot 1 := by
    rw [← charpoly_crBetti, isRoot_charpoly_iff]
    exact ⟨v, hv, by rw [h', one_smul]⟩
  apply (zpow_right_strictMono₀ (card_gt (K := K) p ι)).injective
  dsimp only
  rw [← h ι 1 ha, norm_one, one_pow, zpow_zero]

/-! ## Bounded algebraic degree -/

end Groups.RSys

open IntermediateField in
lemma minpoly_natDegree_le_of_mem {F E : Type*} [Field F] [Field E] [Algebra F E]
    {x y : E} (hx : IsIntegral F x) (hy : IsIntegral F y) (h : x ∈ F⟮y⟯) :
    (minpoly F x).natDegree ≤ (minpoly F y).natDegree := by
  have h' := adjoin_simple_le_iff.mpr h
  have := adjoin.finiteDimensional hy
  rw [← adjoin.finrank hx, ← adjoin.finrank hy]
  exact LinearMap.finrank_le_finrank_of_injective
    (f := (inclusion h').toLinearMap) (inclusion h').injective

namespace Groups.RSys

lemma CrBoundedDeg.subquotient (hy : Y.CrBoundedDeg φ) (hv : φ.ValidAt K)
    (h : X.Subquotient Y) : X.CrBoundedDeg φ := by
  obtain ⟨D, hy⟩ := hy
  exact ⟨D, (hy.and hv).mono fun _ hp ι _ ha =>
    hp.1 ι _ (ha.dvd (h.charpoly_cr_dvd (hp.2 ι)))⟩

lemma CrBoundedDeg.of_exact (hx : X.CrBoundedDeg φ) (hz : Z.CrBoundedDeg φ)
    (hv : φ.ValidAt K) {f g} (hf : X.IsHom Y f) (hg : Y.IsHom Z g)
    (hex : Function.Exact f.mulVec g.mulVec) : Y.CrBoundedDeg φ := by
  obtain ⟨D, hx⟩ := hx
  obtain ⟨D', hz⟩ := hz
  refine ⟨max D D', ?_⟩
  filter_upwards [hx, hz, hv] with p hx' hz' hp ι a ha
  have h := ha.dvd (charpoly_cr_dvd_exact hf hg hex (hp ι))
  rw [Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at h
  exact h.elim
    (fun h => (hx' ι a h).imp_right (fun h' => le_max_of_le_left h'))
    (fun h => (hz' ι a h).imp_right (fun h' => le_max_of_le_right h'))

lemma crBoundedDeg_of_isEmpty [IsEmpty n] : X.CrBoundedDeg φ :=
  ⟨0, .of_forall fun _ _ _ ha => (not_isRoot_charpoly_of_isEmpty ha).elim⟩

lemma crBoundedDeg_of_charpoly
    (h : ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, ∃ f : Polynomial ℚ,
      (X.cr φ p ι).val.charpoly = f.map (algebraMap ℚ ℂ)) :
    X.CrBoundedDeg φ := by
  refine ⟨Fintype.card n, h.mono fun p hp ι a ha => ?_⟩
  obtain ⟨f, hf⟩ := hp ι
  have hm : f.Monic := by
    rw [← Polynomial.monic_map_iff (f := algebraMap ℚ ℂ), ← hf]
    exact Matrix.charpoly_monic _
  have hd := Matrix.charpoly_natDegree_eq_dim (X.cr φ p ι).val
  rw [hf, Polynomial.natDegree_map] at hd
  rw [hf, Polynomial.IsRoot.def, Polynomial.eval_map_algebraMap] at ha
  exact ⟨⟨f, hm, ha⟩,
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd _ _ ha) hm.ne_zero).trans hd.le⟩

lemma CrTate.crBoundedDeg (ht : t.CrTate φ) : t.CrBoundedDeg φ := by
  refine crBoundedDeg_of_charpoly (ht.mono fun p hp ι => ?_)
  refine ⟨Polynomial.X - Polynomial.C ((resCard K ι : ℚ)⁻¹), ?_⟩
  rw [charpoly_unit, hp, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
    map_inv₀ (algebraMap ℚ ℂ), map_natCast (algebraMap ℚ ℂ)]

lemma trivialSys_crBoundedDeg : (trivialSys K (RI K) n).CrBoundedDeg φ := by
  refine crBoundedDeg_of_charpoly (.of_forall fun _ _ =>
    ⟨(Polynomial.X - 1) ^ Fintype.card n, ?_⟩)
  simp [charpoly_one]

lemma unit_crBoundedDeg : (unit K (RI K)).CrBoundedDeg φ :=
  trivialSys_crBoundedDeg

lemma CrBoundedDeg.sum (hx : X.CrBoundedDeg φ) (hy : Y.CrBoundedDeg φ) :
    (X.sum Y).CrBoundedDeg φ := by
  obtain ⟨D, hx⟩ := hx
  obtain ⟨D', hy⟩ := hy
  refine ⟨max D D', (hx.and hy).mono fun p hp ι a ha => ?_⟩
  rw [sum_cr, isRoot_charpoly_glSum] at ha
  exact ha.elim
    (fun h => (hp.1 ι a h).imp_right (fun h' => le_max_of_le_left h'))
    (fun h => (hp.2 ι a h).imp_right (fun h' => le_max_of_le_right h'))

lemma CrBoundedDeg.tens (hx : X.CrBoundedDeg φ) (hy : Y.CrBoundedDeg φ) :
    (X.tens Y).CrBoundedDeg φ := by
  obtain ⟨D, hx⟩ := hx
  obtain ⟨D', hy⟩ := hy
  refine ⟨D * D', (hx.and hy).mono fun p hp ι a ha => ?_⟩
  rw [tens_cr, isRoot_charpoly_glTens] at ha
  obtain ⟨b, c, hb, hc, rfl⟩ := ha
  obtain ⟨hbi, hbd⟩ := hp.1 ι b hb
  obtain ⟨hci, hcd⟩ := hp.2 ι c hc
  exact ⟨hbi.mul hci, (MumfordTate.F.degree_mul hbi hci).trans (Nat.mul_le_mul hbd hcd)⟩

lemma reindex_crBoundedDeg (e : n ≃ m) :
    (X.reindex e).CrBoundedDeg φ ↔ X.CrBoundedDeg φ := by
  simp only [CrBoundedDeg, reindex_cr, glReindex_val, charpoly_reindex]

lemma CrBoundedDeg.dual (hx : X.CrBoundedDeg φ) : X.dual.CrBoundedDeg φ := by
  obtain ⟨D, hx⟩ := hx
  refine ⟨D, hx.mono fun p hp ι a ha => ?_⟩
  rw [dual_cr, isRoot_charpoly_glDual] at ha
  obtain ⟨hi, hd⟩ := hp ι a⁻¹ ha
  rw [← inv_inv a]
  exact ⟨hi.inv, (minpoly_natDegree_le_of_mem hi.inv hi
    (inv_mem (IntermediateField.mem_adjoin_simple_self _ _))).trans hd⟩

lemma CrBoundedDeg.base [NumberField K] [NumberField L] (hx : X.CrBoundedDeg φ)
    (hfix : X.CrFixed φ) (h : K ≤ L) : (X.base h).CrBoundedDeg φ := by
  obtain ⟨D, hx⟩ := hx
  refine ⟨D, (hx.and hfix).mono fun p hp ι a ha => ?_⟩
  rw [base_cr _ _ _ _ _ (hp.2 ι), Units.val_pow_eq_pow_val, isRoot_charpoly_pow] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  obtain ⟨hi, hd⟩ := hp.1 ι b hb
  exact ⟨hi.pow _, (minpoly_natDegree_le_of_mem (hi.pow _) hi
    (pow_mem (IntermediateField.mem_adjoin_simple_self _ _) _)).trans hd⟩

lemma tensorClosed_crBoundedDeg (hv : φ.ValidAt K) :
    Pred.TensorClosed (K := K) (fun _ _ _ X => X.CrBoundedDeg φ) where
  unit := unit_crBoundedDeg
  sum _ _ _ _ _ _ _ _ := CrBoundedDeg.sum
  tens _ _ _ _ _ _ _ _ := CrBoundedDeg.tens
  dual _ _ _ _ := CrBoundedDeg.dual
  subquotient _ _ _ _ _ _ _ _ hy := hy.subquotient hv

lemma CrBoundedDeg.lineTwist (hx : X.CrBoundedDeg φ) (ht : t.CrBoundedDeg φ) :
    (X.lineTwist t).CrBoundedDeg φ := by
  rw [lineTwist_eq_tens, reindex_crBoundedDeg]
  exact hx.tens ht

lemma CrBoundedDeg.linePow (ht : t.CrBoundedDeg φ) (n : ℤ) :
    (t.linePow n).CrBoundedDeg φ := by
  induction n using Int.induction_on with
  | zero => rw [linePow_zero]; exact unit_crBoundedDeg
  | succ _ ih => rw [linePow_add, linePow_one]; exact ih.lineTwist ht
  | pred _ ih =>
    rw [sub_eq_add_neg, linePow_add, linePow_neg_one]
    exact ih.lineTwist ht.dual

lemma CrBoundedDeg.tateTwist (hx : X.CrBoundedDeg φ) (ht : t.CrBoundedDeg φ) (n : ℤ) :
    (X.tateTwist t n).CrBoundedDeg φ :=
  hx.lineTwist (ht.linePow n)

end Groups.RSys
end OAI.NumberTheory.Transcendence
