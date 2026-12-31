module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Msg.Peels
public import OAI.NumberTheory.Langlands.LatticeModifications.Width.API

/-!
# Wide samples can peel

`Msg.peels_of_fine`: the Peels criterion if a message contains an
independent wide sample and uniform tag independently of the bit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open Real (log exp)
open scoped BigOperators

variable {ι : Type} [Fintype ι]

lemma scaled_le_inv_mul_norm {σ : ι → ℝ} {s : ℝ} (hs : 0 < s) (hσ : ∀ i, s ≤ σ i)
    (x : V ι) : ‖scaled σ x‖ ≤ s⁻¹ * ‖x‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [scaled, norm_div, Real.norm_of_nonneg (hs.le.trans (hσ i)), inv_mul_eq_div]
  gcongr
  · exact norm_le_pi_norm x i
  · exact hσ i

/-- Scaling of base samples. -/
abbrev WideSample (D : Width ι) (U : ℝ) {X : Type} (u : X → V ι) (a : ℝ) :=
  D.Fine (fun i => U⁻¹ • u i) a

lemma WideSample.peel {D : Width ι} {U a L : ℝ} {X : Type} [Finite X] [Nonempty X]
    {u : X → V ι} (hu : WideSample D U u a) (hU : 0 < U) (hL : 1 ≤ L)
    {Z : Type} [Fintype Z] [Nonempty Z] (g : Z → V ι) (hg : ∀ z, ‖g z‖ ≤ U / D.C) :
    ∃ (P Q : Lab finiteKit) (_ : Fintype Q) (e : (Z × Q) ≃ (X × P)) (r : Q → V ι),
      (𝔼 i, ‖u (e i).1 - (g i.1 + r i.2)‖) ≤ U * (a + exp (-L)) ∧
      (∀ q, ‖r q‖ ≤ U * (D.C * L ^ 2)) ∧ log (Nat.card P) ≤ D.C * L + 1 + log (Nat.card Z) := by
  let n := ⌈exp (D.C * L)⌉₊
  have : NeZero n := ⟨(Nat.ceil_pos.mpr (Real.exp_pos _)).ne'⟩
  let P := Lab.ofFinite (Z × Fin n)
  let Q := Lab.ofFinite (X × Fin n)
  have hc : Nat.card (Z × Q) = Nat.card (X × P) := by
    change Nat.card (Z × X × Fin n) = Nat.card (X × Z × Fin n)
    rw [Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod, mul_left_comm]
  have gsmall (z : Z) : D.C * ‖U⁻¹ • g z‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ U⁻¹), mul_left_comm, inv_mul_le_iff₀ hU,
      mul_one, mul_comm]
    exact (le_div_iff₀ D.C_pos).mp (hg z)
  obtain ⟨ρ, split⟩ := D.peel D.base (fun z => U⁻¹ • g z) (by simp : (0 : ℝ) + 1 ≤ 1) gsmall
  have qbig : exp (D.C * L) ≤ Nat.card Q := by
    refine (Nat.le_ceil _).trans ?_
    change (n : ℝ) ≤ Nat.card (X × Fin n)
    rw [Nat.card_prod, Nat.card_fin]
    exact_mod_cast Nat.le_mul_of_pos_left n Nat.card_pos
  obtain ⟨v, hv, hbound⟩ := D.exists_sample ρ Q hL qbig
  let := Fintype.ofFinite Q
  obtain ⟨e, he⟩ := D.perm (split hv) (D.pad hu P) hc
  refine ⟨P, Q, inferInstance, e, fun q => U • v q, ?_, ?_, ?_⟩
  · rw [add_comm a]
    apply le_trans _ (mul_le_mul_of_nonneg_left he hU.le)
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    intro i _
    simp only
    rw [norm_sub_rev, ← Real.norm_of_nonneg hU.le, ← norm_smul]
    simp [smul_sub, smul_add, abs_of_pos hU, smul_smul, hU.ne']
  · intro q
    rw [norm_smul, Real.norm_of_nonneg hU.le]
    gcongr
    exact hbound q
  · change log (Nat.card (Z × Fin n)) ≤ _
    rw [Nat.card_prod, Nat.card_fin, Nat.cast_mul, Real.log_mul
      (by exact_mod_cast Nat.card_pos.ne') (by exact_mod_cast NeZero.ne n), add_comm]
    gcongr
    rw [Real.log_le_iff_le_exp (by positivity : (0 : ℝ) < n), Real.exp_add]
    refine (Nat.ceil_lt_add_one (Real.exp_pos _).le).le.trans ?_
    have : 0 ≤ D.C * L := mul_nonneg D.C_pos.le (by linarith)
    nlinarith [Real.add_one_le_exp (D.C * L), Real.add_one_le_exp 1]

/-- A width criterion for a message containing a wide sample and a
uniform tag, independently of the smoothing bit and remaining signal.
`U` is the width, `s` a lower bound on blurs, `a` the width-normalized
sampling error, and `L ≥ 1` can be chosen freely. -/
lemma Msg.peels_of_fine {X B Y : Type} [Finite X] [Nonempty X]
    [AddCommGroup B] [Finite B] [Finite Y] [Nonempty Y]
    {M : Lab finiteKit} (w : Msg ι B M) (D : Width ι)
    {U s a L : ℝ} (hU : 0 < U) (hL : 1 ≤ L) (hs : 0 < s) (hσ : ∀ i, s ≤ w.σ i)
    (e : X × B × Y ≃ M) (u : X → V ι) (r : Y → G ι B) (hu : WideSample D U u a)
    (hm : ∀ x b y, w.m (e (x, b, y)) = (u x, b) + r y)
    (hb : ∀ s, w.smooth = some s → ∀ x x' b b' y,
      s.bit (e (x, b, y)) = s.bit (e (x', b', y))) :
    w.Peels (U / D.C) (s⁻¹ * (U * (a + exp (-L)))) (D.C * L + 1) := by
  intro Z _ _ g hg
  obtain ⟨P, Q, _, f, v, close, -, pad⟩ := hu.peel hU hL (fun z => (g z).1) hg
  let := Fintype.ofFinite (B × Y)
  let R := Lab.ofFinite (Q × B × Y)
  let i : ((Z × Q) × B × Y) ≃ ((Z × Q) × B × Y) :=
    Equiv.prodCongrRight fun zq => .prodCongr (.addLeft (g zq.1).2) (.refl Y)
  let j : Z × Q × B × Y ≃ M × P :=
    (Equiv.prodAssoc ..).symm.trans i
      |>.trans (.prodCongr f (.refl ..))
      |>.trans (.prodAssoc ..)
      |>.trans (.prodCongr (.refl X) (.prodComm ..))
      |>.trans (Equiv.prodAssoc ..).symm
      |>.trans (.prodCongr e (.refl ..))
  refine ⟨P, R, inferInstanceAs (Fintype (Q × B × Y)), j, fun t => (v t.1, t.2.1) + r t.2.2,
    ?_, ?_, ?_, pad⟩
  · intro s hs z z' q
    exact hb s hs (f (z, q.1)).1 (f (z', q.1)).1 ((g z).2 + q.2.1) ((g z').2 + q.2.1) q.2.2
  · rintro z ⟨q, b, y⟩
    change (w.m (e ((f (z, q)).1, (g z).2 + b, y))).2 = (g z).2 + (b + (r y).2)
    rw [hm]
    exact add_assoc ..
  · have c :
        𝔼 t : Z × Q × B × Y, ‖u (f (t.1, t.2.1)).1 - ((g t.1).1 + v t.2.1)‖ ≤
          U * (a + exp (-L)) := by
      rw [← Fintype.expect_equiv (Equiv.prodAssoc Z Q (B × Y))
        (fun t => ‖u (f t.1).1 - ((g t.1.1).1 + v t.1.2)‖) _ (fun _ => rfl)]
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simpa using close
    apply le_trans _ (mul_le_mul_of_nonneg_left c (by positivity))
    rw [Finset.mul_expect]
    apply Finset.expect_le_expect
    rintro ⟨z, q, b, y⟩ _
    change ‖scaled w.σ ((w.m (e ((f (z, q)).1, (g z).2 + b, y))).1 -
      ((g z).1 + (v q + (r y).1)))‖ ≤ s⁻¹ * ‖u (f (z, q)).1 - ((g z).1 + v q)‖
    rw [hm, Prod.fst_add, ← add_assoc (g z).1, add_sub_add_right_eq_sub]
    exact scaled_le_inv_mul_norm hs hσ _

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
