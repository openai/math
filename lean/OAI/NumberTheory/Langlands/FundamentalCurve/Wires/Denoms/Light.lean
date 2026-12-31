module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Kindling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms.Case
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.SliceBound

/-! # From a perturbation to a box -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}
  (S : W.Denoms) (H U : Pattern G.Z) (p : Nat.Primes)

/-- Witness to successful perturbation of E: small at p,
invertible sum away. -/
def Perturb : Prop :=
  ∃ (X : W.C) (E R : G.Z → G.Z → Mor X X),
    S.Burner H U E ∧ S.Selected R ∧
    (∀ x y q, Away p q →
      ∃ e : IsoA X X, e.hom = W.score.tan q (E x y + R x y)) ∧
    ∀ x y χ, G.place χ = some p → U (x / y) = 0 →
      G.D U x y χ < W.score.nu χ (R x y)

variable {S H U p} [W.Laws] {X : W.C}

omit [G.Places] in
private theorem inverse_near_one (i : IsoA X X) (q)
    {r : Mor X X} (hr : W.score.rat r) (hp : 0 < W.score.depth q r)
    (eqn : i.hom = aid X + r) :
    W.score.StrictAt q i.inv := by
  have ha := W.clear_aid X
  have hb : W.score.StrictAt q r := ⟨hr, hp.le⟩
  have h : W.score.StrictAt q i.hom := eqn ▸ (ha.strict.strictAt _).add hb
  rw [(W.inverse i).strictAt h, ← W.score.rank_tan h, W.rank_iso]
  rw [eqn, W.score.tan_add (ha.strict.strictAt _) hb, W.score.tan_clear _ ha,
    W.score.tan_eq_zero hr hp, add_zero, W.rank_aid]

omit [G.Places] in
private theorem perturb_unit {e f : IsoA X X} {r : Mor X X} {q : A.Pt} {d : EReal}
    (he : W.score.rat e.inv) (hr : W.score.rat r)
    (hp : -d ≤ W.score.depth q e.inv) (h : d < W.score.depth q r)
    (eqn : f.hom = e.hom + r) :
    -d ≤ W.score.depth q f.inv := by
  have hs : W.score.StrictAt q (f.trans e.symm).inv := by
    apply inverse_near_one _ _ (W.seq.rat hr he)
    · apply lt_of_lt_of_le _ (W.seq.depth _ hr he)
      apply lt_of_lt_of_le _ (add_le_add le_rfl hp)
      exact EReal.sub_pos.mpr h
    · change f.hom ≫ₐ e.inv = _
      rw [eqn, Mor.add_seq, e.hom_inv]
  change W.score.StrictAt q (e.hom ≫ₐ f.inv) at hs
  simpa using (add_le_add hp hs.ok).trans (W.seq.depth _ he hs.rat)

variable [G.OrbitRules] [A.Top]

omit [G.OrbitRules] in
theorem Away.of_inc {χ} (h : G.place χ ≠ some p) : Away p (A.inc χ) :=
  fun _ e => A.inc_injective e ▸ h

theorem Perturb.box (w : S.Perturb H U p) (sel : S.Selection) (hle : H ≤ U) :
    ∃ (X : W.C) (P : G.Z → G.Z → IsoA X X), S.BurnBox H U p P := by
  obtain ⟨X, E, R, b, c, away, bd⟩ := w
  have he := (sel.eligible b.sel).strict
  have hr := (sel.eligible c).strict
  have hp (x y) := (he x y).add (hr x y)
  have full x y q (hq : Away p q) :
      W.score.q q 0 (E x y + R x y) = W.size X := by
    obtain ⟨e, eqn⟩ := away x y q hq
    rw [← W.score.rank_tan ((hp x y).strictAt q), ← eqn, W.rank_iso]
  have iso x y : ∃ f : IsoA X X, f.hom = E x y + R x y := by
    obtain ⟨χ, hc⟩ := OrbitRules.surjective (G := G) none
    have hf : W.score.rank (E x y + R x y) = W.size X := by
      refine le_antisymm (W.rank_le_src _) ?_
      rw [← full x y (A.inc χ) (Away.of_inc (by simp [hc]))]
      exact W.score.q_le _ ((hp x y).strictAt _)
    exact W.rank_full hf hf
  choose P eqn using iso
  have hs x y : W.score.Strict (P x y).hom := by rw [eqn]; exact hp x y
  have away' x y q (hq : Away p q) : W.score.StrictAt q (P x y).inv := by
    rw [(W.inverse _).strictAt ((hs x y).strictAt q), W.rank_iso, eqn]
    exact full _ _ _ hq
  refine ⟨_, P, b.pos, ?_, (fun x y χ h => away' x y _ (Away.of_inc h)), ?_, ?_⟩
  · simp_rw [eqn]
    exact sel.add b.sel c
  · intro x y u
    refine ⟨(W.inverse _).rat (hs x y).rat,
      fun {q} h => away' _ _ q fun χ e => (h ⟨χ,e⟩).elim, ?_⟩
    intro χ
    by_cases h : G.place χ = some p
    · obtain ⟨e, eqh, hb⟩ := b.shield x y u
      exact perturb_unit hb.rat (hr x y).rat (hb.depth χ) (bd x y χ h u)
        (by rw [eqh, eqn])
    · apply le_trans _ (away' _ _ _ (Away.of_inc h)).ok
      rw [← EReal.neg_le_neg_iff]
      simp [EReal.coe_ennreal_nonneg]
  · intro x y χ h u
    rw [eqn]
    refine le_trans (le_min ((b.tests x y).depth χ) ?_)
      (W.score.depth_add _ (he x y).rat (hr x y).rat)
    exact (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (D_mono hle.2 x y χ)).trans
      (bd x y χ h u).le

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
end

/-! # Light the burner -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Denoms
open Filter Topology Scores Ground
open scoped Ac

variable {G : Ground} [G.Places] {A : Arena G} {k : Type} [Field k]
  {W : Wires A k}
  [W.Laws] [G.OrbitRules] [A.Top] {p : Nat.Primes} {S : W.Denoms}

open TimeGroup

private theorem away_smul {q : A.Pt} (h : Away p q) (x : G.Z) : Away p (x • q) := by
  intro χ e
  have hx := (OrbitRules.place_eq χ (x⁻¹ • χ)).mpr ⟨_, rfl⟩
  rw [hx]
  exact h _ (by rw [A.inc_smul, e, inv_smul_smul])

/-- perturb burner by hot coal on a separate wire -/
private theorem light (sel : S.Selection) (pen : Pencil W) (coals : Coals W)
    {H U : Pattern G.Z} {X : W.C} {D : G.Z → G.Z → Mor X X}
    (b : S.Burner H U D) {r : ℝ} (hr : 0 < r)
    (hd : ∀ x y χ, G.place χ = some p → U (x / y) = 0 →
      G.D U x y χ < ENNReal.ofReal (scale x * r)) :
    S.Perturb H U p := by
  obtain ⟨Y, c, hy, hc, deep, away⟩ := coals p r hr
  obtain ⟨Z, t, hz, ht, pencil⟩ := pen
  let m (x) := X ◁ₐ W.score.tr x c
  have hm (x) : W.score.Strict (m x) := (W.whiskerL _ b.pos).strict (hc.tr x)
  have b' := b.amp sel hy
  refine ⟨_, _, fun x _ => m x ⊗ₐ t, b'.amp sel hz,
    sel.tensor (sel.tensor (sel.hasClear (W.clear_aid _)) (sel.left hc)) (sel.hasClear ht),
    ?_, ?_⟩
  · intro x y q hq
    have bu := ((sel.eligible b'.sel).strict x y).strictAt q
    have mu := (hm x).strictAt q
    rw [W.score.tan_add ((W.whisker _ hz).strictAt bu) (mu.tensor (ht.strict.strictAt _)),
      (W.whisker _ hz).tan bu,
      (W.tensorFacts mu.rat ht.rat).tan _ mu (ht.strict.strictAt _), W.score.tan_clear _ ht]
    apply pencil
    · rw [← W.seq.tan bu mu, ← W.seq.tan mu bu]
      simp [m, tMap_seq_tMap]
    · have rank : W.score.rank (W.score.tan q (m x)) = W.size (X ⊗ₒ Y) := by
        rw [W.score.rank_tan mu, (W.whiskerL _ b.pos).q _ ((hc.tr x).strictAt q)]
        have h := W.score.q_tr q x 0 (hc.strictAt _)
        rw [mul_zero] at h
        rw [h, away _ (away_smul hq x), W.size_tensor, mul_comm]
      exact W.rank_full rank rank
  · intro x y χ hp hu
    apply lt_of_lt_of_le _ (W.depth_tensor _ (hm x).rat ht.rat)
    apply lt_of_lt_of_le _ (le_add_of_nonneg_right (ht.strict.ok _))
    rw [(W.whiskerL _ b.pos).depth _ (hc.tr x).rat, W.score.depth_tr _ _ hc.rat, ← A.inc_smul]
    have hp' := ((OrbitRules.place_eq χ (x • χ)).mpr ⟨_, rfl⟩).symm.trans hp
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (deep _ hp') (by exact_mod_cast (scale_pos x).le))
    simpa [EReal.coe_ennreal_ofReal, (mul_pos (scale_pos x) hr).le] using
      EReal.coe_ennreal_lt_coe_ennreal_iff.mpr (hd x y χ hp hu)

theorem Selection.loss [Pattern.CylRules G.K] [G.Shrinking] [G.LambdaRules] [G.Marginal]
    [S.Workshop] [S.Laws] (sel : S.Selection) (pen : Pencil W) (coals : Coals W) : S.Loss := by
  apply ManyBoxes.loss sel
  intro H U h m u u0
  obtain ⟨g⟩ := Workshop.gate (D := S) h m u u0
  filter_upwards [eventually_D_bound u] with p hp
  obtain ⟨r, hr, hd⟩ := hp
  exact (light sel pen coals (g.burner sel) hr hd).box sel m.le
