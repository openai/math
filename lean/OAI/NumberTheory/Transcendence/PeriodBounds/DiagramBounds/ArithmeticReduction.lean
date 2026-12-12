module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ProbeGeometry
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Diagram
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueExpressions
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.TemplatePadding

/- Strengthened with layout; PaddedSeed type/tools factored to Picnic.
(Adapted-copy `pad` here from Pot; avoiding wide edit,
expect original pad can auto-trim.). -/

/-!
# Feeding geometric preparation into arithmetic preparation

Static step: a Pot prescription, even when the recentered input is supplied
only with an embroidery side dish. Via the residue preparation formula and
Pot padding.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open ResidueTerms OAI.NumberTheory.Transcendence.Schanuel.Circuit Arena
open scoped Alphabet NNReal unitInterval

variable [Digit]

variable {X Y U : Type} [Alphabet X] [Alphabet Y] [Alphabet U]

private theorem laid {Z X U : Type} [Alphabet Z] [Alphabet X] [Alphabet U]
    (p : Pot Z X) (a : SeedExpr U) :
    ∃ (V : Type) (_ : Alphabet V) (b : SeedExpr V) (q : Pot (Z × U) (X × V)),
      Padding a p b q ∧ width V = p.form.leaves * width U ∧
      b.form = p.form.spill a.form ∧ q.form = p.form.pad a.form ∧
      ∀ {A : Arena} (G : Glow A) (z : G Z),
        q.eval G (z ⊠ a.eval G) = p.eval G z ⊠ b.eval G := by
  induction p with
  | src => exact ⟨U, inferInstance, a, .src, .src, by simp⟩
  | tile X t =>
    exact ⟨U, inferInstance, a, .tensor (.tile X t) (a.pot _),
      .tile X t, by simp⟩
  | @tensor X Y _ _ p₁ p₂ ih ik =>
    obtain ⟨V, _, b, q, w₁, v, vb, vq, h⟩ := ih
    obtain ⟨W, _, c, r, w₂, w, wc, wr, k⟩ := ik
    -- weaveG as in OAI.NumberTheory.Transcendence.Schanuel.Circuit.Particle
    let gate : (X ◇ V) ◇ Y ◇ W ⇝ (X ◇ Y) ◇ V ◇ W :=
      invG assocG ⨟ (assocG ⨟ idG ⨷ swapG ⨟ invG assocG) ⨷ idG ⨟ assocG
    refine ⟨V × W, inferInstance, .tensor b c, .perm gate (.tensor q r),
      .tensor w₁ w₂,
      by simp [v, w, add_mul], by simp [vb, wc], by simp [vq, wr], ?_⟩
    intro A G z
    simp [h, k, gate]
    erw [run_seq, run_seq, run_inv_assoc, run_par, run_seq, run_seq, run_id, run_assoc,
      run_par, run_id, run_swap, run_inv_assoc, run_assoc]
  | @perm X Y _ _ e p ih =>
    obtain ⟨V, _, b, q, w₁, v, vb, vq, h⟩ := ih
    let g : X ◇ V ⇝ Y ◇ V := (e : X ⇝ Y) ⨷ idG
    refine ⟨V, inferInstance, b, .perm g q, .perm e w₁, v, vb, by simp [vq], ?_⟩
    intro A G z
    simp [h, g]
    erw [run_par, run_id]
  | @seg X _ u p₁ p₂ ih ik =>
    obtain ⟨V, _, b, q, w₁, v, vb, vq, h⟩ := ih
    obtain ⟨W, _, c, r, w₂, w, wc, wr, k⟩ := ik
    let g : (X ◇ V) ◇ W ⇝ X ◇ V ◇ W := assocG
    let f : (X ◇ W) ◇ V ⇝ X ◇ V ◇ W := assocG ⨟ idG ⨷ swapG
    refine ⟨V × W, inferInstance, .tensor b c, .seg u (.perm g (.tensor q (c.pot _)))
      (.perm f (.tensor r (b.pot _))),
      .seg u w₁ w₂,
      by simp [v, w, add_mul], by simp [vb, wc], by simp [vb, wc, vq, wr], ?_⟩
    intro A G z
    simp [h, k, f, g]
    erw [run_assoc, run_seq, run_assoc, run_par, run_swap, run_id]
    exact ((isometry_pack_right (b.eval G ⊠ c.eval G)).map_chord
      (p₁.eval G z) (p₂.eval G z) u).symm

structure PaddingForm where
  raw : ResidueForm
  side : ResidueForm
  coef : ℝ

def PaddingForm.form (f : PaddingForm) (u : ResidueForm) := ResidueForm.perm (f.raw.pad u)
def PaddingForm.anc (f : PaddingForm) (u : ResidueForm) := f.side.tensor (f.raw.spill u)

structure PaddedSeed.Cast (f : PaddingForm) (u : ResidueForm) (m : PaddedSeed X Y) : Prop where
  side : m.anc.form = f.anc u
  form : m.pot.form = f.form u
  width : width m.W ≤ f.coef * width X

/-- Crucial: thresholds only depend on the input labels through size and
rank bounds. The mince syntax can use the pattern and the external (side)
state; the latter affects even the forms but not the estimate. -/
def Formed (ε T J D : ℝ) (N : ℕ) (f : PaddingForm) (s δ : ℝ) : Prop :=
  ∀ {X Y U : Type} [AddCommGroup X] [AddCommGroup Y] [Alphabet X] [Alphabet Y] [Alphabet U]
    (p : DigitWindows.Pattern X Y) (u : SeedExpr U),
    AddGroup.rank X ≤ N →
    ∃ m : PaddedSeed (X × U) Y, m.Wrapped f.raw J u ∧ m.Cast f u.form ∧
      ∀ {A : Arena} (G : Glow A) {x : A X}, Caps 0 T x →
        ∀ {r : ℝ}, s ≤ r → width X ≤ D*r^2 → displacement id x x ≤ δ*r →
        dist (m.pot.eval G (thaw G J x ⊠ u.eval G)) (thaw G J (p.eval x) ⊠ m.anc.eval G) ≤ ε*r

omit [Digit] in
private lemma thin_stir (J : ℝ) (v : ResidueForm) (h : SlimPot v) (t : Takes v) (n : ℕ) :
    SlimPot (Porridge.stir v J n) ∧ Takes (Porridge.stir v J n) := by
  induction n <;> simp [Porridge.stir, SlimPot, AmbientSpace, Takes, *]

omit [Digit] in
private lemma thin (t : unitInterval) (a h J : ℝ) (n : ℕ) :
    SlimPot (Porridge.form t a h J n) ∧ Takes (Porridge.form t a h J n) := by
  unfold Porridge.form
  dsimp only
  apply thin_stir <;> simp [SlimPot, Takes, AmbientSpace]

lemma mince [Claims] [Arena.Facts]
    {ε T : ℝ} (he : 0 < ε) (ht : 0 ≤ T) (D : ℝ) (N : ℕ) :
    ∃ a : ℝ, ∀ J : ℝ, a ≤ J →
      ∃ (f : PaddingForm) (s δ : ℝ), 0 < f.coef ∧ 0 < δ ∧ Formed ε T J D N f s δ := by
  obtain ⟨a, t, n, ha, prep⟩ := Claims.prepare he D ⟨T, ht⟩
  refine ⟨a, fun J hJ => ?_⟩
  obtain ⟨s, δ, hδ, pre⟩ := prep J hJ N
  let g := Porridge.form t a T J n
  refine ⟨⟨g, .tile J, (n+1 : ℝ) + g.leaves⟩, s, δ, by dsimp; positivity, hδ, ?_⟩
  intro X Y U _ _ _ _ _ p u hx
  have hL := (CyclicCoordinates.rank_quot p.good_left).trans hx
  have hY := p.rank_le.trans hx
  obtain ⟨dL, bL⟩ := CyclicCoordinates.exists_opt p.L
  obtain ⟨dY, bY⟩ := CyclicCoordinates.exists_opt Y
  obtain ⟨e, he⟩ := Claims.refit p.good_left dL N (bL.trans_le hL)
  obtain ⟨d, hd⟩ := Claims.refit p.good_right dY N (bY.trans_le hY)
  let R := Tray.slots (p.L × p.R) n
  let b := Porridge.pot e d t a T J n
  have form : b.form = g := Porridge.pot_form ..
  obtain ⟨V, _, v, c, layout, vw, vf, cf, eq⟩ := laid b u
  let assoc : (Y × R) × V ⇝ Y × R × V := assocG
  obtain ⟨thin',takes'⟩ := thin t a T J n
  refine ⟨⟨R × V, .tensor (.tile R J) v, .perm assoc c⟩,
    ⟨thin', takes', R, V, inferInstance, inferInstance, b, v, c, form, layout, eq, rfl⟩,
    ⟨?_, ?_, ?_⟩, ?_⟩
  · simp [PaddingForm.anc, vf, form]
  · simp [PaddingForm.form, cf, form]
  · dsimp [R]
    rw [width_prod, vw, form, add_mul, width_prod X]
    apply add_le_add
    · apply (le_add_of_nonneg_left (width_nonneg Y)).trans
      rw [← width_prod]
      apply (Porridge.width_output e d n).trans
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (width_nonneg U)) (by positivity)
    · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (width_nonneg X)) (by positivity)
  · intro A G x hc r hr hw hδ
    have main := pre A G p.good_left p.good_right he hd hc hr hw hδ
    simp only [Pot.eval, eq, SeedExpr.eval, max_eq_left (a.coe_nonneg.trans hJ)]
    have sem : b.eval G (thaw G J x) = _ :=
      Porridge.pot_eval e d t G ht ha hJ n (thaw G J x)
    erw [← run_assoc (thaw G J (p.eval x)) (G.tile R J), dist_run, dist_pack_right, sem]
    exact main

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
