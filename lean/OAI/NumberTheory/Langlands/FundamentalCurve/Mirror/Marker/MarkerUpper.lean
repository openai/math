module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.MarkerSurface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Marker.Turn.MarkerTurn
public import OAI.NumberTheory.Langlands.ED.Code.Grid

/-!
# Upper bound saturation

To diagonalize B, pull back by an integral matrix with determinant a=B₀₀.
Use a² distinct translated copies indexed by a-torsion; all embedded words
satisfy the same row and column laws while distinguished by deck characters.
The entire sum injects on a grid of size a × (a det B).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED ED.Torsion ED.Code
open scoped Ac Space Matrix

namespace Marker

variable [Division] [TorsionData] [Phases]
variable {C : Ac.{0}} [Abel C] [Space C] {X : C} {n : Type}
variable {A : Curves n X} {p : n → ℤ} {d : ℤ} {u : P} {f : P → El X}

lemma Line.zero : Line A p d u 0 where
  mem _ := Tape.zero_mem _
  scalar _ l := by
    simp; exact Submodule.zero_mem _

lemma Line.add {g} (hf : Line A p d u f) (hg : Line A p d u g) :
    Line A p d u (f+g) where
  mem hp := Tape.add_mem _ (hf.mem hp) (hg.mem hp)
  scalar hp l := by
    simp; exact Submodule.add_mem _ (hf.scalar hp l) (hg.scalar hp l)

lemma Line.smul (hf : Line A p d u f) (c : K0) : Line A p d u (c • f) where
  mem hp := tape_smul _ _ (hf.mem hp)
  scalar hp l := by
    simp; exact Submodule.smul_mem _ _ (hf.scalar hp l)

lemma line_sum {I : Type} [Fintype I] {g : I → P → El X}
    (h : ∀ i, Line A p d u (g i)) : Line A p d u (∑ i, g i) :=
  Finset.sum_induction _ _ (fun _ _ => Line.add) Line.zero (fun i _ => h i)

variable {W : Range n}

lemma Line.deck (hf : Line A p d u f) (h : High W A) (hw : p ≠ 0 → W p d)
    (s) {l} (hl : Period l) :
    f (s+l) = multiplier d u l s • f s := by
  by_cases hp : p = 0
  · refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K0 _).mp (fun φ => ?_))
    rw [map_sub,sub_eq_zero,map_smul]
    exact (mem_code.mp (hf.scalar hp φ)).1 s l hl
  · exact h.deck hp (hw hp) (hf.mem hp) s hl

variable [UnaryLaws]

lemma Line.phase (hf : Line A p d u f) (h : High W A) (hw : p ≠ 0 → W p d)
    {l} (hl : Period l) :
    Line A p d (u+l) (fun s => phase l s • f s) where
  mem hp := h.period hp (hw hp) (hf.mem hp) hl
  scalar hp φ := by
    have he := code_phase (hf.scalar hp φ) hl
    rw [mul_comm] at he
    simp; exact he

lemma High.detect (h : High W A) (hw : p ≠ 0 → W p d) (hd : 0 < d) :
    ∃ t : Fin d.toNat → P, ∀ f, Line A p d 0 f → (∀ i, f (t i) = 0) → f = 0 := by
  have : NeZero d.toNat := ⟨by omega⟩
  obtain ⟨t,ht,hs⟩ := exists_generic_sum (Fin d.toNat) gen_not_period
  have hc : d = Fintype.card (Fin d.toNat) := by simp [hd.le]
  refine ⟨t,fun f hf hz => ?_⟩
  by_cases hp : p = 0
  · funext s
    apply (Module.forall_dual_apply_eq_zero_iff K0 _).mp
    intro φ
    have e : (⟨_,hf.scalar hp φ⟩ : code d 0) = 0 := by
      apply (eval_injective_iff 0 ht hc).mpr (by simpa using hs)
      funext i
      simp [hz]
    exact congrArg (fun f : code d 0 => f.val s) e
  · exact Perfect.ext (h.perfect hp (hw hp) 0) hc ht (hf.mem hp) (Tape.zero_mem _) hz

open Turn

variable {L : Rows₂ n} {B : W₂} {S : Tape Square X}
  (h : High W A) (hs : Section A L B S) (hb : B.IsSymm) (hp : Positive B)
  (hw : ∀ p ≠ 0, L *ᵥ p ≠ 0 → W (L *ᵥ p) (deg B p))

omit [UnaryLaws] in
lemma plot_row (hs : Section A L B S) {f} (hf : f ∈ S) (η t) :
    Line A (L *ᵥ r) (deg B r) 0 (fun s => plot B η f s t) := by
  have e := hs _ r_ne (w B η 0 t) f hf
  simp only [twist_r,row] at e
  exact e.smul _

include h hs hb hp hw in
lemma plot_col {f} (hf : f ∈ S) {η} (hη : Period ((B 0 0:P)*η)) (s) :
    Line A (L *ᵥ q B) (deg B (q B)) 0 (plot B η f s) := by
  have hq := q_ne (B := B) (by simpa [deg_r] using (hp.2 _ r_ne).ne')
  have e := hs _ hq (w B η s 0) f hf
  simp only [twist_q hb hp.1.ne',col] at e
  unfold plot
  simpa only [add_neg_cancel,neg_mul] using e.phase h (hw _ hq) hη.neg

omit [UnaryLaws] in
include h hs hw in
lemma deckLaw {f} (hf : f ∈ S) : DeckLaw B f := by
  intro x l hl
  simpa [along_zero] using (hs _ b_ne x f hf).deck h (hw _ b_ne) 0 hl

variable [PhaseLaws]

include h hs hb hp hw in
lemma plot_grid {ι : Type} [Fintype ι] {η : ι → P} (hi : Function.Injective (red ∘ η))
    (he : ∀ i, Period ((B 0 0:P)*η i)) :
    ∃ s : Fin (deg B r).toNat → P, ∃ t : Fin (deg B (q B)).toNat → P,
      ∀ f : ι → Square → El X, (∀ i, f i ∈ S) →
        (∀ j k, ∑ i, plot B (η i) (f i) (s j) (t k) = 0) →
        ∀ i, f i = 0 := by
  have ha : B 0 0 ≠ 0 := by simpa [deg_r] using (hp.2 _ r_ne).ne'
  obtain ⟨s,h₁⟩ := h.detect (hw _ r_ne) (hp.2 _ r_ne)
  obtain ⟨t,h₂⟩ := h.detect (hw _ (q_ne ha)) (hp.2 _ (q_ne ha))
  refine ⟨s,t,fun f hf hz => inject ha hp.1.ne' hi (fun i => deckLaw h hs hw (hf i)) ?_⟩
  have hz₁ (x) (k) : ∑ i, plot B (η i) (f i) x (t k) = 0 := by
    simpa [Finset.sum_apply] using congrFun (h₁ _
      (line_sum (fun i => plot_row hs (hf i) (η i) (t k))) (by simp [Finset.sum_apply,hz])) x
  funext x
  rw [Finset.sum_apply]
  exact h₂ _ (line_sum (fun i => plot_col h hs hb hp hw (hf i) (he i) x))
    (by simp [Finset.sum_apply,hz₁])

include h hs hb hp hw in
lemma plot_monic {ι : Type} [Fintype ι] {η : ι → P} (hi : Function.Injective (red ∘ η))
    (he : ∀ i, Period ((B 0 0:P)*η i)) :
    ∃ u : Mor (bipro fun _ : ι => S.src)
      (bipro fun _ : Fin (deg B r).toNat × Fin (deg B (q B)).toNat => X), u.Monic := by
  obtain ⟨s,t,hg⟩ := plot_grid h hs hb hp hw hi he
  refine ⟨bipro.matrix (fun j i => phase (-(B 0 0:P)*η i) (t j.2) •
    S.val (w B (η i) (s j.1) (t j.2))), Mor.monic_iff.mpr (fun x hx => ?_)⟩
  rw [bipro.matrix_apply,bipro.tuple_eq_zero] at hx
  have hh := hg _ (fun i => S.read_mem (bipro.proj (fun _ => S.src) i x)) (fun j k => by
    simpa [plot,Tape.read] using hx (j,k))
  exact bipro.el_ext (fun i => S.read_injective (by simp [hh]))

include h hs hb hp hw in
theorem mass_upper [Measured C] :
    S.mass ≤ (B.det : ℝ) * len C X := by
  have ha : 0 < B 0 0 := by simpa [deg_r] using hp.2 _ r_ne
  have : NeZero (B 0 0) := ⟨ha.ne'⟩
  obtain ⟨u,hu⟩ := plot_monic h hs hb hp hw (grid_injective (n := B 0 0) 0)
    (fun _ => red_eq_zero.mp (by rw [grid_red_mul,map_zero]))
  have he := (len C).monic_le hu
  have hc : (Fintype.card (Grid (B 0 0)):ℝ) = (B 0 0:ℝ)^2 := by exact_mod_cast grid_card
  simp only [Length.apply_bipro, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    deg_r, deg_q, hc] at he
  have aux {z : ℤ} (hz : 0 < z) : (z.toNat:ℝ) = z := by exact_mod_cast Int.toNat_of_nonneg hz.le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Nat.cast_mul,aux ha,
    aux (mul_pos ha hp.1),Int.cast_mul] at he
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (show (0:ℝ) < B 0 0 by exact_mod_cast ha))
  refine he.trans (le_of_eq ?_)
  ring

end Marker

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
