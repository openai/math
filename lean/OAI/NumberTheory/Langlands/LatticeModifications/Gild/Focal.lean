module

public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Lounge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Box

/-!
# Focusing at the return branch of a unary lens
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gild

open Set

open Wall FieldSetup Filigree MulOpposite

/-!
At positive depth there is no ambiguity of returned label-frame:
if a pair even **ends** at the standard vertex through some positive depth
in frame j landing over a given fan map v, there is no other choice of j.
This is before specifying incidence. Hence any formula for the union
can be spelled per branch.
-/

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  (g : Rise l Unit)

/-- Re-coordinate in frame j (left translation by j⁻¹). -/
abbrev through (x : (peak g).Pair) (j : l.J) : (stage g).Strings :=
  (stage g).stringAction.smul (fun _ => j⁻¹) (fun _ => x.string false)

/-- The end lattice agrees with the standard lattice through depth d. -/
def EndAt (y : (stage g).Strings) (d : ℝ) : Prop :=
  Coset.Close (l.field.depth d) (Coset.mk l.field.W 1) ((y ()).lat (Fin.last _))

/-- Branch j, landing at the front at the fixed level away from p,
with a positive-depth end return. -/
structure Hit (v : S.FanMap) (Γ : Set ℝ) (x : (peak g).Pair) (j : l.J) : Prop where
  frame : letI := l.action
    ∃ y ∈ v.front, l.geometry.Blur y (op j • x.label)
  return_pos : ∃ d ∈ Γ, 0 < d ∧ EndAt g (through g x j) d

variable {g}

variable {Γ : Set ℝ} {x : (peak g).Pair} {j j' : l.J} {v w : S.FanMap}

private lemma Hit.step (h : Hit g v Γ x j) (h' : Hit g w Γ x j') :
    j⁻¹ * j' ∈ l.unitK := by
  obtain ⟨d,-,pd,h⟩ := h.return_pos
  obtain ⟨d',-,pd',h'⟩ := h'.return_pos
  replace h := Coset.Close.mono h (l.field.depth_anti (min_le_left d d'))
  replace h' := Coset.Close.mono h' (l.field.depth_anti (min_le_right d d'))
  apply l.field.mem_unit_of_close (lt_min pd pd')
  refine h.trans ?_
  have he := h'.symm.smul (x := l.field.gauge (j⁻¹ * j')) (y := _) (.refl ..)
  let z : (stage g).Strings := fun _ => x.string false
  change Coset.Close _ (l.field.gauge (j⁻¹ * j') • l.field.gauge j'⁻¹ • (z ()).lat _)
    (Coset.mk _ (l.field.gauge (j⁻¹ * j') * 1)) at he
  rw [← mul_smul, ← map_mul, mul_inv_cancel_right,mul_one] at he
  exact he

variable [HaveLocale]

private lemma Hit.atFront (h : Hit g v Γ x j) : letI := l.action
    (v.cart l).At (op j • x.label) 1 := by
  let := l.action
  exact (v.rootLabels_iff l (fun _ => op j • x.label)).mp h.frame

private lemma Hit.atFront_step (h : Hit g v Γ x j) (h' : Hit g w Γ x j') : letI := l.action
    (v.cart l).At (op j' • x.label) (j⁻¹ * j') := by
  let := l.action
  simpa [←mul_smul, ←op_mul] using h.atFront.smul l.geometry_OK (h.step h')

lemma Hit.unique (h : Hit g v Γ x j) (h' : Hit g v Γ x j') : j = j' :=
  letI := l.action
  inv_mul_eq_one.mp ((h.atFront_step h').unique h'.atFront)

lemma Hit.excludes (h : Hit g v Γ x j) (dis : Disjoint v.land w.land) :
    ¬Hit g w Γ x j' := by
  let := l.action
  rw [←v.cart_land l,←w.cart_land l] at dis
  intro h'
  exact disjoint_left.mp dis (h.atFront_step h').mem h'.atFront.mem

variable (g)

/-- Positive-depth plaque reading by incidence criterion P. -/
def reading (P : (stage g).Strings → ℝ → Prop) (Γ : Set ℝ) (D : ℝ)
    (y : (stage g).Strings) : ℝ :=
  sSup (insert 0 {d | d ∈ Γ ∧ 0 < d ∧ d ≤ D ∧ EndAt g y d ∧ P y d})

/-- A plaque-indexed charge reads as specified on each hit, zero off. -/
structure Focus (P : (stage g).Strings → ℝ → Prop) (Γ : Set ℝ)
    (τ : S.FanMap → ℝ → (peak g).Pair → ℝ) : Prop where
  reads (v D x j) : Hit g v Γ x j → τ v D x = reading g P Γ D (through g x j)
  miss (v D x) : (∀ j, ¬Hit g v Γ x j) → τ v D x = 0

variable {g} (L : Lounge g) {D : ℝ}

omit [HaveLocale] in
lemma lounge_toll_le_iff {r : ℝ} :
    L.toll v D x ≤ r ↔ 0 ≤ r ∧ ∀ d, 0 < d → d ≤ D → ∀ j,
      (letI := l.action; ∃ y ∈ v.front, l.geometry.Blur y (op j • x.label)) →
      through g x j ∈ L.W d → d ≤ r := by
  let := (l.setting Unit).action
  erw [Lounge.toll,FanMap.toll,lens_le_iff]
  exact and_congr Iff.rfl ⟨fun h d p q j => h d p q (fun _ => j),
    fun h d p q j => h d p q (j ())⟩

variable {P : (stage g).Strings → ℝ → Prop}

omit [HaveLocale] in
lemma reading_le_iff {r : ℝ} {y : (stage g).Strings} :
    reading g P Γ D y ≤ r ↔ 0 ≤ r ∧
      ∀ d ∈ Γ, 0 < d → d ≤ D → EndAt g y d ∧ P y d → d ≤ r := by
  rw [reading, csSup_le_iff]
  · rw [forall_mem_insert]
    simp only [mem_ofPred_eq, and_imp]
  · refine ⟨max 0 D, ?_⟩
    rintro d (rfl|⟨_,_,hd,_⟩)
    · exact le_max_left ..
    · exact hd.trans (le_max_right ..)
  · exact ⟨0,mem_insert ..⟩

lemma focus_of_iff (dense : Dense Γ) (anti : AntitoneOn L.W (Ioi 0))
    (eqn : ∀ y d, 0 < d → (y ∈ L.W d ↔ EndAt g y d ∧ P y d)) :
    Focus g P Γ L.toll := by
  have aux (v D x r) : L.toll v D x ≤ r ↔
      0 ≤ r ∧ ∀ j, Hit g v Γ x j → reading g P Γ D (through g x j) ≤ r := by
    rw [lounge_toll_le_iff]
    constructor
    · rintro ⟨pos,h⟩
      refine ⟨pos,fun j hit => reading_le_iff.mpr ⟨pos,fun d _ p q hd =>
        h d p q j hit.frame ((eqn _ _ p).mpr hd)⟩⟩
    · rintro ⟨pos,h⟩
      refine ⟨pos, ?_⟩
      intro d p q j fr hd
      by_contra! gt
      obtain ⟨e,he,a,b⟩ := dense.exists_between gt
      have pe := pos.trans_lt a
      have w := (eqn _ _ pe).mp (anti pe p b.le hd)
      exact a.not_ge ((reading_le_iff.mp (h j ⟨fr,e,he,pe,w.1⟩)).2 e he pe (b.le.trans q) w)
  constructor
  · intro v D x j h
    apply le_antisymm
    · refine (aux ..).mpr ⟨(reading_le_iff.mp le_rfl).1,?_⟩
      intro j' h'
      rw [h'.unique h]
    · exact ((aux ..).mp le_rfl).2 j h
  · intro v D x h
    exact le_antisymm ((aux ..).mpr ⟨le_rfl,fun j hit => (h j hit).elim⟩) (((aux ..).mp le_rfl).1)

omit [HaveLocale] in
lemma reading_miss
    (fr : letI := l.action; ∃ y ∈ v.front, l.geometry.Blur y (op j • x.label))
    (no : ¬Hit g v Γ x j) :
    reading g P Γ D (through g x j) = 0 :=
  le_antisymm
    (reading_le_iff.mpr ⟨le_rfl,fun d hd p _ h => (no ⟨fr,d,hd,p,h.1⟩).elim⟩)
    (reading_le_iff.mp le_rfl).1

end OAI.NumberTheory.Langlands.LatticeModifications.Gild
