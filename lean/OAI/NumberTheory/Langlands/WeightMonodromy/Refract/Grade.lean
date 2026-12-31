module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Refract.Calibration
import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.ScalarNaturality
import OAI.NumberTheory.Langlands.EN.Env.EnvFinal
import OAI.NumberTheory.Langlands.AbelSbBasic

/-! Exact grading from the chip cell API. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Refract

open EN
open scoped Ac
set_option autoImplicit false

open MT WChip

attribute [local instance] Env.proved
attribute [local instance] Bank.Radial.control Bank.Radial.split

variable {B : Bank} [B.Radial] {p : ℕ} [Fact p.Prime]
  {r : Mode} (O : Optic B p r) {A : Sample p 1} {l : ℕ} {f : Image} {h : ℝ}

public theorem stackInTemp [O.Radial] (hf : WFit r A l f) (hh : 0 ≤ h) (ht : TopLE f h) :
    InTemp h (O.stack A l f) :=
  let g := O.radial.glass_stack A l
  ⟨g.nonneg hf, g.le_c hf hh ht⟩

local notation "S" => B.geo.socket

private theorem trunc [O.Radial] (hf : WFit r A l f) (hh : 0 ≤ h) (ht : TopLE f h)
    (k : ℕ) (q : k ≤ l) (y : Probe B (Stack p k A)) (hy : InTemp h y) :
    Sees y (O.stack A l f).state (Stack.trunc q) ↔ y ≤ O.stack A k f := by
  replace ht : TopLE f (max 0 h) := by rwa [max_eq_right hh]
  simp only [InTemp, Em.c_zero] at hy
  rw [← (S).scan_load h _ hy.1 (by rw [max_eq_right hh]; exact hy.2),
    ← scan_aux O hf ht, ← scan_aux O (hf.truncate q) ht]
  rw [← pull_trunc_aux O q hf ht, (S).scan_le_scan, ← Mor.push_le_iff]
  exact (S).sees_scan h (Stack.trunc q).toAddMonoidHom _ _

variable [O.OK]

public theorem exactGrade (hf : WFit r A l f) (hh : 0 ≤ h) (ht : TopLE f h) :
    Grade O A l f h where
  fit _ q := ⟨hf.truncate q, stackInTemp O (hf.truncate q) hh ht⟩
  trunc := trunc O hf hh ht
  grade i hi := by
    intro g
    have q : 1 ≤ i+1 := by omega
    replace hf := hf.truncate (show i+1 ≤ l from hi)
    have hg : WFit r A 1 g := by simpa using hf.shift q
    have ho : OFit r A g := by simpa only [WFit, stackBudget_one] using hg
    have t := O.laws.glass_plain A
    refine ⟨ho, ht.slide _, ⟨t.nonneg ho, t.le_c ho hh (ht.slide _)⟩, ?_⟩

    let b : (labOf A).Hom (labOf (Stack p 1 A)) :=
      ⟨Stack.start.symm.toRingHom.toAddMonoidHom, trivial⟩
    let e : (labOf (Stack p 1 A)).Hom (labOf A) :=
      ⟨Stack.start.toRingHom.toAddMonoidHom, trivial⟩
    let s : (labOf (Stack p 1 A)).Hom (labOf (Stack p (i+1) A)) :=
      ⟨Stack.shift q, trivial⟩
    have head : (O.plain A g).inverse e 0 = O.stack A 1 g :=
      (pulls_iff ..).mp (O.laws.stack_head _ hg)
    have move : (O.stack A (i+1) f).inverse s 0 = O.stack A 1 g := by
      apply (pulls_iff ..).mp
      simpa using! O.laws.stack_shift A q hf
    have inv : e.comp b = .id _ := ALab.Hom.ext fun _ ↦ Stack.start.apply_symm_apply _
    have eq : (O.stack A (i+1) f).inverse (s.comp b) 0 = O.plain A g := by
      rw [← Em.inverse_inverse, move, ← head, Em.inverse_inverse, inv, Em.inverse_id]
      exact sup_eq_right.mpr (t.nonneg ho)

    intro y hy
    rw [← eq, Em.inverse_le, and_iff_right hy.1]
    rfl

/-- Last-place map used above, in Witt coordinates. -/
public theorem tail_coeff {R : Type} [CommRing R] (p : ℕ) [Fact p.Prime]
    (i : ℕ) (x : R) (j : Fin (i+1)) :
    (Stack.tail p i x).coeff j = if j = Fin.last _ then x else 0 := by
  induction j using Fin.lastCases with
  | last => rw [ite_eq_left rfl]; exact Stack.last_tail ..
  | cast j =>
    rw [ite_eq_right (Fin.castSucc_ne_last _), Stack.tail_eq_snoc,
      Stack.coeff_snoc_castSucc, Stack.coeff_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Refract
