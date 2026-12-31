module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Stand
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Family

/-! Analytic families of ledger trajectories. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
open Tori Scope

variable {p : Nat.Primes} {Z : Type} (r : Subring (Z → FrameC p))
local notation "U" => (FrameC p)ˣ
local notation "I" => (Z → (FrameC p)ˣ)

/-- Units regular together with their inverses, with constant residue. -/
def regular : Subgroup I where
  carrier := {x |
    (fun s => (x s).val) ∈ r ∧
    (fun s => ((x s)⁻¹).val) ∈ r ∧
    ∀ s t, red (x s) = red (x t)}
  one_mem' := ⟨r.one_mem, by simp only [Pi.one_apply, inv_one]; exact r.one_mem, fun _ _ => rfl⟩
  mul_mem' {x y} hx hy := by
    refine ⟨r.mul_mem hx.1 hy.1, ?_, fun s t => ?_⟩
    · simp only [Pi.mul_apply, mul_inv]
      exact r.mul_mem hx.2.1 hy.2.1
    · simp only [Pi.mul_apply, map_mul, hx.2.2 s t, hy.2.2 s t]
  inv_mem' {x} hx := by
    refine ⟨hx.2.1, ?_, fun s t => ?_⟩
    · simpa using hx.1
    · simp [hx.2.2 s t]

variable {r} (hr : UniformRing r)
include hr

lemma reg_sustains : Sustains (regular r) where
  fixed _ := ⟨hr.const _, hr.const _, fun _ _ => rfl⟩
  closed x h := by
    refine ⟨hr.closed _ ?_, hr.closed _ ?_, ?_⟩
    · intro d
      obtain ⟨y,hy,e⟩ := h (d / Digit.logP p)
      exact ⟨_,hy.1, fun s => trim_iff.mp (e s)⟩
    · intro d
      obtain ⟨y,hy,e⟩ := h (d / Digit.logP p)
      refine ⟨_,hy.2.1, fun s => ?_⟩
      apply trim_iff.mp
      rw [map_inv, map_inv, e]
    · intro s t
      obtain ⟨y,hy,e⟩ := h 1
      have he (s) : red (x s) = red (y s) := by
        ext
        exact sub_eq_zero.mp (by
          have := Witt.Frame.red_eq_zero zero_lt_one (trim_iff.mp (e s))
          rwa [map_sub] at this)
      rw [he, he, hy.2.2 s t]

lemma reg_high {x : I} (hx : (fun s => (x s).val) ∈ r)
    (hy : (fun s => ((x s)⁻¹).val) ∈ r)
    {e : ℝ} (he : 0 < e) (hp : ∀ s, pale e (x s)) :
    x ∈ high (regular r) 0 := by
  intro k _
  refine ⟨?_, ?_, fun s t => ?_⟩
  · simp_rw [FF_ft]
    exact hr.turn hx k
  · simp_rw [←map_inv, FF_ft]
    exact hr.turn hy k
  · have hm : trim e (x s) = trim e (x t) := (hp s).trans (hp t).symm
    ext
    exact sub_eq_zero.mp (by
      have := Witt.Frame.red_eq_zero
        (mul_pos (zpow_pos (by exact_mod_cast p.property.pos) k) he)
        (trim_iff.mp ((trim_FF_zpow k).mpr hm))
      rwa [map_sub] at this)

lemma diag_regular {ι : Type} [Fintype ι] [DecidableEq ι]
    (x : Z → ι → U) (hx : ∀ i, (fun s => x s i) ∈ regular r) :
    Regular r (fun s => gdiag (x s)) where
  val i j := by
    simp only [val_gdiag, Matrix.diagonal_apply]
    split_ifs
    · exact (hx i).1
    · exact hr.const _
  inv i j := by
    simp only [←map_inv, val_gdiag, Matrix.diagonal_apply]
    split_ifs
    · exact (hx i).2.1
    · exact hr.const _
  red s t := by
    rw [map_gdiag, map_gdiag]
    congr 1
    funext i
    exact (hx i).2.2 s t

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {l : S.Scope p} {J : Type} {L : S.Ledger J} (T : l.Stop J)
variable {B : Finset Nat.Primes} (z : Z → S.Leg → (FrameC p)ˣ)
variable [DiagLaw] [DiagApprox]

theorem track_regular [ReflexLaws]
    {e : ℝ} (he : 0 < e) (hz : ∀ s i, pale e (z s i))
    (hp : ∀ i, (fun s => (z s i).val) ∈ r)
    (hn : ∀ i, (fun s => ((z s i)⁻¹).val) ∈ r)
    (hok : L.OK B) (hf : Refracts l) (hl : FamilyLaw l)
    {d d'} (hat : L.At T d d') (j : ℝ) :
    let M := fun u s => ((L.track T d d' (z s)).shift j).M u
    StepOn M (Digit.slit p) ∧ ∀ u, Regular r (M u) := by
  intro M
  have h : Notes (regular r) 0 z :=
    ⟨⟨e,he,hz⟩, fun i => reg_high hr (hp i) (hn i) he (fun s => hz s i)⟩
  let tags s : S.clock.Panel → U := Sum.elim (z s) (fun _ => pu)
  let X s := L.stand T (tags s) 1
  have hs (s) : (X s).path d' none j = (L.track T d d' (z s)).shift j :=
    stand_path T (tags s) 1 hf hok (h.clean s) hat _
  have hh : Family r X := by
    constructor
    · exact fun _ _ => rfl
    · refine ⟨e * Digit.logP p, mul_pos he (Digit.logP_pos _), fun s i => ?_⟩
      have : pale e (tags s i) := by
        cases i
        · exact hz s _
        · rfl
      unfold Fr.ideal
      rw [mul_div_cancel_right₀ _ (Digit.logP_pos _).ne', ← pu_val]
      exact trim_iff.mp this
    · rintro (i|i)
      · exact hp i
      · exact hr.const _
    · intro v σ
      apply diag_regular hr
      intro i
      have := audible (path_high (reg_sustains hr) T h hok v σ i) (le_refl 0)
      simp only [zpow_zero, MulAut.one_apply] at this
      exact this
    · exact fun _ => ⟨fun _ _ => hr.const _, fun _ _ => hr.const _, fun _ _ => rfl⟩
  have hM : M = fun u s => ((X s).path d' none j).M u := by funext; rw [hs]
  rw [hM]
  exact (hl hr hh d' none j).2

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
