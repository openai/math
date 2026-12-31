module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Rep
public import OAI.NumberTheory.Langlands.WinSb

/-!
Padding and universal property via factorization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}
variable {H K M : ℝ}

theorem Increment.pad (hK : 0 ≤ K) (le : K ≤ H) :
    Increment H K (dotOne (A := Option A) none (H-K)) :=
  ⟨dot_nonneg _ (sub_nonneg.mpr le), hK, by rw [width_dot]; ring⟩

theorem Increment.sole {x : Option A → ℝ} (hx : Increment H K x) (hr : Right x) :
    x = dotOne none (H-K) := by
  have e : x = dotOne none (x none) := by
    funext i
    cases i with
    | none => exact (dot_self ..).symm
    | some i => rw [hr i, dot_ne _ _ (by simp)]
  have v := hx.eq
  rw [e, width_dot] at v
  rwa [v, add_sub_cancel_left]

variable {w : ℝ} {J : Band Y}

namespace Store

variable (L : Store P s g)
include L

theorem pad_self (hH : 0 ≤ H) : P.pad H H = aid _ := by
  rw [Slabs.pad, sub_self, dot_zero]
  exact Mor.seg_ext fun a b => (L.sl.action a b).self hH

theorem pad_trans (h : 0 ≤ M) (k : M ≤ K) (l : K ≤ H) :
    P.pad H K ≫ₐ P.pad K M = P.pad H M := by
  unfold Slabs.pad
  rw [L.trans (.pad (h.trans k) l) (.pad h k), ← dot_add, sub_add_sub_cancel]

theorem pad_range (hK : 0 ≤ K) (le : K ≤ H) (hw : 0 ≤ w) (hJ : s.Fits J) (a b) :
    ((P.pad H K).seg a b).push (g H w J a b) = g K w J a b :=
  (L.step (.pad hK le)).onto (s.here_right (fun _ => dot_ne _ _ (by simp))) hw hJ a b

end Store

omit [Fintype A]

omit [Measured C] in
/-- Equality into a subobject can be tested after projection
if it remains embedded by projection. -/
theorem detect {W X Y Z : C} {j : Mor X Y} {p : Mor Y Z}
    (m : (j ≫ₐ p).Monic) (f : Mor W Y) (h : Mor W X)
    (range : f.range ≤ j.range) (eq : h ≫ₐ j ≫ₐ p = f ≫ₐ p) :
    h ≫ₐ j = f := by
  obtain ⟨t, rfl⟩ := m.of_seq.exists_lift f range
  rw [m.cancel.mp (eq.trans (Mor.seq_assoc ..))]

namespace Rep

variable {X : Win C} {e : ∀ H, Mor X (P.slab H)} (r : Rep s g w J X e)
include r

theorem pad_seg (hK : 0 ≤ K) (le : K ≤ H) (a b) :
    (e H).seg a b ≫ₐ (P.pad H K).seg a b = (e K).seg a b :=
  congrArg (fun f => Mor.seg f a b) (r.pad hK le)

theorem win_monic (wide : w*s.L ≤ H) : (e H).Monic :=
  (Win.monic_iff _).mpr (r.monic wide)

theorem factor_seg {Z : C} {a b}
    (f : ∀ H, Mor Z (P.slab H a b))
    (range : ∀ {H}, 0 ≤ H → (f H).range ≤ g H w J a b)
    (pad : ∀ {H K}, 0 ≤ K → K ≤ H → f H ≫ₐ (P.pad H K).seg a b = f K) :
    ∃ h, ∀ ⦃H⦄, 0 ≤ H → h ≫ₐ (e H).seg a b = f H := by
  have range' {H} (hH : 0 ≤ H) : (f H).range ≤ ((e H).seg a b).range := by
    rw [r.range hH]
    exact range hH
  obtain ⟨h, eq⟩ := (r.monic le_rfl a b).exists_lift _ (range' r.nonneg)
  refine ⟨h, fun H hH => ?_⟩
  rcases le_total H (w*s.L) with le|le
  · rw [← r.pad_seg hH le, ← Mor.seq_assoc, eq, pad hH le]
  · have p := r.pad_seg r.nonneg le a b
    refine detect (p.symm ▸ r.monic le_rfl a b) _ _ (range' hH) ?_
    rw [p, eq, pad r.nonneg le]

theorem factor {Z : Win C} (f : ∀ H, Mor Z (P.slab H))
    (range : ∀ {H}, 0 ≤ H → ∀ a b, ((f H).seg a b).range ≤ g H w J a b)
    (pad : ∀ {H K}, 0 ≤ K → K ≤ H → f H ≫ₐ P.pad H K = f K) :
    ∃ h, ∀ ⦃H⦄, 0 ≤ H → h ≫ₐ e H = f H := by
  choose h eq using fun a b => r.factor_seg (fun H => (f H).seg a b)
    (fun hH => range hH a b) (fun hK le => congrArg (fun t => Mor.seg t a b) (pad hK le))
  refine ⟨Win.mkMor h ?_, fun _ hH => Mor.seg_ext fun a b => eq a b hH⟩
  intro a b c d ac bd
  apply (r.monic le_rfl c d).cancel.mp
  rw [Mor.seq_assoc, eq _ _ r.nonneg, Mor.seq_assoc, Mor.seg_nat (e _) ac bd,
    ← Mor.seq_assoc, eq _ _ r.nonneg, Mor.seg_nat _ ac bd]

end Rep
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
