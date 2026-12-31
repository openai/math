module

public import OAI.NumberTheory.Langlands.ELength
public import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Extended gap

The extended gap between subobjects of X measures the quotient (S+T)/T.
Unlike subtracting lengths, it works in the unbounded case, and has good
functoriality. The symmetrization is an extended (pseudo)metric.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Length

open scoped Ac ENNReal

variable {C : Ac} [Abel C] (ℓ : Length C ℝ≥0∞) {X Y : C}

section Gap

theorem eGap_eq_sb (S T : Sb X) : ℓ.eGap S T = ℓ.sb (T.proj.push S) :=
  ℓ.rk_incl_seq ..

theorem eGap_add_sb (S T : Sb X) :
    ℓ.eGap S T + ℓ.sb (S ⊓ T) = ℓ.sb S := by
  rw [eGap_eq_sb]
  simpa only [Sb.ker_proj] using ℓ.sb_push_add T.proj S

@[simp] theorem eGap_bot (S : Sb X) : ℓ.eGap S ⊥ = ℓ.sb S := by
  simpa using ℓ.eGap_add_sb S ⊥

@[simp] theorem eGap_top_left (S : Sb X) : ℓ.eGap ⊤ S = ℓ S.quot := by
  rw [eGap_eq_sb, Mor.push_top, S.proj_epic.range, sb_top]

theorem eGap_of_le {S T : Sb X} (h : S ≤ T) : ℓ.eGap S T = 0 := by
  have : T.proj.push S ≤ ⊥ := Mor.push_le_iff.mpr (by simpa using h)
  rw [eGap_eq_sb, le_bot_iff.mp this, sb_bot]

@[simp] theorem eGap_self (S : Sb X) : ℓ.eGap S S = 0 := ℓ.eGap_of_le le_rfl

theorem Faithful.eGap_eq_zero {ℓ : Length C ℝ≥0∞} (h : ℓ.Faithful)
    {S T : Sb X} : ℓ.eGap S T = 0 ↔ S ≤ T := by
  rw [eGap, h.rk_eq_zero, ← Mor.range_le_ker_iff, Sb.range_incl, Sb.ker_proj]

theorem eGap_push_eq_rk (f : Mor X Y) (S : Sb X) (T : Sb Y) :
    ℓ.eGap (f.push S) T = ℓ.rk (S.incl ≫ₐ f ≫ₐ T.proj) := by
  rw [rk_incl_seq, Mor.seq_push, eGap_eq_sb]

theorem eGap_gc (f : Mor X Y) (S : Sb X) (T : Sb Y) :
    ℓ.eGap (f.push S) T = ℓ.eGap S (f.pull T) := by
  rw [eGap_push_eq_rk, eGap, rk_eq_quot_ker, rk_eq_quot_ker]
  simp only [Mor.ker_seq, Sb.ker_proj]

theorem eGap_mono_left {R S : Sb X} (h : R ≤ S) (T : Sb X) :
    ℓ.eGap R T ≤ ℓ.eGap S T := by
  rw [eGap_eq_sb, eGap_eq_sb]
  exact ℓ.sb_mono (T.proj.push_mono h)

theorem eGap_anti_right (R : Sb X) {S T : Sb X} (h : S ≤ T) :
    ℓ.eGap R T ≤ ℓ.eGap R S := by
  apply ℓ.rk_le_of_ker_le
  simp only [Mor.ker_seq, Sb.ker_proj]
  exact R.incl.pull_mono h

theorem eGap_push (f : Mor X Y) (S T : Sb X) :
    ℓ.eGap (f.push S) (f.push T) ≤ ℓ.eGap S T := by
  rw [eGap_gc]
  exact ℓ.eGap_anti_right _ (Mor.push_le_iff.mp le_rfl)

theorem eGap_pull (f : Mor X Y) (S T : Sb Y) :
    ℓ.eGap (f.pull S) (f.pull T) ≤ ℓ.eGap S T := by
  rw [← eGap_gc]
  exact ℓ.eGap_mono_left (Mor.push_le_iff.mpr le_rfl) _

theorem eGap_sup_left (R : Sb X) {S T : Sb X} (h : S ≤ T) :
    ℓ.eGap (R ⊔ S) T = ℓ.eGap R T := by
  have : T.proj.push S ≤ ⊥ := Mor.push_le_iff.mpr (by simpa using h)
  rw [eGap_eq_sb, Mor.push_sup, le_bot_iff.mp this, sup_bot_eq, ← eGap_eq_sb]

theorem eGap_inf_right {R : Sb X} (S : Sb X) {T : Sb X} (h : R ≤ T) :
    ℓ.eGap R (S ⊓ T) = ℓ.eGap R S := by
  have : ⊤ ≤ R.incl.pull T := Mor.push_le_iff.mp (by simpa using h)
  rw [eGap, eGap, rk_eq_quot_ker, rk_eq_quot_ker]
  simp only [Mor.ker_seq, Sb.ker_proj, Mor.pull_inf, top_le_iff.mp this, inf_top_eq]

theorem eGap_chain {R S T : Sb X} (hrs : S ≤ R) (hst : T ≤ S) :
    ℓ.eGap R S + ℓ.eGap S T = ℓ.eGap R T := by
  have := ℓ.eGap_add_sb (T.proj.push R) (T.proj.push S)
  rw [inf_eq_right.mpr (T.proj.push_mono hrs), ← eGap_eq_sb, ← eGap_eq_sb,
    eGap_gc, Mor.pull_push, Sb.ker_proj, sup_eq_left.mpr hst] at this
  exact this

theorem sb_le_eGap_add (S T : Sb X) : ℓ.sb S ≤ ℓ.eGap S T + ℓ.sb T := by
  rw [← ℓ.eGap_add_sb S T]
  exact add_le_add le_rfl (ℓ.sb_mono inf_le_right)

theorem eGap_triangle (R S T : Sb X) :
    ℓ.eGap R T ≤ ℓ.eGap R S + ℓ.eGap S T := by
  calc
    _ = ℓ.sb (T.proj.push R) := ℓ.eGap_eq_sb ..
    _ ≤ _ := ℓ.sb_le_eGap_add _ (T.proj.push S)
    _ ≤ _ := add_le_add (ℓ.eGap_push ..) (ℓ.eGap_eq_sb S T).ge

theorem eGap_sup (R S T : Sb X) :
    ℓ.eGap (R ⊔ T) (S ⊔ T) ≤ ℓ.eGap R S := by
  rw [eGap_sup_left _ _ le_sup_right]
  exact ℓ.eGap_anti_right _ le_sup_left

theorem eGap_inf (R S T : Sb X) :
    ℓ.eGap (R ⊓ T) (S ⊓ T) ≤ ℓ.eGap R S := by
  rw [eGap_inf_right _ _ inf_le_right]
  exact ℓ.eGap_mono_left inf_le_left _

end Gap

section Dist

theorem sbEDist_comm (S T : Sb X) : ℓ.sbEDist S T = ℓ.sbEDist T S := add_comm ..

@[simp] theorem sbEDist_self (S : Sb X) : ℓ.sbEDist S S = 0 := by simp [sbEDist]

theorem sbEDist_of_le {S T : Sb X} (h : T ≤ S) :
    ℓ.sbEDist S T = ℓ.eGap S T := by
  rw [sbEDist, ℓ.eGap_of_le h, add_zero]

theorem eGap_le_sbEDist (S T : Sb X) : ℓ.eGap S T ≤ ℓ.sbEDist S T :=
  le_self_add

theorem sbEDist_eq_eGap (S T : Sb X) :
    ℓ.sbEDist S T = ℓ.eGap (S ⊔ T) (S ⊓ T) := by
  rw [← ℓ.eGap_chain (show T ≤ S ⊔ T from le_sup_right) (show S ⊓ T ≤ T from inf_le_right),
    eGap_sup_left _ _ le_rfl, eGap_inf_right _ _ le_rfl, sbEDist]

theorem Faithful.sbEDist_eq_zero {ℓ : Length C ℝ≥0∞} (h : ℓ.Faithful)
    {S T : Sb X} : ℓ.sbEDist S T = 0 ↔ S = T := by
  rw [sbEDist, add_eq_zero, h.eGap_eq_zero, h.eGap_eq_zero, le_antisymm_iff.symm]

theorem sbEDist_triangle (R S T : Sb X) :
    ℓ.sbEDist R T ≤ ℓ.sbEDist R S + ℓ.sbEDist S T := by
  apply (add_le_add (ℓ.eGap_triangle R S T) (ℓ.eGap_triangle T S R)).trans_eq
  rw [add_comm (ℓ.eGap T S), add_add_add_comm, sbEDist, sbEDist]

theorem sbEDist_push (f : Mor X Y) (S T : Sb X) :
    ℓ.sbEDist (f.push S) (f.push T) ≤ ℓ.sbEDist S T :=
  add_le_add (ℓ.eGap_push ..) (ℓ.eGap_push ..)

theorem sbEDist_pull (f : Mor X Y) (S T : Sb Y) :
    ℓ.sbEDist (f.pull S) (f.pull T) ≤ ℓ.sbEDist S T :=
  add_le_add (ℓ.eGap_pull ..) (ℓ.eGap_pull ..)

theorem sbEDist_sup (R S T : Sb X) :
    ℓ.sbEDist (R ⊔ T) (S ⊔ T) ≤ ℓ.sbEDist R S :=
  add_le_add (ℓ.eGap_sup ..) (ℓ.eGap_sup ..)

theorem sbEDist_inf (R S T : Sb X) :
    ℓ.sbEDist (R ⊓ T) (S ⊓ T) ≤ ℓ.sbEDist R S :=
  add_le_add (ℓ.eGap_inf ..) (ℓ.eGap_inf ..)

end Dist

section Real

variable (k : Length C ℝ)

theorem en_sb (S : Sb X) : k.en.sb S = ENNReal.ofReal (k.sb S) := rfl

theorem en_rk (f : Mor X Y) : k.en.rk f = ENNReal.ofReal (k.rk f) := rfl

theorem en_eGap (S T : Sb X) :
    k.en.eGap S T = ENNReal.ofReal (k.sb S - k.sb (S ⊓ T)) := by
  have : k.sb (T.proj.push S) = k.sb S - k.sb (S ⊓ T) := by
    rw [eq_sub_iff_add_eq]
    simpa only [Sb.ker_proj] using k.sb_push_add T.proj S
  rw [eGap_eq_sb, en_sb, this]

theorem en_sbEDist (S T : Sb X) :
    k.en.sbEDist S T = ENNReal.ofReal (k.sbDist S T) := by
  rw [sbEDist_eq_eGap, en_eGap,
    inf_eq_right.mpr (inf_le_left.trans le_sup_left), sbDist]

private theorem basis {p : (ℝ → Prop) → Prop} (hp : Monotone p) :
    (∀ ε > 0, p (fun r => ENNReal.ofReal r < ε)) ↔ ∀ ε > 0, p (fun r => r < ε) := by
  constructor
  · intro h ε hε
    simpa only [ENNReal.ofReal_lt_ofReal_iff hε] using h _ (ENNReal.ofReal_pos.mpr hε)
  intro h ε hε
  obtain ⟨δ, hδ, hδε⟩ := exists_between hε
  have hδ' := (lt_of_lt_of_le hδε le_top).ne
  have pos : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδ'
  refine hp ?_ (h _ pos)
  intro r hr
  exact lt_trans (by simpa [ENNReal.ofReal_toReal hδ'] using
    (ENNReal.ofReal_lt_ofReal_iff pos).mpr hr) hδε

theorem en_eComplete : k.en.EComplete ↔ k.Complete := by
  simp only [EComplete, Complete, en_sbEDist]
  refine forall_congr' fun X => forall_congr' fun s => imp_congr ?_ (exists_congr fun S => ?_)
  · refine basis (p := fun P => ∃ N, ∀ i ≥ N, ∀ j ≥ N, P (k.sbDist (s i) (s j))) ?_
    rintro _ _ h ⟨N, hN⟩
    exact ⟨N, fun _ hi _ hj => h _ (hN _ hi _ hj)⟩
  · refine basis (p := fun P => ∃ N, ∀ i ≥ N, P (k.sbDist (s i) S)) ?_
    rintro _ _ h ⟨N, hN⟩
    exact ⟨N, fun _ hi => h _ (hN _ hi)⟩

theorem toReal_complete (h : ∀ X, ℓ X ≠ ⊤) :
    (ℓ.toReal h).Complete ↔ ℓ.EComplete := by
  rw [← en_eComplete, en_toReal]

end Real

end OAI.NumberTheory.Langlands.Length
