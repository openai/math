module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AbelSbBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World

/-! One-sided defect in the unbounded fog. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
open scoped ENNReal
variable [Serre.Available.{0}] {I : Type} {g : Fog I} {X Y : g.world}
    {S T U : Sb X}

/-- Cost of defect. -/
def error (S T : Sb X) := g.ν (S.defect T)

lemma error_zero : error S T = 0 ↔ S ≤ T := by
  rw [error, Fog.ν_eq_zero, Fog.le_iff_defect]

variable {Z : g.world}

lemma cost_of_test (f : Mor Y X) (k : Mor Y Z) (e : f.Epic) (h : k.ker ≤ f.ker) :
    g.ν X ≤ g.ν Z := by
  have t : k.factor.ker ≤ f.ker := by simpa only [Mor.ker_factor] using h
  refine le_trans ?_ (g.ν_monic k.range.incl_monic)
  apply g.ν_epic (f := k.factor_epic.desc f t)
  apply Mor.Epic.of_seq (f := k.factor)
  rw [Mor.Epic.seq_desc]
  exact e

lemma exists_report (T : Sb X) (f : Mor Y X) (h : f.range ≤ S) :
    ∃ p : Mor Y (S.defect T), p.ker = f.pull T ∧ (f.range = S → p.Epic) := by
  have u : (f ≫ₐ T.proj).range ≤ T.proj.push S := by
    rw [Mor.range_seq]
    exact Mor.push_mono _ h
  unfold Sb.defect
  refine ⟨(T.proj.push S).lift _ u, ?_, ?_⟩
  · have d := congrArg Mor.ker ((T.proj.push S).lift_incl _ u)
    rw [Mor.ker_seq, (T.proj.push S).incl_monic.ker, Mor.pull_bot,
      Mor.ker_seq, Sb.ker_proj] at d
    exact d
  · intro t
    rw [Mor.epic_iff_range]
    apply (T.proj.push S).incl_monic.push_injective
    rw [← Mor.range_seq, Sb.lift_incl, Mor.range_seq, t, Mor.push_top, Sb.range_incl]

lemma error_of_test (p : Mor S.obj Y) (h : p.ker ≤ S.incl.pull T) :
    error S T ≤ g.ν Y := by
  obtain ⟨f,e,r⟩ := exists_report T S.incl S.range_incl.le
  exact cost_of_test f p (r S.range_incl) (e.symm ▸ h)

lemma error_test {R Q : Sb Y} (f : Mor X Y) (h : f.push S ≤ R)
    (t : S ⊓ f.pull Q ≤ T) :
    error S T ≤ error R Q := by
  obtain ⟨p,e,-⟩ := exists_report (S := R) Q (S.incl ≫ₐ f)
    (by rw [Mor.range_seq, Sb.range_incl]; exact h)
  apply error_of_test p
  rw [e, Mor.seq_pull]
  intro x xq
  exact t ⟨S.incl_mem x,xq⟩

lemma error_smaller {V : Sb X} (h : S ≤ U) (t : S ⊓ V ≤ T) :
    error S T ≤ error U V :=
  error_test (aid X) (by rwa [Mor.aid_push]) (by rwa [Mor.aid_pull])

lemma error_mono {V : Sb X} (h : S ≤ U) (t : V ≤ T) :
    error S T ≤ error U V :=
  error_smaller h (inf_le_right.trans t)

lemma error_sup (S T : Sb X) : error (S ⊔ T) T = error S T := by
  have h : T.proj.push T = ⊥ := by
    rw [← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]
  unfold error Sb.defect
  rw [Mor.push_sup, h, sup_bot_eq]

lemma error_mod {V : Sb X} (h : S ≤ U ⊔ T) (t : V ≤ T) :
    error S T ≤ error U V :=
  calc
    _ ≤ error (U ⊔ T) T := error_mono h le_rfl
    _ = error U T := error_sup ..
    _ ≤ _ := error_mono le_rfl t

lemma error_inf (S T U : Sb X) :
    error S (T ⊓ U) ≤ error S T + error S U := by
  obtain ⟨p,e,-⟩ := exists_report T S.incl S.range_incl.le
  obtain ⟨q,d,-⟩ := exists_report U S.incl S.range_incl.le
  unfold error
  rw [← g.ν_bip]
  apply error_of_test (bip.lift p q)
  rw [bip.ker_lift, e, d, Mor.pull_inf]

lemma error_iso (e : IsoA X Y) (S T : Sb X) :
    error (e.hom.push S) (e.hom.push T) = error S T := by
  apply le_antisymm
  · exact error_test e.inv (by rw [← Mor.seq_push, e.hom_inv, Mor.aid_push])
      (by rw [← e.push_eq_pull]; exact inf_le_right)
  · exact error_test e.hom le_rfl (by rw [e.hom_isIso.monic.pull_push]; exact inf_le_right)

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
