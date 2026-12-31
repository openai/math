module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearJet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Global
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Surf.ShearHot
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sprout

/-!
# Sheared jets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC Sprout ArithmeticIntersections.Toric

variable {s : Scale} {B : Base} (r : Realization s B) [RawAPI]

private lemma see (F : LField) (A w D p q) :
    shear r A w D p q = r.map (F := F) (pair s A w) (pair s w D) (shearM s A w D p q) := by
  rw [← map_shearM (LField.incl (bot_le : ⊥ ≤ F)), r.full.incl _ paid_shearM.adm]
  rfl

omit [RawAPI] in
private lemma root_link {a t : DyadRoot} {p q : ℕ} {F : LField}
    (ha : DyadRoot.Over a F) (ht : DyadRoot.Over t F) (hz : DyadRoot.Over ((a^p/a^q)*t) F) :
    unitAt F a ^ p * unitAt F t = unitAt F ((a^p/a^q)*t) * unitAt F a ^ q := by
  apply F.emb.injective
  rw [map_mul, map_pow, map_mul, map_pow, unitAt, unitAt, unitAt, ha.emb_eval',
    ht.emb_eval', hz.emb_eval']
  simpa using congrArg DyadRoot.eval (show a^p*t = a^p/a^q*t*a^q by
    rw [mul_right_comm _ t (a^q), div_mul_cancel])

variable [B.Valid]

private lemma full_pkt {w d : ℝ} (P : Site) (hw : 0 ≤ w) (hd : w ≤ d) :
    (axes r w).pkt P d = ⊤ := by
  apply top_unique
  rw [← fill_pkt r (fun _ : Unit => P) (fun _ => w)
    (fun _ _ _ => Subsingleton.elim ..) (fun _ => hw) (by simp)]
  exact Finset.sup_le fun _ _ => mono_pkt r P hd


theorem shearJet : ShearJet r := by
  intro A w D m p q hm hw hD hA hp hq a t h d hh hd
  by_cases full : w ≤ h+d
  · rw [full_pkt r _ hw.le full, Sb.top_tensor_top]; exact le_top
  obtain ⟨F,ha,ht,hz⟩ := ((root_event a).and
    ((root_event t).and (root_event (a^p/a^q*t)))).exists
  rw [see r F]
  have hhA : h ≤ A := by
    have : w ≤ m*w := le_mul_of_one_le_left hw.le (by exact_mod_cast hm)
    linarith
  have low := add_nonneg hh hd
  refine connect
    ((source_pkt r ha hh hhA).tensor (source_pkt r ht hd (show d ≤ w by linarith)))
    ((sink_pkt r w hz low).left (bin s D))
    paid_shearM.adm ?_
  filter_upwards [width_shear (s := s) hw.le hD.le hA, wid_sub s w low, wid_add s hh hd]
    with i eq sub add
  rw [Mat.seq_apply, Mat.tensor, Mat.id_apply]
  exact Surf.scald_dead eq hp hq sub add _ _ _ (root_link ha ht hz)


end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
