module

public import OAI.NumberTheory.Langlands.LMS.Stage.StageUltra
import OAI.NumberTheory.Langlands.LMS.Recovery
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.UFrame.Saturation

/-!
# The relaxed degree envelope

Take the supremum across weak representatives. We show it is USC and
attained even across strong representatives via chopping and saturation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage
open BTMetric Filter Topology

variable {ι : Type*} {U : Ultrafilter ι}
  {C : ι → Ac} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac} [Tensor D] [Rows D] {V : Type*} {n : V → ℝ}

structure LimitBase (R : Row.Limit U C D) (S : ∀ i, Stage (C i) n) where
  G : LMS D
  gen : VLimit R (fun i => (S i).G) G

namespace LimitBase

variable {R : Row.Limit U C D} {S : ∀ i, Stage (C i) n} (P : LimitBase R S)
  {A : Row D} {a : ∀ i, Row (C i)}

def val (X : P.G A) : EReal :=
  sSup {d | ∃ a, ∃ ha : R.Rep a A, ∃ x, (P.gen.row ha).Rep x X ∧
    Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 d)}

lemma le_val {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Rep x X)
    {d} (hd : Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 d)) :
    d ≤ P.val X := by
  apply le_sSup
  exact ⟨a, ha, x, hx, hd⟩

lemma val_nonpos (X : P.G A) : P.val X ≤ 0 := by
  apply sSup_le
  rintro d ⟨a, ha, x, _, hd⟩
  exact le_of_tendsto' hd fun i => (S i).neutral.nonpos _

lemma get_limit {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Rep x X) :
    ∃ d, d ≤ P.val X ∧ Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 d) := by
  let f := fun i => (S i).ht.d (x i)
  have hd : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim
  exact ⟨_, P.le_val hx hd, hd⟩

private lemma transfer {b} {hb : R.Rep b A} {y X} (hy : (P.gen.row hb).Rep y X)
    (ha : R.Rep a A) :
    ∃ x, (P.gen.row ha).Rep x X ∧
      ∀ᶠ i in U, (S i).ht.d (y i) = (S i).ht.d (x i) := by
  have lift (i) {B A : Row (C i)} (Y : (S i).G B) :
      ∃ x : (S i).G A, B = A → Y ≍ x ∧ (S i).ht.d Y = (S i).ht.d x := by
    by_cases h : B = A
    · subst B; exact ⟨Y, fun _ => ⟨.refl _, rfl⟩⟩
    · exact ⟨0, fun he => (h he).elim⟩
  choose x hx using fun i => lift i (A := a i) (y i)
  have he := (R.rep_iff hb).mp ha
  exact ⟨x, P.gen.rep_congr ha hy (he.mono fun i hi => (hx i hi).1),
    he.mono fun i hi => (hx i hi).2⟩

private lemma approx {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Strong x X)
    {Y} {d} (hd : d < P.val Y) {ε : ℝ} (he : dist X Y < ε) :
    ∀ᶠ i in U, ∃ z, dist (x i) z < ε ∧ d ≤ (S i).ht.d z := by
  obtain ⟨c, ⟨b, hb, w, hw, hc⟩, hdc⟩ := lt_sSup_iff.mp hd
  obtain ⟨y, hy, heq⟩ := P.transfer hw ha
  obtain ⟨t, ht, hclose⟩ := ((eventually_ge_atTop 0).and
    ((tendsto_const_nhds.dist (tendsto_chop 0 Y)).eventually_lt_const he)).exists
  have hz := (BT.Limit.Strong.zero _).chop hy ht
  filter_upwards [(hx.tendsto_dist hz).eventually_lt_const hclose,
    (hc.congr' heq).eventually_const_le hdc] with i hi hd'
  exact ⟨_, hi, hd'.trans ((S i).d_clamp ..)⟩

variable [(UFrame.mk U).CI]

lemma attain_approx {ha : R.Rep a A} {x X} (hx : (P.gen.row ha).Strong x X)
    (p : ∀ i, (S i).G (a i) → Prop) {d : EReal} (hb : ⊥ < d)
    (h : ∀ c, c < d → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in U, ∃ z, dist (x i) z < ε ∧ c ≤ (S i).ht.d z ∧ p i z) :
    d ≤ P.val X ∧ ∃ z, (P.gen.row ha).Strong z X ∧
      (∀ᶠ i in U, p i (z i)) ∧
      (P.val X = d → Tendsto (fun i => (S i).ht.d (z i)) U (𝓝 d)) := by
  obtain ⟨ε, _, εpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨c, _, clt, hc⟩ := exists_seq_strictMono_tendsto' hb
  let F := UFrame.mk U
  obtain ⟨f, hf, he⟩ := F.diagonal fun k => h (c k) (clt k).2 (ε k) (εpos k)
  obtain ⟨z, hz⟩ := F.eventually_exists.mp (he.mono fun i hi => hi (f i) le_rfl)
  have close : Tendsto (fun i => dist (x i) (z i)) U (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (hz.mono fun _ hi => hi.1.le) (hε.comp hf)
  obtain ⟨D, hD, lim⟩ := P.get_limit (hx.of_dist close).rep
  have lo : d ≤ D := le_of_tendsto_of_tendsto (hc.comp hf) lim (hz.mono fun _ hi => hi.2.1)
  refine ⟨lo.trans hD, z, hx.of_dist close, hz.mono fun _ hi => hi.2.2, fun eq => ?_⟩
  rwa [lo.antisymm (hD.trans_eq eq)]

lemma usc (A) : UpperSemicontinuous (P.val (A := A)) := by
  intro X d h
  by_contra fail
  obtain ⟨a, ha⟩ := R.surj A
  obtain ⟨x, hx⟩ := (P.gen.row ha).strong_surj X
  refine h.not_ge (P.attain_approx hx (fun _ _ => True) (bot_le.trans_lt h) ?_).1
  intro c hc ε he
  have nearby : ∀ᶠ Y in 𝓝 X, dist X Y < ε :=
    (tendsto_const_nhds.dist tendsto_id).eventually_lt_const (by rwa [dist_self])
  obtain ⟨Y, hY, close⟩ := ((not_eventually.mp fail).and_eventually nearby).exists
  simpa using P.approx hx (hc.trans_le (not_lt.mp hY)) close

lemma attain (ha : R.Rep a A) (X : P.G A) :
    ∃ x, (P.gen.row ha).Strong x X ∧
      Tendsto (fun i => (S i).ht.d (x i)) U (𝓝 (P.val X)) := by
  obtain ⟨x, hx⟩ := (P.gen.row ha).strong_surj X
  rcases eq_or_lt_of_le (bot_le (a := P.val X)) with h|h
  · obtain ⟨d, hd, lim⟩ := P.get_limit hx.rep
    exact ⟨x, hx, (hd.antisymm (h ▸ bot_le)) ▸ lim⟩
  have sat := P.attain_approx hx (fun _ _ => True) h fun c hc ε he => by
    simpa using P.approx hx hc (ε := ε) (by rwa [dist_self])
  obtain ⟨_, z, hz, _, lim⟩ := sat
  exact ⟨z, hz, lim rfl⟩

end LimitBase
end OAI.NumberTheory.Langlands.LMS.Stage
