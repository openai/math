module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chorale.Mic

/-!
# Fee-band ascent balances
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Chorale

open Filter Set
open scoped Topology

set_option autoImplicit false

open Lucent Crystal Crystal.Singer
open scoped Ac

universe u
variable {I : Type u} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, TauDepth (C i)]
  [Serre.Available.{u}] {ι S : Type} [Fintype ι]

/-!
## Fee-band balances

Tunes at or above the free (packet-complement) fee.
All numerators through the zero-score high have finite gap
over such a fee; we call its real value the tab.
-/

section
namespace Mic

open MeasureTheory

variable (X : Mic U C ι S)

abbrev vault := elen (X.sound.plan C).cat

def tab (x d : X.Cut) := (X.vault.eGap x d).toReal

lemma tab_nonneg (x d) : 0 ≤ X.tab x d := ENNReal.toReal_nonneg

lemma e_chain (x y d : X.Cut) :
    X.vault.eGap (x ⊔ y) d =
      X.vault.eGap x (d ⊔ y) + X.vault.eGap y d := by
  have h := X.vault.eGap_chain (R := x ⊔ (y ⊔ d)) (S := y ⊔ d) (T := d)
    le_sup_right le_sup_right
  rw [Length.eGap_sup_left _ _ le_rfl, Length.eGap_sup_left _ _ le_rfl, ← sup_assoc,
    Length.eGap_sup_left _ _ le_rfl, sup_comm y d] at h
  exact h.symm

variable {X} {x y d e : X.Cut} {s t : S → ℝ}

namespace Ready
variable (r : X.Ready)
include r

lemma free_le (s) : X.free s ≤ X.high s :=
  ((X.spec s).mask_mono r.measurable.compl .univ (subset_univ _)).trans
    (X.spec s).mask_univ.le

lemma low_le (s) : X.low s ≤ X.free s :=
  (X.spec s).mask_empty.ge.trans ((X.spec s).mask_mono .empty r.measurable.compl
    (empty_subset _))

lemma free_fee : X.Fee (X.free 0) := ⟨le_rfl, r.free_le 0⟩

lemma e_free (s) : X.vault.eGap (X.high s) (X.free s) = (X.spec s).μ X.pool := by
  simpa [Spectrum.mask_univ, sdiff_eq] using!
    (X.spec s).eGap_mask MeasurableSet.univ r.measurable.compl

lemma free_mass : X.tab (X.high 0) (X.free 0) = X.mass := by rw [tab, r.e_free]; rfl

lemma fin (hx : x ≤ X.high 0) (hd : X.free 0 ≤ d) :
    X.vault.eGap x d ≠ ⊤ := by
  refine ne_of_lt (lt_of_le_of_lt ((X.vault.eGap_anti_right x hd).trans
    (X.vault.eGap_mono_left hx _)) ?_)
  rw [r.e_free]
  exact measure_lt_top ..

lemma mono (h : x ≤ y) (hy : y ≤ X.high 0) (hd : X.free 0 ≤ d) :
    X.tab x d ≤ X.tab y d :=
  ENNReal.toReal_mono (r.fin hy hd) (X.vault.eGap_mono_left h _)

lemma anti_tab (hx : x ≤ X.high 0) (hd : X.free 0 ≤ d) (h : d ≤ e) :
    X.tab x e ≤ X.tab x d :=
  ENNReal.toReal_mono (r.fin hx hd) (X.vault.eGap_anti_right x h)

lemma chain (hx : x ≤ X.high 0) (hy : y ≤ X.high 0) (hd : X.free 0 ≤ d) :
    X.tab (x ⊔ y) d = X.tab x (d ⊔ y) + X.tab y d := by
  rw [tab, X.e_chain]
  exact ENNReal.toReal_add (r.fin hx (hd.trans le_sup_left)) (r.fin hy hd)

lemma cost_mem (hd : X.Fee d) : X.cost d ∈ Icc 0 1 :=
  ⟨div_nonneg (X.tab_nonneg d _) r.mass_pos.le, (div_le_one r.mass_pos).mpr
    ((r.mono hd.2 le_rfl le_rfl).trans r.free_mass.le)⟩

lemma fee_tab (hd : X.Fee d) :
    X.tab (X.high 0) d = X.mass * (1 - X.cost d) := by
  change _ = _ * (1 - X.tab d (X.free 0) / X.mass)
  rw [mul_sub, mul_one, mul_div_cancel₀ _ r.mass_pos.ne', eq_sub_iff_add_eq]
  have h := r.chain le_rfl hd.2 le_rfl
  rw [sup_eq_left.mpr hd.2, sup_eq_right.mpr hd.1, r.free_mass] at h
  exact h.symm

end Ready

def prior (X : Mic U C ι S) (P : Finset (S → ℝ)) := P.sup fun s => X.high (s ⊔ 0)

lemma tab_bot : X.tab ⊥ d = 0 := by simp [tab, Length.eGap_of_le _ bot_le]

variable [Fintype S]

namespace Pure
variable (r : X.Pure)
include r

lemma high_le (h : s ≤ t) : X.high t ≤ X.high s := by
  simpa only [Spectrum.mask_univ] using r.anti h MeasurableSet.univ

lemma free_le_zero (h : 0 ≤ s) : X.free s ≤ X.free 0 :=
  r.anti h r.measurable.compl

lemma clip (h : 0 ≤ s) : X.free 0 ⊓ X.high s = X.free s := by
  have split : (X.spec s).mask X.pool ⊔ X.free s = X.high s := by
    rw [free, ← Spectrum.mask_union _ r.measurable r.measurable.compl,
      union_compl_self, Spectrum.mask_univ]
  rw [← split, ← inf_sup_assoc_of_le _ (r.free_le_zero h), sup_eq_right]
  refine le_trans ?_ (r.low_le _)
  rw [← r.strict h, ← split]
  refine le_inf ?_ (inf_le_right.trans le_sup_left)
  refine (inf_le_inf le_rfl (r.anti h r.measurable)).trans ?_
  rw [free, ← Spectrum.mask_inter _ r.measurable.compl r.measurable, compl_inter_self,
    Spectrum.mask_empty]

lemma prior_le (P) : X.prior P ≤ X.high 0 :=
  Finset.sup_le fun _ _ => r.high_le le_sup_right

lemma prior_prunes {P Q : Finset (S → ℝ)} (h : ∀ s ∈ P, ∃ t ∈ Q, t ≤ s) :
    X.prior P ≤ X.prior Q := by
  apply Finset.sup_le
  intro s hs
  obtain ⟨t, ht, le⟩ := h s hs
  exact Finset.le_sup_of_le ht (r.high_le (sup_le_sup_right le _))

open scoped Classical

lemma cover_sum (hd : X.Fee d) (P) :
    X.tab (X.prior P) d ≤ ∑ s ∈ P, X.tab (X.prior {s}) d := by
  induction P using Finset.induction with
  | empty => simp [prior, tab_bot]
  | insert s P hs ih =>
    rw [prior, Finset.sup_insert, Finset.sum_insert hs]
    change X.tab (X.high (s ⊔ 0) ⊔ X.prior P) d ≤ _
    rw [r.chain (r.high_le le_sup_right) (r.prior_le P) hd.1]
    refine add_le_add ?_ ih
    rw [prior, prior, Finset.sup_singleton]
    exact r.anti_tab (r.high_le le_sup_right) hd.1 le_sup_left

variable {ω : ℝ} (hw : 0 < ω)

def tune (hw : 0 < ω) (hd : X.Fee d) : Tune S where
  price P := X.tab (X.prior P) d / (X.amount * ω)
  empty := by simp [prior, tab_bot]
  mono h := div_le_div_of_nonneg_right
    (r.mono (Finset.sup_mono h) (r.prior_le _) hd.1) (mul_pos r.pos hw).le
  prunes h := div_le_div_of_nonneg_right
    (r.mono (r.prior_prunes h) (r.prior_le _) hd.1) (mul_pos r.pos hw).le
  cover h := by
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right
      ((r.mono (r.prior_prunes h) (r.prior_le _) hd.1).trans (r.cover_sum hd _)) (mul_pos r.pos hw).le

abbrev clear (hw : 0 < ω) := r.tune hw r.free_fee

lemma raise (hd : X.Fee d) (P s) :
    (r.tune hw hd).raise P s = X.tab (X.high (s ⊔ 0)) (d ⊔ X.prior P) / (X.amount * ω) := by
  unfold Tune.raise tune
  dsimp
  rw [prior, Finset.sup_insert]
  erw [r.chain (r.high_le le_sup_right) (r.prior_le _) hd.1]
  rw [add_div, add_sub_cancel_right]

lemma below (hd : X.Fee d) : (r.tune hw hd).below (r.clear hw) := by
  have nn := (mul_pos r.pos hw).le
  constructor
  · exact fun P => div_le_div_of_nonneg_right (r.anti_tab (r.prior_le P) le_rfl hd.1) nn
  · intro P s
    rw [clear, r.raise, r.raise]
    exact div_le_div_of_nonneg_right (r.anti_tab (r.high_le le_sup_right) le_sup_left
      (sup_le_sup_right hd.1 _)) nn

lemma volume_tab (hd : X.Fee d) :
    (r.tune hw hd).volume = X.tab (X.high 0) d / (X.amount * ω) := by
  simp [Tune.volume, tune, prior]

lemma clear_volume :
    (r.clear hw).volume = X.mass / (X.amount * ω) := by
  rw [clear, r.volume_tab, r.free_mass]

lemma fully : (r.clear hw).fully := by
  intro s hs
  rw [r.clear_volume]
  change X.tab (X.prior {s}) (X.free 0) / _ = _
  rw [prior, Finset.sup_singleton, sup_eq_left.mpr hs, tab,
    ← X.vault.eGap_inf_right (X.free 0) (le_refl (X.high s)), r.clip hs, r.e_free]
  rw [← Measure.real, r.rate, mul_div_assoc, mul_comm (decay s)]

variable {b : I → Tempo}

lemma clear_one (p : X.Paid ω b d) : (r.clear hw).volume = 1 := by
  rw [r.clear_volume, ← p.eqn, div_self r.mass_pos.ne']

lemma paid_volume (p : X.Paid ω b d) : (r.tune hw p.fee).volume = 1 - X.cost d := by
  rw [r.volume_tab, r.fee_tab p.fee, ← p.eqn, mul_div_cancel_left₀ _ r.mass_pos.ne']

end Pure
end Mic

end

/-!
## Stencil fee ascent

The only requests for local forcing are short steps. On the spectral packet
the given neighbors cannot jump ahead, so a lift pays the full
score increment (up to a thin layer). Convert this into a lower bound
on raw rank bills in each month.
-/

section
namespace Mic
variable {X : Mic U C ι S} {D : Stencil ι} {s : S → ℝ}
  {t v : X.Raw} {ε : ℝ}

lemma layer_mono (X : Mic U C ι S) (s) : Monotone (X.layer s) :=
  fun _ _ h => ((X.spec s).le_iff ((X.spec s).read_const _) ((X.spec s).read_const _)).mpr
    (.of_forall fun _ => h)

lemma Ready.given (r : X.Ready) (fits : X.FitsStencil D) (s a) :
    (X.voice D).cues.given s a ⊓ X.high s ≤ X.layer s a ⊔ X.free s := by
  let call (p : (ι → ℝ) × ℝ) := (X.spec s).plane p.1 (a + p.2)
  have obtain_fg (m) (hm : m ⊆ D.neighbors) :
      ∃ f, (X.spec s).Reads f (m.sup call ⊔ X.layer s a) ∧ (∀ x ∈ X.pool, f x ≤ a) := by
    classical
    induction m using Finset.induction with
    | empty =>
      rw [Finset.sup_empty, bot_sup_eq]
      exact ⟨_, (X.spec s).read_const a, fun _ _ => le_rfl⟩
    | insert p m _ ih =>
      obtain ⟨hp, hm'⟩ := Finset.insert_subset_iff.mp hm
      obtain ⟨f,hf,h⟩ := ih hm'
      rw [Finset.sup_insert, sup_assoc]
      refine ⟨_, (X.spec s).sup ((X.spec s).read_plane _ _) hf,
        fun x hx => sup_le ?_ (h x hx)⟩
      exact sub_le_iff_le_add.mpr (by simpa using fits p hp x hx)
  obtain ⟨f,hf,h⟩ := obtain_fg _ (Finset.Subset.refl _)
  refine le_trans ?_ (((X.spec s).le_iff ((X.spec s).inf hf ((X.spec s).read_const 1))
    ((X.spec s).sup ((X.spec s).read_const a) ((X.spec s).read_mask r.measurable.compl))).mpr ?_)
  · exact inf_le_inf le_sup_left le_rfl
  refine .of_forall fun x => ?_
  by_cases hx : x ∈ X.pool
  · exact inf_le_left.trans ((h x hx).trans le_sup_left)
  · exact inf_le_right.trans (le_sup_of_le_right (by simp [hx]))

lemma Ready.rise (r : X.Ready) (fits : X.FitsStencil D) (pos : 0 < ε) (lt : ε < 1)
    (p : (X.voice D).Lift ε s t) :
    X.layer s (1-ε) ≤ X.read t ⊔ X.free s := by
  let level (m : ℕ) := min (m * D.step) (1-ε)
  have ind (m : ℕ) : X.layer s (level m) ≤ X.read t ⊔ X.free s := by
    induction m with
    | zero =>
      have he : level 0 = 0 := by simp [level, lt.le]
      rw [he]
      exact le_sup_of_le_right (r.low_le s)
    | succ m ih =>
      have hv : level (m+1) ≤ level m + D.step := by
        simp only [level, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
        rw [← min_add_add_right]
        exact min_le_min_left _ (le_add_of_nonneg_right D.pos.le)
      have h0 : level m ∈ Icc 0 (1-ε) :=
        ⟨le_min (mul_nonneg (Nat.cast_nonneg _) D.pos.le) (sub_nonneg.mpr lt.le), min_le_right ..⟩
      have h1 : level (m+1) ≤ 1 :=
        (min_le_right ..).trans (sub_le_self _ pos.le)
      calc
        _ ≤ (X.read t ⊔ (X.voice D).cues.given s (level m)) ⊓ X.high s :=
          le_inf ((X.layer_mono s hv).trans (p.rises _ h0)) (X.layer_mono s h1)
        _ = X.read t ⊔ ((X.voice D).cues.given s (level m) ⊓ X.high s) :=
          sup_inf_assoc_of_le _ p.dock
        _ ≤ _ := sup_le le_sup_left ((r.given fits _ _).trans (sup_le ih le_sup_right))
  obtain ⟨m,hm⟩ := exists_nat_gt ((1-ε)/D.step)
  simpa only [level, min_eq_right ((div_lt_iff₀ D.pos).mp hm).le] using ind m

lemma read_lower (h : X.read t ≤ X.high s) :
    X.read (fun i => tail (X.sound.width i) (t i)) ≤ X.low s := by
  have k := Mor.push_mono ((X.sound.shutter _).op 1) h
  unfold high layer at k
  rw [Spectrum.push_plane _ _ _ zero_le_one, sub_self] at k
  change (X.sound.map (fun i => tau (X.sound.width i * 1) _)).push (X.sound.sub t) ≤ _ at k
  simp only [mul_one, ← Sound.sub_push] at k
  exact k

variable {d : X.Cut}

def stamp (X : Mic U C ι S) (t v : X.Raw) (i) :=
  gap (t i) (v i) / X.sound.scale i

lemma Ready.stamp_tendsto (r : X.Ready) (ht : X.read t ≤ X.high 0)
    (hv : X.free 0 ≤ X.read v) :
    Tendsto (X.stamp t v) U.f (𝓝 (X.tab (X.read t) (X.read v))) := by
  refine ((ENNReal.tendsto_toReal (r.fin ht hv)).comp (X.sound.tendsto_eGap t v)).congr ?_
  exact fun i => ENNReal.toReal_ofReal (div_nonneg (gap_nonneg ..) (X.sound.scale_pos i).le)

lemma Ready.stamp_upper (r : X.Ready) (ht : X.read t ≤ X.high 0)
    (hd : X.Fee (X.read v)) (he : 0 < ε) :
    ∀ᶠ i in U.f, X.stamp t v i ≤ X.tab (X.high 0) (X.read v) + ε :=
  ((r.stamp_tendsto ht hd.1).eventually (gt_mem_nhds
    ((r.mono ht le_rfl hd.1).trans_lt (lt_add_of_pos_right _ he)))).mono fun _ => le_of_lt

lemma Ready.stamp_lower (r : X.Ready) (ht : X.read t ≤ X.high 0) (hd : X.free 0 ≤ d)
    (hv : X.read v ≤ d) (he : 0 < ε) :
    ∀ᶠ i in U.f, X.tab (X.read t) d ≤ X.stamp t v i + ε := by
  obtain ⟨v',hv'⟩ := X.sound.sub_surjective d
  have hx : X.read (v ⊔ v') = d := by
    rw [read, Sound.sub_sup, hv', sup_eq_right.mpr hv]
  have ht' := r.stamp_tendsto ht (hd.trans hx.ge)
  rw [hx] at ht'
  filter_upwards [ht'.eventually (lt_mem_nhds (sub_lt_self _ he))] with i hi
  exact sub_le_iff_le_add.mp (hi.le.trans (div_le_div_of_nonneg_right
    (gap_anti_right le_sup_left _) (X.sound.scale_pos i).le))

lemma stamp_small (h : X.read t ≤ X.read v) (he : 0 < ε) :
    ∀ᶠ i in U.f, X.stamp t v i ≤ ε :=
  (((X.sound.sub_le_tendsto t v).mp h).eventually (gt_mem_nhds he)).mono fun _ => le_of_lt

open MeasureTheory
variable [Fintype S]

/--
A lift pays through almost all the packet mass, in every applicable month.
The raw denominator can cover *less* than the target fee `d`.
-/
lemma Pure.bill (r : X.Pure) (fits : X.FitsStencil D) (pos : 0 < ε) (lt : ε < 1)
    (hs : 0 ≤ s) (p : (X.voice D).Lift ε s t)
    (hd : X.free 0 ≤ d) (hv : X.read v ≤ d) :
    ∀ᶠ i in U.f, X.tab (X.high s) d ≤ X.stamp t v i + ((X.spec s).μ.real univ + 1) * ε := by
  have ht := le_trans p.dock (r.high_le hs)
  have hle :=
    calc
      X.vault.eGap (X.high s) d ≤
          X.vault.eGap (X.high s) (X.layer s (1-ε)) + X.vault.eGap (X.layer s (1-ε)) d :=
        X.vault.eGap_triangle ..
      _ ≤ ENNReal.ofReal ((X.spec s).μ.real univ * ε) + X.vault.eGap (X.read t) d := by
        refine add_le_add ?_ ?_
        · simpa only [sub_sub_cancel] using ((X.spec s).eGap_layer 1 (1-ε)).le
        · rw [← Length.eGap_sup_left _ (X.read t) ((r.free_le_zero hs).trans hd)]
          exact X.vault.eGap_mono_left (r.rise fits pos lt p) _
  have hk := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, r.fin ht hd⟩) hle
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (r.fin ht hd),
    ENNReal.toReal_ofReal (mul_nonneg measureReal_nonneg pos.le)] at hk
  filter_upwards [r.stamp_lower ht hd hv pos] with i hi
  exact hk.trans ((add_le_add le_rfl hi).trans (by rw [add_mul, one_mul, add_left_comm]))

end Mic

end

end OAI.NumberTheory.Langlands.LatticeModifications.Chorale
