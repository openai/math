module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Enter
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.IsSlots.SlotLattice
import OAI.NumberTheory.Langlands.StepInduction
import OAI.NumberTheory.Langlands.Profile.StepApprox

/-!
# Step-slot bill control
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

namespace Scene

theorem oneLabel : Subsingleton (⊥ : GField).G := by
  rw [← Finite.card_le_one_iff_subsingleton, GField.card_G, GField.toLField_bot, LField.d_bot]

attribute [local instance] oneLabel

theorem step_box (D : Box 0.54) : (D.profile : ScoreProfile).Step :=
  Profile.step_bar _ _ .univ _

private theorem inf_zero {f g : ScoreProfile} (h : ∀ z, f z = 0 ∨ g z = 0) :
    f ⊓ g = 0 := by
  ext z
  rw [Profile.inf_apply, Profile.zero_apply]
  rcases h z with h|h
  · rw [h, inf_of_le_left (g.nonneg_apply _)]
  · rw [h, inf_of_le_right (f.nonneg_apply _)]

theorem steps {f : ScoreProfile} (hf : f.Step) (P : ScoreProfile → Prop)
    (zero : P 0)
    (box : ∀ D : Box 0.54, D.band.len < 0.01 → P D.profile)
    (join : ∀ x y : ScoreProfile, x.Step → y.Step → x ⊓ y = 0 →
      P x → P y → P (x ⊔ y)) : P f := by
  refine hf.induction P (show 0 < (0.01 : ℝ) by norm_num) zero ?_
    (fun x y hx hy _ _ dis => join x y hx hy (inf_zero dis))
  intro a b hab hd g _
  generalize f.toFun _ = c
  by_cases hc : 0 < c
  · rw [show ({g} : Set _) = Set.univ from Set.eq_univ_of_forall
      (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim ..))]
    exact box ⟨⟨a,b,hab,hd.le.trans (by norm_num)⟩, c, hc⟩ hd
  · have he : Profile.colored a b {g} c = 0 := by
      ext
      simp [Profile.colored, Profile.coe_bar, le_of_not_gt hc]
    rwa [he]

theorem shrink {f : ScoreProfile} (hf : f.Step) {u : ℝ} (hu : 0 ≤ u) (hle : u ≤ f.mass) :
    ∃ g : ScoreProfile, g.Step ∧ g ≤ f ∧ g.mass = u := by
  rcases hle.eq_or_lt with e|hlt
  · exact ⟨f, hf, le_rfl, e.symm⟩
  have hp : 0 < f.mass := hu.trans_lt hlt
  let k : NNReal := ⟨u / f.mass, div_nonneg hu hp.le⟩
  refine ⟨k • f, hf.smul k, fun z => ?_, ?_⟩
  · exact mul_le_of_le_one_left (f.nonneg_apply _) ((div_le_one hp).mpr hle)
  rw [Profile.mass_smul]
  exact div_mul_cancel₀ _ hp.ne'

private theorem spare (f : ScoreProfile) {u : ℝ} (hu : 0 ≤ u) :
    ∃ g : ScoreProfile, g.Step ∧ f ⊓ g = 0 ∧ g.mass = u := by
  obtain ⟨_, b, _, _, _, h⟩ := f.exists_slab
  refine ⟨Profile.slab b (b+1) u, Profile.step_bar _ _ .univ _, inf_zero (fun z => ?_), ?_⟩
  · rcases eq_or_ne (f z) 0 with hz|hz
    · exact .inl hz
    · exact .inr (Profile.bar_notMem _ _ (fun he =>
        (Profile.in_slab h z hz).2.not_gt he.1.1))
  simp [Profile.mass_slab, hu]

end Scene

namespace Scene.Entered

variable [∀ i, (A i).R.Coherent] {s : Scene r n} (h : s.Entered) {w : ℝ} (hw : 0 ≤ w)

include h hw

theorem slot_inf {f g : ScoreProfile} (hm : (f ⊔ g).mass ≤ w) :
    ∀ᶠ i in U.f, s.slot w (f ⊓ g) i = s.slot w f i ⊓ s.slot w g i :=
  (h.active hw).mono fun _ hi => hi.slot_inf hm

private theorem pair {f g : ScoreProfile} (hm : (f ⊔ g).mass ≤ w) (hd : f ⊓ g = 0) :
    ∀ᶠ i in U.f, bill (s.c w i) (s.k i) (s.slot w f i) + bill (s.c w i) (s.k i) (s.slot w g i)
      ≤ bill (s.c w i) (s.k i) (s.slot w (f ⊔ g) i) := by
  filter_upwards [h.slot_sup hw f g, h.slot_inf hw hm, h.slot_empty hw Profile.mass_zero]
    with i hs hi hz
  rw [hs]
  exact bill_sup _ _ (by rw [← hi, hd, hz])

private theorem lower {f : ScoreProfile} (hf : f.Step) :
    f.mass < w → ∀ᶠ i in U.f, 0 ≤ bill (s.c w i) (s.k i) (s.slot w f i) := by
  refine steps hf (fun f => f.mass < w → ∀ᶠ i in U.f,
    0 ≤ bill (s.c w i) (s.k i) (s.slot w f i)) ?_ ?_ ?_
  · intro _
    filter_upwards [h.slot_empty hw Profile.mass_zero] with i hi
    rw [hi, bill_bot]
  · intro D hl hm
    have hm' : D.mass < w := by simpa only [D.mass_profile] using hm
    filter_upwards [h.slot_rank hw D.profile, h.box D hm' hl] with i hi hb
    rw [bill, hi, min_eq_right hm.le, D.mass_profile]
    exact Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hb j)
  · intro x y _ _ hd hx hy hm
    filter_upwards [hx ((Profile.mass_le_mass le_sup_left).trans_lt hm),
      hy ((Profile.mass_le_mass le_sup_right).trans_lt hm), h.pair hw hm.le hd]
      with i h1 h2 hi
    exact (add_nonneg h1 h2).trans hi

theorem level_slot {f : ScoreProfile} (hf : f.Step) : s.Level w (s.slot w f) := by
  rcases le_or_gt w f.mass with hm|hm
  · exact (h.level hw).congr ((h.slot_full hw hm).mono fun _ => Eq.symm)
  rcases f.mass_nonneg.eq_or_lt with hz|hp
  · exact Rail.level_bot.congr ((h.slot_empty hw hz.symm).mono fun _ => Eq.symm)
  obtain ⟨g, hg, hd, he⟩ := spare f (sub_nonneg.mpr hm.le)
  have em : (f ⊔ g).mass = w := by
    have a := f.mass_sup_add_mass_inf g
    rw [hd, Profile.mass_zero, he] at a
    linarith only [a]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((h.level hw).congr ((h.slot_full hw em.ge).mono fun _ => Eq.symm))
    (h.lower hw hf hm) ?_
  filter_upwards [h.pair hw em.le hd, h.lower hw hg (by rw [he]; exact sub_lt_self _ hp)]
    with i hi hlo
  exact (le_add_of_nonneg_right hlo).trans hi

theorem dry_sup {f g : ScoreProfile} (hf : f.Step) (hg : g.Step) :
    (s.rack w).dry (s.slot w (f ⊔ g)) =
      (s.rack w).dry (s.slot w f) ⊔ (s.rack w).dry (s.slot w g) := by
  obtain ⟨z, hz, hle, hm⟩ := shrink (hf.sup hg)
    (le_min hw (f ⊔ g).mass_nonneg) (min_le_right _ _)
  have e : z ⊓ f ⊔ z ⊓ g = z := by rw [← inf_sup_left, inf_eq_left.mpr hle]
  have hfit : (z ⊓ f ⊔ z ⊓ g).mass ≤ w := by rw [e, hm]; exact min_le_left ..
  refine (s.rack w).dry_fill (h.ready hw)
    (h.level_slot hw (hz.inf hf)) (h.level_slot hw (hz.inf hg))
    (h.level_slot hw (hf.sup hg)) ((h.level_slot hw ((hz.inf hf).inf (hz.inf hg))).congr
      (h.slot_inf hw hfit)) ?_
  have heq : ∀ᶠ i in U.f, s.slot w z i = s.slot w (f ⊔ g) i := by
    filter_upwards [h.slot_rank hw z, h.slot_rank hw (f ⊔ g), h.slot_le hw hle] with i h1 h2 hi
    exact eq_of_le_of_rk_ge hi (by rw [h1, h2, hm, ← min_assoc, min_self])
  filter_upwards [heq, h.slot_sup hw f g, h.slot_sup hw (z ⊓ f) (z ⊓ g),
    h.slot_le hw (inf_le_right (a := z) (b := f)),
    h.slot_le hw (inf_le_right (a := z) (b := g))] with i he hs hi h1 h2
  exact ⟨h1, h2, hs.symm, by rw [← hi, e, he]⟩

theorem visible_step [∀ i p, ((A i).prime p).canSpec.Good] {f : ScoreProfile} (hf : f.Step) :
    (s.rack w).span.Visible ((s.rack w).dry (s.slot w f)) := by
  have hr := h.ready hw
  refine steps hf (fun f => (s.rack w).span.Visible ((s.rack w).dry (s.slot w f))) ?_ ?_ ?_
  · rw [(s.rack w).dry_congr hr (h.slot_empty hw Profile.mass_zero)]
    refine (s.rack w).visible hr (u := 0) (fun t ht => .of_forall fun i => ?_)
    rw [Bundle.d_bot]
    exact EReal.coe_nonpos.mpr (neg_nonpos.mpr ht.le)
  · intro D _
    rcases lt_or_ge D.mass w with hm|hm
    · let := oneLabel
      exact h.visible_box hw D hm
    · rw [(s.rack w).dry_congr hr (h.slot_full hw (show w ≤ (D.profile : ScoreProfile).mass by
          rw [D.mass_profile]; exact hm))]
      exact ((s.rack w).read_top hr).1
  · intro x y hx hy _ e1 e2
    rw [h.dry_sup hw hx hy]
    exact e1.sup e2

theorem dry_rank (f : ScoreProfile) :
    rk ((s.rack w).dry (s.slot w f)) = min w f.mass :=
  tendsto_nhds_unique ((s.rack w).dry_rank (h.ready hw) _)
    (tendsto_const_nhds.congr' ((h.slot_rank hw f).mono fun _ => Eq.symm))

theorem dry_dist (f g : ScoreProfile) :
    rdist ((s.rack w).dry (s.slot w f)) ((s.rack w).dry (s.slot w g)) ≤ dist f g := by
  have hm : Monotone (fun f => (s.rack w).dry (s.slot w f)) :=
    fun _ _ e => (s.rack w).dry_le (h.ready hw) (h.slot_le hw e)
  rw [rdist_eq, Profile.dist_eq_mass_sup_sub_inf]
  refine (sub_le_sub
    (rk_mono (sup_le (hm le_sup_left) (hm le_sup_right)))
    (rk_mono (le_inf (hm inf_le_left) (hm inf_le_right)))).trans ?_
  rw [h.dry_rank hw, h.dry_rank hw]
  rcases le_total (f ⊓ g).mass w with e|e
  · rw [min_eq_right e]
    exact sub_le_sub (min_le_right ..) le_rfl
  · rw [min_eq_left e]
    exact (sub_nonpos.mpr (min_le_left ..)).trans
      (sub_nonneg.mpr (Profile.mass_le_mass (inf_le_left.trans le_sup_left)))

variable [∀ i p, ((A i).prime p).canSpec.Good]

theorem read_slot (f : ScoreProfile) :
    (s.rack w).Read (s.slot w f) (s.final.slot w ⊥ f) := by
  refine s.read_send (RankSpan.visible_of_approx fun ε hε => ?_)
  obtain ⟨g, hg, hd⟩ := Profile.dense_step.exists_dist_lt f hε
  exact ⟨_, h.visible_step hw hg, (h.dry_dist hw f g).trans_lt hd⟩

private theorem continuous : Continuous (s.final.slot w ⊥) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) (fun f g => ?_)).continuous
  rw [NNReal.coe_one, one_mul]
  exact ((h.read_slot hw f).1.rdist (h.read_slot hw g).1).le.trans (h.dry_dist hw f g)

theorem slots : Price.IsSlots (s.final.X w) 1 w (s.final.slot w ⊥) where
  neutral := (s.rack w).neutral (h.ready hw)
  rank := ((s.rack w).width (h.ready hw)).trans (one_mul _).symm
  mult_nonneg := zero_le_one
  width_nonneg := hw
  slot_rank f := (h.read_slot hw f).1.rk.trans ((h.dry_rank hw f).trans (one_mul _).symm)
  slot_sup f g := by
    let := RankMetric.topologicalLattice (s.final.X w).Cut
    have hc := h.continuous hw
    have hd : Dense {f : ScoreProfile | f.Step} := Profile.dense_step
    refine (hd.prod hd).induction (P := fun (f,g) =>
      s.final.slot w ⊥ (f ⊔ g) = s.final.slot w ⊥ f ⊔ s.final.slot w ⊥ g) ?_ ?_ (f,g)
    · rintro ⟨y,z⟩ ⟨hy,hz⟩
      exact s.send_sup (h.visible_step hw hy) (h.visible_step hw hz) (h.dry_sup hw hy hz)
    · exact isClosed_eq (hc.comp (continuous_fst.sup continuous_snd))
        ((hc.comp continuous_fst).sup (hc.comp continuous_snd))

omit hw in
theorem slot_push {v a} (k : Hop w v a) :
    ∀ f, ((s.final.X w).map (s.final.X v) (s.final.rad w v a)).push (s.final.slot w ⊥ f) =
      s.final.slot v ⊥ f := by
  let t := (s.final.X w).map (s.final.X v) (s.final.rad w v a)
  have hs (f : ScoreProfile) (hf : f.Step) (hm : f.mass ≤ v) :
      t.push (s.final.slot w ⊥ f) = s.final.slot v ⊥ f :=
    h.strict k hm (h.level_slot k.src hf) (h.level_slot k.tgt hf)
      (h.read_slot k.src f) (h.read_slot k.tgt f)
  refine Profile.dense_step.induction ?_
    (isClosed_eq (t.continuous_push.comp (h.continuous k.src)) (h.continuous k.tgt))
  intro f hf
  change t.push (s.final.slot w ⊥ f) = _
  rcases le_total f.mass v with hm|hm
  · exact hs f hf hm
  obtain ⟨g, hg, hgf, he⟩ := shrink hf k.tgt hm
  rw [(h.slots k.tgt).slot_top hm]
  refine top_unique (le_trans ?_ (t.push_mono ((h.slots k.src).mono hgf)))
  rw [hs g hg he.le, (h.slots k.tgt).slot_top he.ge]

end Scene.Entered

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
