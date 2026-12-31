module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Peal
import OAI.NumberTheory.Langlands.WeightMonodromy.Slots.Unfold
import OAI.NumberTheory.Langlands.WeightMonodromy.Tank

/-!
# Unfold the solo plates

Recover back the exact formula for narrow clean slots: one solo
plate per label, at **actual** slopes. For broader slots the
solo plates still occur as wins in the literal model.
Thus a series of actual illuminated test windows on all slots
has its auxiliary arena; we can take one amplified W5 tank,
at sufficiently high precision.
-/

@[expose] public section
noncomputable section

open OAI.ArithmeticGeometry.Langlands

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Slots MT Analysis.Langlands.Square

variable {p : ℕ} [Fact p.Prime] {K : GField} {s : Cut}

namespace Mesh

variable (J : Band K.G) (g : K.G)

omit [Fact p.Prime] in
lemma solo_mask (m : MeasurableSet s) (t) :
    Mask (plate (J.fiber g) s t) (Set.Icc J.left J.right) :=
  mask_plate (J.measurableSet_fiber g) (fun _ hx =>
    Set.Ico_subset_Icc_self (J.le_hull hx)) m t

omit [Fact p.Prime] in
lemma solo_strip (h : J.span ≤ L p) (m : MeasurableSet s) (t) :
    Strip p (plate (J.fiber g) s t) :=
  .of_mask (solo_mask J g m t) (narrow_Icc h)

/-- Slide from tray to actual slope. -/
abbrev tier (p : ℕ) (J : Band K.G) (g : K.G) (s t) (i : ℤ) :=
  slide (i * L p) (plate (tray p J (i,g)) s t)

lemma tier_apply (s t) (i : ℤ) (z : Xi) :
    tier p J g s t i z = if level p z.2 = i then plate (J.fiber g) s t z else 0 := by
  classical
  have h : (z.1,z.2-i*L p) ∈ s ×ˢ tray p J (i,g) ↔
      level p z.2 = i ∧ z ∈ s ×ˢ J.fiber g := by
    simp [tray,rise,level_eq,sub_eq_add_neg,Band.fiber,and_left_comm]
  unfold tier slide plate
  by_cases e : level p z.2 = i <;> simp [Set.indicator,h,e]

lemma tier_le (s t) (i : ℤ) :
    tier p J g s t i ≤ᵐ[rays] plate (J.fiber g) s t :=
  .of_forall fun _ => by rw [tier_apply]; split; exact le_rfl; exact plate_nonneg ..

omit [Fact p.Prime] in
lemma tier_strip (p : ℕ) (m : MeasurableSet s) (t) (i) : Strip p (tier p J g s t i) :=
  ((tray_piece J _).strip m t).shift _

variable (p)

/-- Partition induction for a label's plate. -/
@[elab_as_elim]
lemma by_tiers (m : MeasurableSet s) (t) {P : Image → Prop}
    (zero : P 0) (one : ∀ i, P (tier p J g s t i))
    (glue : ∀ f, Frame f → ∀ S : Set Xi, MeasurableSet S →
      P (S.indicator f) → P (Sᶜ.indicator f) → P f) :
    P (plate (J.fiber g) s t) := by
  classical
  let key (z : Xi) := level p z.2
  have mk : Measurable key := (level_mono p).measurable.comp measurable_snd
  let f := plate (J.fiber g) s t
  let run (d : Finset ℤ) := (key ⁻¹' (d : Set ℤ)).indicator f
  have h (d) : P (run d) := by
    induction d using Finset.induction_on with
    | empty => simpa [run]
    | insert i d hi ih =>
      refine glue _ ((solo_mask J g m t).toFrame.indicator
        (mk ((insert i d).finite_toSet.measurableSet))) _ (mk (measurableSet_singleton i)) ?_ ?_
      · convert one i using 1
        ext z
        rw [tier_apply]
        by_cases e : level p z.2 = i <;> simp [run,f,Set.indicator,key,e]
      · convert ih using 1
        ext z
        by_cases e : key z = i <;> simp [run,Set.indicator,e,hi]
  convert h (Finset.Icc (level p J.left) (level p J.right)) using 1
  ext z
  by_cases hz : z ∈ s ×ˢ J.fiber g
  · obtain ⟨l,r⟩ := J.le_hull hz.2
    exact (Set.indicator_of_mem (s := key ⁻¹' _) (Finset.mem_Icc.mpr
      ⟨level_mono p l,level_mono p r.le⟩) f).symm
  · simp [run,f,Set.indicator,plate,hz]

end Mesh

namespace Strip

omit [Fact p.Prime] in
lemma crop {f} (h : Strip p f) {S : Set Xi} (ms : MeasurableSet S) :
    Strip p (S.indicator f) :=
  h.smaller (h.indicator ms) (h.nonneg.mono fun x hx => by by_cases e : x ∈ S <;> simp [e,hx])

end Strip

namespace Reed

open Mesh AinfOrder NumberField Vox Filter
open scoped Echo.Console

variable {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B]

lemma listen_crop {x : AinfOrder p K} (hx : Playable x) {f} (h : Strip p f)
    {S : Set Xi} (ms : MeasurableSet S) :
    R.listenAt K x f =
      R.listenAt K x (S.indicator f) ⊔ R.listenAt K x (Sᶜ.indicator f) := by
  have e : f =ᵐ[rays] (S.indicator f ⊔ Sᶜ.indicator f) := by
    filter_upwards [h.nonneg] with z hz
    by_cases a : z ∈ S <;> simp [a,hz]
  rw [listenAt, R.slot_congr h.toFrame e,
    R.slot_sup hx (h.crop ms) (h.crop ms.compl) (h.smaller (h.congr e) e.symm.le)]
  rfl

variable [BoxBranchAPI] (σ : K →+* Cp p) (J : Band K.G)

/-- Equation of label g at the actual slope. -/
abbrev beta (g : K.G) := branch p (twistEmb σ g) 0

lemma play_beta (g) : Playable (beta σ g) := .branch _ _

lemma listen_tier (n : ℕ) (g) (m : MeasurableSet s) (t i) :
    R.listenAt K (beta σ g ^ n) (tier p J g s t i) = R.leg σ J n s t (i,g) := by
  refine R.listen_slide ((tray_piece J _).strip m t) _
    ((play_beta σ g).pow n) ((play_letter σ (i,g)).pow n) ?_
  rw [map_pow]
  have h := (BoxBranchAPI.branch (twistEmb σ g) 0).phi i
  rw [zero_sub] at h
  exact h.pow_pow

/-- Solo reading for g. Used for J of short span. -/
abbrev solo (n : ℕ) (s t) (g : K.G) :=
  R.noteAt K (beta σ g ^ n) s t (J.fiber g)

lemma solo_le (h : J.span ≤ L p) (n) (m : MeasurableSet s) (t g) :
    R.solo σ J n s t g ≤ R.block σ J n s t := by
  have a := (play_beta σ g).pow n
  suffices Strip p (plate (J.fiber g) s t) →
      R.listenAt K (beta σ g ^ n) (plate (J.fiber g) s t) ≤ R.block σ J n s t
    from this (solo_strip J g h m t)
  refine by_tiers p J g m t ?_ ?_ ?_
  · intro _; rw [listenAt, R.slot_zero a, run_bot]; exact bot_le
  · intro i _
    rw [R.listen_tier σ J _ _ m]
    exact R.leg_le σ J n m t _
  · intro _ _ _ ms l r k
    rw [R.listen_crop a k ms]
    exact sup_le (l (k.crop ms)) (r (k.crop ms.compl))

lemma leg_le_solo (h : J.span ≤ L p) (n) (m : MeasurableSet s) (t i g) :
    R.leg σ J n s t (i,g) ≤ R.solo σ J n s t g := by
  rw [← R.listen_tier σ J _ _ m]
  exact R.slot_mono ((play_beta σ g).pow n) (tier_strip J g p m t i)
    (solo_strip J g h m t) (tier_le ..) _

lemma block_eq (c : ClearRun σ J) (n) (m : MeasurableSet s) (t) :
    R.block σ J n s t = Finset.univ.sup (R.solo σ J n s t) :=
  le_antisymm
    (R.le_leg_free σ n c m t fun a =>
      (R.leg_le_solo σ J c.short n m t a.1 a.2).trans (Finset.le_sup (Finset.mem_univ _)))
    (Finset.sup_le fun _ _ => R.solo_le σ J c.short n m t _)

lemma block_one (g) {a b} (h : b-a ≤ L p) (n : ℕ) (m : MeasurableSet s) (t) :
    R.block σ (.one g a b) n s t = R.noteAt K (beta σ g ^ n) s t (Set.Ico a b) := by
  have c : ClearRun σ (.one g a b) := by
    refine ⟨?_, clean_one ..⟩
    by_cases hab : a < b
    · have e : (Band.one g a b).slopes = Set.Ico a b := by
        ext z; exact ⟨fun ⟨_,hz⟩ => hz.1, fun hz => ⟨g,hz,rfl⟩⟩
      rwa [Band.span,Band.right,Band.left,e,csSup_Ico hab,csInf_Ico hab]
    · rw [Band.one_eq_bot (le_of_not_gt hab), Band.span_bot]; exact (L_pos p).le
  rw [R.block_eq σ _ c _ m, ← show (Band.one g a b).fiber g = Set.Ico a b by
    ext; simp [Band.fiber]]
  refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := R.solo σ _ _ _ _) (Finset.mem_univ g))
  intro k _
  by_cases e : k = g
  · subst k; exact le_rfl
  rw [solo, show (Band.one g a b).fiber k = ∅ by ext; simp [Band.fiber,e],
    R.note_empty ((play_beta σ k).pow n)]
  exact bot_le

open MeasureTheory

lemma box_block (m : MeasurableSet s) (n t) :
    (R.compose σ).box J s n t = R.block σ J n s t := by
  have e := NullMeasurableSet.toMeasurable_ae_eq (μ := ω) m.nullMeasurableSet
  have h := measurableSet_toMeasurable ω s
  exact le_antisymm
    (R.block_mono σ le_rfl le_rfl h m e.le (le_max_left ..))
    (R.block_mono σ le_rfl le_rfl m h e.symm.le (le_max_left ..))

lemma prism [O.OK] : Prism O (R.compose σ) σ where
  box_one := by
    intro n A r c hr a b t h s m k
    rw [R.box_block σ _ m, R.block_one σ _ h _ m, pow_one, noteAt]
    have w : Strip p (plate (Set.Ico a b) s t) :=
      .of_mask (mask_plate measurableSet_Ico Set.Ico_subset_Icc_self m _) (narrow_Icc h)
    rw [beta, R.prism_eq _ w]
    exact R.read w A (oFit_plate _ m h k) _ r (fun x => (hr x).symm)

section Test

variable {M : Model B}
open Model

omit [BoxBranchAPI] in
private lemma win_iff {x : AinfOrder p K} (hx : Playable x) {f : Image} (hf : Strip p f) :
    ∀ᶠ l in atTop, ∀ u, M.FloorTap u →
      (M.Wins (R.sea K l f) x (mic p K ∘ u) ↔ M.Ear (R.listenAt K x f) u) := by
  obtain ⟨l,h⟩ := R.wet hf hx
  filter_upwards [eventually_ge_atTop l] with k hk
  exact fun u tu => wins_fibre (R.well K hf) (R.clef hf hx)
    (h.trans ((R.well K hf).mono hk)) tu

omit [BoxBranchAPI] in
private lemma win_of {x : AinfOrder p K} (hx : Playable x) {f : Image} (hf : Strip p f)
    {u} (e : M.Ear (R.listenAt K x f) u) (l) :
    M.Wins (R.sea K l f) x (mic p K ∘ u) := by
  obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop l).and (R.win_iff (M := M) hx hf)).exists
  exact ((h u e.low).mpr e).mono ((R.well K hf).mono hk)

private def test (M : Model B) (l : ℕ) : FieldTest M K where
  ring := AinfOrder p K
  embed := algebraMap _ _
  letter := beta σ
  arena := (R.wall K l).tank M

private lemma pass (l) (q : Quiz K) {u}
    (e : M.Ear ((R.compose σ).box q.band q.cut q.order q.height) u) :
    (R.test σ M l).pass q u := by
  rw [R.box_block σ _ q.meas] at e
  intro g
  change M.Wins (R.sea K l (plate (q.band.fiber g) q.cut q.height))
    (beta σ g ^ q.order) (mic p K ∘ u)
  refine by_tiers p q.band g q.meas q.height ?_ ?_ ?_
  · rw [(R.wall K l).zero]
    exact (hears_bot.mpr (e.low.map (mic p K))).wins _
  · intro i
    apply R.win_of ((play_beta σ g).pow _) (tier_strip _ _ p q.meas _ i)
    rw [R.listen_tier σ _ _ _ q.meas]
    exact e.mono (R.leg_le σ _ _ q.meas _ _)
  · intro _ hf _ ms a b
    exact ((R.wall K l).tank M).patching _ hf _ ms ⟨a,b⟩

private lemma unfolds (M : Model B) (q : Quiz K) :
    ∀ᶠ l in atTop, Unfolds (R.compose σ) σ (R.test σ M l) q := by
  have adm g : Frame (q.plate g) := (solo_mask _ _ q.meas _).toFrame
  by_cases h : q.band.span ≤ L p
  · filter_upwards [eventually_all.mpr (fun g => R.win_iff (M := M)
      ((play_beta σ g).pow q.order) (solo_strip _ _ h q.meas q.height))] with l k
    refine ⟨adm,R.pass σ l q, ?_⟩
    intro _ c u low pass
    rw [R.box_block σ _ q.meas,R.block_eq σ _ ⟨h,c⟩ _ q.meas,ear_finset_sup _ _ low]
    exact fun g _ => (k g u low).mp (pass g)
  · exact .of_forall fun l => ⟨adm,R.pass σ l q,fun w => (h w).elim⟩

private lemma unfold_all (M : Model B) (qs : Finset (Quiz K)) {g : Image} (hg : Frame g) :
    ∃ F : FieldTest M K, F.arena.adm g ∧ ∀ q ∈ qs, Unfolds (R.compose σ) σ F q :=
  let ⟨l,h⟩ := ((eventually_all_finset qs).mpr fun q _ => R.unfolds σ M q).exists
  ⟨R.test σ M l,hg,h⟩

end Test
end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy

/-!
# Finite physical laws
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Reed

open Slots MT Analysis.Langlands.Square Mesh MeasureTheory
open scoped Echo.Console

variable {p : ℕ} [Fact p.Prime] {K : GField} {s c : Cut}
variable {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B] [BoxBranchAPI] (σ : K →+* Cp p)

omit [BoxBranchAPI] in
/-- a.e. inclusion factors via the measurable hull. -/
lemma hull (m : MeasurableSet c) (le : s ≤ᵐ[ω] c) :
    toMeasurable ω s ≤ᵐ[ω] c :=
  ae_le_set.mpr ((Measure.measure_toMeasurable_inter m.compl (measure_ne_top ω s)).trans
    (ae_le_set.mp le))

lemma box_lit (J : Band K.G) (m : MeasurableSet s) (n t) :
    Echo.Lit B ((R.compose σ).box J s n t) s (max t 0) := by
  rw [R.box_block σ _ m]
  exact R.mosaic_lit σ _ _ m t (all p)

lemma box_mono {J J' : Band K.G} (h : J ≤ J') (le : s ≤ᵐ[ω] c)
    {n n' : ℕ} (hn : n ≤ n') {t t'} (ht : t ≤ max t' 0) :
    (R.compose σ).box J s n t ≤ (R.compose σ).box J' c n' t' :=
  R.block_mono σ h hn (measurableSet_toMeasurable ω _) (measurableSet_toMeasurable ω _)
    (hull (measurableSet_toMeasurable ω _) (le.trans ae_le_toMeasurable)) ht

lemma box_or (J : Band K.G) (s c : Cut) (n t) :
    (R.compose σ).box J (s ∪ c) n t = (R.compose σ).box J s n t ⊔ (R.compose σ).box J c n t := by
  apply le_antisymm
  · have ms := measurableSet_toMeasurable ω s
    have mc := measurableSet_toMeasurable ω c
    refine le_trans ?_ (R.mosaic_or σ (stamp p J n) 0 (all p) ms mc t).le
    exact R.block_mono σ le_rfl le_rfl (measurableSet_toMeasurable ω _) (ms.union mc)
      (hull (ms.union mc) (.of_forall (Set.union_subset_union
        (subset_toMeasurable ω s) (subset_toMeasurable ω c)))) (le_max_left ..)
  · exact sup_le
      (R.box_mono σ le_rfl (.of_forall fun _ => Or.inl) le_rfl (le_max_left ..))
      (R.box_mono σ le_rfl (.of_forall fun _ => Or.inr) le_rfl (le_max_left ..))

variable [O.OK]

lemma cascade (J : Band K.G) (s : Cut) :
    Echo.Cascade ((R.compose σ).box J s) (ω.real s * J.mass) where
  bound n t :=
    (R.mosaic_lit σ _ _ (measurableSet_toMeasurable ω s) t (all p)).facts.bound
  mono hi h := R.box_mono σ le_rfl .rfl hi (le_max_of_le_left h)
  len n t := by
    simp only [compose,R.mosaic_len σ _ _ (all p) (measurableSet_toMeasurable ω s),
      area_stamp, Measure.real, measure_toMeasurable, Nat.cast_zero]
    ring
  drop n s' _ h := R.mosaic_drop σ _ _ (all p) (measurableSet_toMeasurable ω s) s' h

private lemma powered : Powered B (R.compose σ) σ where
  box_bound J s := (R.cascade σ J s).bound
  box_mono h a b c := R.box_mono σ h a b c
  box_len J s := (R.cascade σ J s).len
  box_sq J s := (R.cascade σ J s).sq
  box_trim J s := (R.cascade σ J s).trim
  box_drop J s := (R.cascade σ J s).drop
  box_contracts J s := (R.cascade σ J s).contracts
  box_union := R.box_or σ
  box_sup s n t h c := R.block_sup σ ⟨h,c⟩ n (measurableSet_toMeasurable ω s) t
  box_mul _ s _ t := R.mosaic_stable σ _ _ (all p) (measurableSet_toMeasurable ω s) t
  step_len J s _ _ h := (R.cascade σ J s).stair_len h
  step_sq J s _ _ h := (R.cascade σ J s).stair_sq h
  step_trim J s _ _ _ h := (R.cascade σ J s).stair_trim h
  step_drop J s := (R.cascade σ J s).stair_drop
  step_contracts J s _ _ _ h := (R.cascade σ J s).stair_contracts h
  box_fits s n _ _ k h le :=
    R.fits_stamp σ h n k (fun _ => le) (measurableSet_toMeasurable ω s)
  lit J _ m := R.box_lit σ J m
  unfold_all := R.unfold_all σ

/-- Physical properties of the finite jets. -/
theorem physical : Jets.Physical O R.jets where
  active _ σ := (R.powered σ).active
  high σ := (R.powered σ).high
  cast := R.overRat
  prism _ σ := R.prism σ
  cofactor _ := R.cofactor
  fitsAll := by
    intro _ σ h J s n t b le
    exact R.fits_stamp σ le n 0 (fun e => by simp [h] at e) (measurableSet_toMeasurable ω s)

end OAI.NumberTheory.Langlands.WeightMonodromy.Reed
