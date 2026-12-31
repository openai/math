module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Turns
import OAI.ArithmeticGeometry.Langlands.MatchingDepthBounds
import OAI.NumberTheory.Langlands.BandMeasure

/-!
# Separation into tag pieces

A mosaic from stamping a band is stronger than each of its
tag-pieces separately; in clean narrow bands it is equivalent
to their join. In general one can still rebuild the mosaic
from the pieces, by paying a temperature charge (base optics).

Here a tag-piece lives along slopes in the band with a single
group label and a single winding number. In particular this
gives a cofactor estimate uniform in angular request and
temperature, when covering a band by many bands.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open ArithmeticGeometry.Langlands

open Analysis.Langlands.Square MT AinfOrder

variable {p : ℕ} [Fact p.Prime] {K : GField}

namespace Mesh

/-- Possible separation by paying, free if No is on. -/
def Brush (No : Prop) (x y : AinfOrder p K) : Prop :=
  ∃ r : ℚ, 0 ≤ r ∧ (No → r = 0) ∧ boxScale p _ r ∈ boxPair x y

variable {No : Prop} {x y z : AinfOrder p K}

lemma Brush.symm (h : Brush No x y) : Brush No y x := by
  rw [Brush, boxPair_comm]
  exact h

lemma brush_one (x : AinfOrder p K) : Brush No x 1 :=
  ⟨0,le_rfl,fun _ => rfl,(BoxMatch.one ..).scale⟩

lemma Brush.mul (h : Brush No x y) (k : Brush No x z) : Brush No x (y*z) := by
  obtain ⟨_,hr,h0,a⟩ := h
  obtain ⟨_,hs,k0,b⟩ := k
  exact ⟨_,add_nonneg hr hs,fun e => by rw [h0 e,k0 e,add_zero],
    by rw [boxScale_add _ _ hr hs]; exact boxPair_mul_mul a b⟩

lemma Brush.pow (h : Brush No x y) (n : ℕ) : Brush No x (y^n) := by
  induction n with
  | zero => rw [pow_zero]; exact brush_one x
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma brush_prod {ι : Type*} (s : Finset ι) (f : ι → AinfOrder p K)
    (h : ∀ i ∈ s, Brush No x (f i)) : Brush No x (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact brush_one x
  | insert _ _ hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.mul (ih h.2)

open NumberField

/-- Hypothesis for exact separation. -/
structure ClearRun (σ : K →+* Cp p) (J : Band K.G) : Prop where
  short : J.span ≤ L p
  clean : Slots.Clean K σ J

variable {σ : K →+* Cp p} {J : Band K.G}

lemma clear_sheet [BoxBranchAPI] (c : ClearRun σ J) {t} {a b : Tag K.G}
    (ha : (rise p t a.1,a.2) ∈ J) (hb : (rise p t b.1,b.2) ∈ J)
    (e : sheet p (twistEmb σ a.2) (-a.1) = sheet p (twistEmb σ b.2) (-b.1)) : a = b := by
  have l : J.right ≤ J.left + L p := by
    have h := c.short; unfold Band.span at h; linarith
  have i : a.1 = b.1 :=
    rise_unique (Set.Ico_subset_Ico le_rfl l (J.le_hull ha))
      (Set.Ico_subset_Ico le_rfl l (J.le_hull hb))
  rw [i] at ha e
  refine Prod.ext i (c.clean ha hb fun x => ?_)
  have h := ((BoxBranchAPI.branch _ _).sheet_iff _ _ le_rfl).mp e.symm x
  simp only [sub_self,Int.toNat_zero,pow_zero,pow_one] at h
  exact h

lemma brush_tag [BoxBranchAPI] (h : No → ClearRun σ J) {t} {a b : Tag K.G}
    (ha : (rise p t a.1,a.2) ∈ J) (hb : (rise p t b.1,b.2) ∈ J) (ne : a ≠ b) :
    Brush No (letter σ a) (letter σ b) := by
  have k := BoxBranchAPI.branch (twistEmb σ a.2) (-a.1)
  by_cases n : No
  · have d := k.match_diff (fun e => ne (clear_sheet (h n) ha hb e))
    exact ⟨_,d.nonneg,fun _ => rfl,d.scale⟩
  · have d : twistEmb σ a.2 ≠ twistEmb σ b.2 ∨ -a.1 ≠ -b.1 := by
      by_contra! w
      exact ne (Prod.ext (neg_inj.mp w.2) ((twistEmb_bijective σ).1 w.1))
    obtain ⟨_,e⟩ := k.match_exists d
    exact ⟨_,e.nonneg,fun z => (n z).elim,e.scale⟩

omit [Fact p.Prime] in
/-- Base slope region for tag a stamping J. -/
def tray (p : ℕ) (J : Band K.G) (a : Tag K.G) :=
  shell p ∩ {t | (rise p t a.1,a.2) ∈ J}

omit [Fact p.Prime] in
lemma tray_piece (J : Band K.G) (a : Tag K.G) : Piece p (tray p J a) :=
  (all p).inter ((J.measurableSet_fiber a.2).preimage (measurable_id'.add_const _))

lemma stamp_many {t} (ht : t ∈ shell p) (n : ℕ) :
    stamp p J n t = n • stamp p J 1 t := by
  classical
  ext a
  simp [count_stamp J _ ht]

lemma shave {t} (ht : t ∈ shell p) : (stamp p J 1 t).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]
  intro a; rw [count_stamp J _ ht]; split <;> simp

lemma word_powers (σ : K →+* Cp p) (s : Finset (Tag K.G)) (n : ℕ) :
    word σ (n • s.val) 0 = ∏ a ∈ s, (letter σ a)^n := by
  rw [word,pow_zero,mul_one,Multiset.map_nsmul,Multiset.prod_nsmul,Finset.prod_pow]; rfl

end Mesh

namespace Mesh

variable {I : Set ℝ}

lemma cover_spend (i : Piece p I) (s t) {d : ℝ} (hd : 0 ≤ d) :
    Slots.plate I s t ≤ spend .base p d (Slots.plate I s (t + d * L p * p)) := by
  intro z
  by_cases h : z ∈ s ×ˢ I
  · have hz : Real.exp z.2 ≤ p :=
      (Real.exp_le_exp.mpr (i.sub h.2).2.le).trans_eq (exp_L p)
    rw [spend,fade,radius,Real.exp_neg,div_inv_eq_mul]
    unfold Slots.plate; rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
    refine max_le (le_max_of_le_left (le_sub_iff_add_le.mpr ?_)) (le_max_right ..)
    exact le_max_of_le_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hz
      (mul_nonneg hd (L_pos p).le)))
  · rw [Slots.plate,Set.indicator_of_notMem h]
    exact fade_nonneg ..

end Mesh

namespace Reed

open Mesh NumberField Vox
open scoped Echo.Console

variable {B : Bank} {mode : Mode} {O : Optic B p mode}
variable (R : Reed O) [Echo.Console B] {I : Set ℝ} {s : Cut}

lemma note_time {x : AinfOrder p K} (hx : Playable x)
    (i : Piece p I) (m : MeasurableSet s) {t u : ℝ} (h : t ≤ u) :
    R.noteAt K x s t I ≤ R.noteAt K x s u I :=
  R.note_mono i i m m hx .rfl .rfl (le_max_of_le_left h) dvd_rfl

lemma note_split {x y : AinfOrder p K} (hx : Playable x) (hy : Playable y)
    {r : ℚ} (hr : 0 ≤ r) (charge : boxScale p _ r ∈ boxPair x y)
    (h : mode = .base ∨ r = 0)
    (i : Piece p I) (m : MeasurableSet s) (t : ℝ) :
    R.noteAt K (x*y) s t I ≤ R.noteAt K x s (t + r * L p * p) I ⊔
      R.noteAt K y s (t + r * L p * p) I := by
  let u := t + r * L p * p
  have le : Slots.plate I s t ≤ᵐ[rays] MT.spend mode p r (Slots.plate I s u) := by
    cases mode
    · exact .of_forall (cover_spend i s t (by exact_mod_cast hr))
    · have e : r = 0 := h.resolve_left (by simp)
      simpa [MT.spend,u,e] using Filter.EventuallyLE.refl (MeasureTheory.ae rays) (Slots.plate I s t)
  exact ((R.slot_mono (hx.mul hy) (i.strip m t)
    ((i.strip m u).spend mode (by exact_mod_cast hr)) le).trans
    (R.slot_split (i.strip m u) hx hy hr charge)) _

/-- Split a product back into its tags at some charge. -/
lemma split_charge {ι : Type*} (d : Finset ι) (x : ι → AinfOrder p K)
    (play : ∀ a ∈ d, Playable (x a))
    {No : Prop} (h : mode = .base ∨ No)
    (sep : ∀ a ∈ d, ∀ b ∈ d, a ≠ b → Brush No (x a) (x b)) :
    ∃ C : ℝ, 0 ≤ C ∧ (No → C = 0) ∧
      ∀ I, Piece p I → ∀ s, MeasurableSet s → ∀ t (P : Echo B.geo (𝓞 K)),
      (∀ a ∈ d, R.noteAt K (x a) s (t+C) I ≤ P) →
      R.noteAt K (∏ a ∈ d, x a) s t I ≤ P := by
  classical
  induction d using Finset.induction_on with
  | empty =>
    refine ⟨0,le_rfl,fun _ => rfl,fun I i s m t _ _ => ?_⟩
    rw [Finset.prod_empty,noteAt,listenAt,R.slot_one K (i.strip m t),run_bot]
    exact bot_le
  | insert a d ha ih =>
    rw [Finset.forall_mem_insert] at play sep
    obtain ⟨C,hc,z,k⟩ := ih play.2
      (fun b hb _ he => sep.2 b hb _ (Finset.mem_insert_of_mem he))
    obtain ⟨r,hr,zr,c⟩ := brush_prod d x
      (fun _ hb => sep.1 _ (Finset.mem_insert_of_mem hb) (by rintro rfl; contradiction))
    have := L_pos p
    refine ⟨r * L p * p + C, by positivity, fun e => by simp [zr e,z e],?_⟩
    intro I i s m t P g
    rw [← add_assoc, Finset.forall_mem_insert] at g
    rw [Finset.prod_insert ha]
    exact (R.note_split play.1 (.prod d x play.2) hr c (h.imp_right zr) i m t).trans
      (sup_le ((R.note_time play.1 i m (le_add_of_nonneg_right hc)).trans g.1)
        (k I i s m _ P g.2))

open MeasureTheory

variable [BoxBranchAPI] (σ : K →+* Cp p) (J : Band K.G)

/-- Box before hull operation on angles. -/
abbrev block (n) (s t) := R.mosaic σ (stamp p J n) 0 s t (shell p)

/-- One tag piece. -/
abbrev leg (n) (s t) (a) :=
  R.noteAt K (letter σ a ^ n) s t (tray p J a)

lemma play_letter (a) : Playable (letter σ a) := .branch _ _

omit [BoxBranchAPI] in
lemma note_fabric {x : AinfOrder p K} (hx : Playable x) (m : MeasurableSet s) (t) :
    R.Fabric s t (R.noteAt K x s t) :=
  ⟨m,fun i => R.sits_note i m hx t, fun i j => R.note_union i j m hx t⟩

lemma leg_le (n) (m : MeasurableSet s) (t a) :
    R.leg σ J n s t a ≤ R.block σ J n s t := by
  refine (R.note_fabric ((play_letter σ a).pow n) m t).le_local (stamp p J n)
    (tray_piece J a) ?_
  intro I i sub z hz l
  refine le_trans ?_ ((R.fabric σ _ 0 m t).mono i (all p) i.sub)
  rw [R.mosaic_flat σ _ _ hz l]
  apply R.note_mono i i m m (play_word σ _ _) .rfl .rfl (le_max_left ..)
  classical
  let d : Finset (Tag K.G) := ⟨_,shave (J := J) (i.sub hz)⟩
  have ha : a ∈ d := (mem_stamp J 1 (i.sub hz) _).mpr ⟨(sub hz).2, by decide⟩
  rw [stamp_many (i.sub hz), word_powers σ d]
  exact Finset.dvd_prod_of_mem _ ha

/-- Reconstitute from pieces. The charge vanishes in the clean case. -/
lemma le_leg (n : ℕ) (h : mode = .base ∨ ClearRun σ J) :
    ∃ C : ℝ, 0 ≤ C ∧ (ClearRun σ J → C = 0) ∧
      ∀ s, MeasurableSet s → ∀ t (P : Echo B.geo (𝓞 K)),
      (∀ a, R.leg σ J n s (t + C) a ≤ P) →
      R.block σ J n s t ≤ P := by
  classical
  let D := stamp p J 1 '' shell p
  have : Finite D := ((stamp p J 1).finite_range.subset (Set.image_subset_range _ _)).to_subtype
  let : Fintype D := Fintype.ofFinite _
  let d (x : D) : Finset (Tag K.G) := ⟨x.1, by rcases x with ⟨_,_,hz,rfl⟩; exact shave hz⟩
  have sep (x : D) (a) (ha : a ∈ d x) (b) (hb : b ∈ d x) (ne : a ≠ b) :
      Brush (ClearRun σ J) (letter σ a ^ n) (letter σ b ^ n) := by
    rcases x with ⟨_,_,hz,rfl⟩
    have l := brush_tag (σ := σ) id ((mem_stamp J 1 hz _).mp ha).1
      ((mem_stamp J 1 hz _).mp hb).1 ne
    exact (((l.pow n).symm).pow n).symm
  choose c hc zc k using fun x => R.split_charge (d x) (letter σ · ^ n)
    (fun a _ => (play_letter σ a).pow n) h (sep x)
  refine ⟨_, Finset.sum_nonneg (s := Finset.univ) (fun x _ => hc x),
    fun l => Finset.sum_eq_zero (fun x _ => zc x l), ?_⟩
  intro s m t P g
  refine (R.fabric σ _ 0 m t).le_local ((stamp p J n).pair (stamp p J 1)) (all p) ?_
  intro I i sub z hz l
  let x : D := ⟨_,z,sub hz,rfl⟩
  rw [R.mosaic_flat σ _ _ hz l.left, stamp_many (sub hz), word_powers σ (d x)]
  apply k x I i s m t
  intro a ha
  refine le_trans ?_ (g a)
  refine R.note_mono i (tray_piece J a) m m ((play_letter σ a).pow n)
    ?_ .rfl (le_max_of_le_left (add_le_add le_rfl
      (Finset.single_le_sum (fun y _ => hc y) (Finset.mem_univ x)))) dvd_rfl
  intro u hu
  refine ⟨sub hu, ((mem_stamp J 1 (sub hu) a).mp ?_).1⟩
  rw [l.right hu hz]
  exact ha

variable {J}

lemma le_leg_free (n) (c : ClearRun σ J) (m : MeasurableSet s) (t) {P}
    (h : ∀ a, R.leg σ J n s t a ≤ P) : R.block σ J n s t ≤ P := by
  obtain ⟨_,_,z,k⟩ := R.le_leg σ J n (.inr c)
  exact k s m t P (by rw [z c,add_zero]; exact h)

lemma block_mono {W : Band K.G} (le : J ≤ W) {n n'} (hn : n ≤ n')
    {s' : Cut} (m : MeasurableSet s) (m' : MeasurableSet s') (h : s ≤ᵐ[ω] s')
    {t t'} (ht : t ≤ max t' 0) :
    R.block σ J n s t ≤ R.block σ W n' s' t' :=
  R.mosaic_mono σ _ _ (all p) m m' (fun _ => stamp_mono le hn) le_rfl h ht

lemma leg_sup (n) (m : MeasurableSet s) (t) (J W : Band K.G) (a) :
    R.leg σ (J ⊔ W) n s t a = R.leg σ J n s t a ⊔ R.leg σ W n s t a := by
  unfold leg
  rw [show tray p (J ⊔ W) a = tray p J a ∪ tray p W a from
    Set.inter_union_distrib_left _ _ _]
  exact R.note_union (tray_piece J a) (tray_piece W a) m ((play_letter σ a).pow n) t

lemma block_sup {W : Band K.G} (c : ClearRun σ (J ⊔ W)) (n) (m : MeasurableSet s) (t) :
    R.block σ (J ⊔ W) n s t = R.block σ J n s t ⊔ R.block σ W n s t := by
  refine le_antisymm (R.le_leg_free σ n c m t ?_) (sup_le
    (R.block_mono σ le_sup_left le_rfl m m .rfl (le_max_left ..))
    (R.block_mono σ le_sup_right le_rfl m m .rfl (le_max_left ..)))
  intro a
  rw [R.leg_sup σ n m]
  exact sup_le_sup (R.leg_le σ J n m t a) (R.leg_le σ W n m t a)

lemma cofactor (h : mode = .base) : (R.compose σ).Cofactor := by
  classical
  intro _ b J W le
  obtain ⟨C,hC,-,k⟩ := R.le_leg σ (b.sup J) 1 (.inl h)
  refine ⟨C,hC,fun s t => ?_⟩
  have m := measurableSet_toMeasurable ω s
  refine (R.block_mono σ le le_rfl m m .rfl (le_max_left ..)).trans (k _ m t _ ?_)
  intro a
  clear le k
  induction b using Finset.induction_on with
  | empty =>
    rw [Finset.sup_empty,leg,show tray p (⊥ : Band K.G) a = ∅ from Set.inter_empty _,
      R.note_empty ((play_letter σ a).pow _)]
    exact bot_le
  | insert i b _ ih =>
    rw [Finset.sup_insert,Finset.sup_insert,R.leg_sup σ _ m]
    exact sup_le_sup (R.leg_le σ _ _ m _ a) ih

end Reed
end OAI.NumberTheory.Langlands.WeightMonodromy
