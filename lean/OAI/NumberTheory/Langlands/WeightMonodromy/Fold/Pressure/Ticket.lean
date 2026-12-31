module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
public import OAI.NumberTheory.Langlands.EN.Errors
public import OAI.NumberTheory.Langlands.EN.ZoomBasic
import OAI.NumberTheory.Langlands.EntropyGeoMetric
import OAI.NumberTheory.Langlands.WeightMonodromy.Thick.Project
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Zoom tickets

A zoom state earns a ticket if its emitted probes through a given
prefix have capped areas at most a target + error. A lemma obtaining
such a ticket via a joint fee bound, and a descent lemma.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick

variable {K : LabelKit} {G : Geo K} {X : Lab K} {Y : ALab K}

/-- Ticket testing probes emitted along f. -/
def Ticket (Y : ALab K) (f : Lab.Map X Y.lab) (x : State G X) (m H E : ℝ) : Prop :=
  ∀ ⦃t⦄, 0 ≤ t → t ≤ H →
    ∀ z : Em G Y, z ≤ .c G Y t → Emit Y f x z.state → lon z.state ≤ area m H t + E

/-- Tile prefix read. -/
def prefixRead (K : GField) (p : Nat.Primes) (D W : ℝ) :
    ALab.Approx plan.N (tile K p D).label (tile K p W).label :=
  castRead K p D (tile K p W) (fun _ => 1)


variable {m H E t : ℝ}

/-- Descent through a prefix flag when the probe has no positive
kernel grade. -/
lemma Ticket.descend [EmCore G] {X Z : ALab K} (f : Z.Flag X Y)
    {x : State G X.lab} (hticket : Ticket Y f.p.toMap x m H E)
    (ht : 0 ≤ t) (ht' : t ≤ H) (z : Em G X) (hz : z ≤ .c G X t)
    (he : Emits X x z.state) (hk : Emit X f.i.toMap 0 z.state) :
    lon z.state ≤ area m H t + E := by
  have hu : rk (z.ker f) ≤ 0 :=
    (rk_mono ((Em.ker_le f (y := 0)).mpr hk)).trans Em.rk_zero.le
  change rk z ≤ _
  rw [← Em.rk_quot_add_ker f]
  refine (add_le_of_nonpos_right hu).trans (hticket ht ht' _ ?_
    (Emit.trans he (z.emit_quot f)))
  simpa using Em.quot_mono f hz

section

variable [EmErrorTheorem] [Control G] [Split G]

private lemma lon_upper (z : Em G Y) (q : State G Y.lab) (h : Emits Y q z.state) :
    rk z ≤ lon q := by
  change lon z.state ≤ _
  obtain ⟨a, _, _, ha, _⟩ := z.bounded
  by_contra! hh
  obtain ⟨b, hb⟩ := exists_lt (min a (-dist q 0 ^ 2 / (2 * (lon z.state - lon q))))
  rw [lt_min_iff, lt_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr hh))] at hb
  have hz := (show Em.c G Y b ≤ Em.c G Y a from EmCore.translate_le 0 hb.1.le).trans ha
  have hs := EmErrorTheorem.saturation z hz q h

  change _ + dist z.state (anchor ..)^2 ≤ _ at hs
  rw [dist_anchor_sq, dist_anchor_sq] at hs
  linarith only [hs, hb.2, sq_nonneg (dist q z.state), sq_nonneg (dist z.state 0)]

/-- Earn a ticket via a state jointly emitting the zoom ramp and
the tested probe. -/
lemma ticket_of_joint {f : Lab.Map X Y.lab} {x : State G X}
    (z : Em G Y) (q : State G Y.lab) (hz : Emits Y q z.state)
    (joint : ∀ y : State G Y.lab, Emit Y f x y → Emits Y q y)
    (area_z : ∀ s : ℝ, 0 ≤ s → s ≤ H → rk (z ⊓ .c G Y s) ≤ area m H s)
    (fee : lon q ≤ rk z + E) :
    Ticket Y f x m H E := by
  intro t ht ht' y hy he
  have hj := lon_upper (z ⊔ y) q (Em.emit_sup.mpr ⟨hz, joint _ he⟩)
  have hm := (rk_mono (inf_le_inf le_rfl hy)).trans (area_z t ht ht')
  change rk y ≤ _
  linarith only [hj, hm, fee, rk_sup_add_rk_inf z y]

end

/-- Cooling transfers emissions known after a positive radial contraction. -/
lemma emit_frost {G' : Geo K} {R : Solar G G'} (hf : R.Frost)
    {f : Lab.Map X Y.lab} {x : State G X} {y : State G Y.lab}
    (ht : 0 < t) (ht' : t ≤ 1)
    (he : Emit Y f (interp 0 x t) (interp 0 y t)) :
    Emit Y f (R x) (R y) := by
  rw [Emit, ← R.map_tens, ← R.map_push]
  apply hf.eq_of_interp_eq ht ht'
  rw [Emit, ← interp_tens, zero_tens_zero, push_interp, push_zero] at he
  exact he

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

/-!
# Ticket descent on the tile

A ticket on the prefix bounds a probe length if the probe lives
on the prefix after *any* positive contraction before cooling.
Here "lives" is expressed with emitter pull.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure

open EN Thick _root_.Filter

private lemma flag {I : Type} {s : LabScale I} (A B : Replica s.family)
    (fs : (i : I) → A.seq i →+ B.seq i) (hsur : ∀ i, Function.Surjective (fs i)) :
    ∃ (Z : ALab s.kit) (f : Z.Flag A.obj B.obj), f.p = A.hom B fs := by
  classical
  have ha : s.Regular (fun i => A.seq i) := A.obj.lab.ok_seq
  have hz := ha.mono (Y := fun i => (fs i).ker)
    (Eventually.of_forall fun i => logCard_le_of_injective Subtype.val_injective)
  let Z := s.make _ hz
  choose g hg using hsur
  refine ⟨Z.obj,
    ⟨Z.hom A (fun i => (fs i).ker.subtype), A.hom B fs,
      ⟨B.raw A g, (B.reps_raw A g).isMap⟩, ?_, ?_, ?_⟩, rfl⟩
  · intro z z'
    obtain ⟨zs, rfl⟩ := Z.surjective_cls z
    obtain ⟨zs', rfl⟩ := Z.surjective_cls z'
    rw [Z.hom_cls, Z.hom_cls, A.cls_eq_iff, Z.cls_eq_iff]
    exact fun h => h.mono fun _ he => Subtype.ext he
  · intro x
    constructor
    · obtain ⟨xs, rfl⟩ := A.surjective_cls x
      rw [A.hom_cls, ← B.cls_zero, B.cls_eq_iff]
      intro h

      let zs (i : I) : (fs i).ker := if h : fs i (xs i) = 0 then ⟨xs i, h⟩ else 0
      refine ⟨Z.cls zs, ?_⟩
      rw [Z.hom_cls, A.cls_eq_iff]
      filter_upwards [h] with i (hi : fs i (xs i) = 0)
      dsimp only [zs]
      rw [dite_eq_left hi]
      rfl
    · rintro ⟨z, rfl⟩
      obtain ⟨zs, rfl⟩ := Z.surjective_cls z
      rw [Z.hom_cls, A.hom_cls, ← B.cls_zero, B.cls_eq_iff]
      exact Eventually.of_forall fun i => (zs i).2
  · intro b
    change A.hom B fs (B.raw A g b) = _
    obtain ⟨bs, rfl⟩ := B.surjective_cls b
    rw [B.raw_cls, A.hom_cls, B.cls_eq_iff]
    exact Eventually.of_forall fun i => hg i _

variable {K : GField} {p : Nat.Primes} {D W : ℝ}

lemma prefixRead_reps (fs : (j : ℕ) → (tile K p D).cell j → (tile K p W).cell j)
    (h : ∀ j x, fs j ((tile K p D).red j x) = (tile K p W).red j x) :
    (tile K p D).rep.Reps (tile K p W).rep (prefixRead K p D W) fs := by
  have he : fs = fun j x => (tile K p W).red j (1 * literal K p D j x) := by
    funext j x
    rw [one_mul, ← h, red_literal]
  rw [he]
  exact castRead_reps _ _ _ _ _

lemma prefixRead_flag (K : GField) (p : Nat.Primes) (hw : W ≤ D) :
    ∃ (Z : ALab kit) (f : Z.Flag (tile K p D).label (tile K p W).label),
      f.p.toMap = (prefixRead K p D W).toMap := by
  let A := tile K p D
  let B := tile K p W
  let fs (j : ℕ) := (A.descend B (tile_ideal_mono K p hw) j).toAddMonoidHom
  have he (j x) : fs j (A.red j x) = B.red j x :=
    A.descend_red B (tile_ideal_mono K p hw) j x
  have hs (j) : Function.Surjective (fs j) := by
    intro y
    obtain ⟨x, rfl⟩ := B.surjective_red j y
    exact ⟨_, he j x⟩
  obtain ⟨Z, f, hf⟩ := flag A.rep B.rep fs hs
  refine ⟨Z, f, ?_⟩
  rw [hf]

  refine Lab.Map.ext fun x => ?_
  obtain ⟨xs, rfl⟩ := A.rep.surjective_cls x
  exact (A.rep.hom_cls B.rep fs xs).trans (prefixRead_reps (fun j => fs j) he xs).symm

/-- Descent after cooling: it suffices to live on the prefix at
some contracted scale. -/
lemma Ticket.descend_prefix {G G' : Geo kit} {R : Solar G G'} (hf : R.Frost)
    [EmErrorTheorem] [Control G] [Split G] [EmCore G']
    (hr : RatesOK G plan.N) (hw : W ≤ D)
    {m H E t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ H)
    {x : State G' (tile K p D).label.lab}
    (h : Ticket _ (prefixRead K p D W).toMap x m H E)
    (z : Em G' (tile K p D).label) (hz : z ≤ .c _ _ t)
    (he : Emits _ x z.state)
    (y : State G (tile K p D).label.lab) (hy : z.state = R y)
    {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (q : Em G (tile K p W).label)
    (hq : Emits _ (q.pull hr (prefixRead K p D W) 0).state (interp 0 y s)) :
    lon z.state ≤ area m H t + E := by
  obtain ⟨Z, f, hf'⟩ := prefixRead_flag K p hw
  rw [← hf'] at h
  apply Ticket.descend f h ht ht' z hz he

  have zero : R (0 : State G Z.lab) = 0 :=
    dist_eq_zero.mp ((R.norm _).trans (dist_self _))
  rw [hy, ← zero]
  apply emit_frost hf hs hs'
  rw [interp_self]
  refine Emit.trans_id ?_ hq
  rw [Em.emit_pull_iff, ← hf']
  constructor
  · rw [Low, anchor_zero, Emit, zero_tens_zero, push_zero]
  · rw [show f.p.toMap.comp f.i.toMap =
        Lab.Map.const _ (tile K p W).label.lab (0 : (tile K p W).label) from Lab.Map.ext f.p_i]
    exact emit_zero ..

end OAI.NumberTheory.Langlands.WeightMonodromy.Fold.Pressure
