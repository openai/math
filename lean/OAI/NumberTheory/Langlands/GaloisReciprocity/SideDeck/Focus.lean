module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Installed.CameraLaw
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Mask
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck.Pack
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Focus

/-!
# Focus law and exact splitting on the generated lenses

For an endpoint mask pair, we construct at each label the projection
(`Focuses`) onto the smaller lens screen. The smaller lens is the crop
by the joint mask marker. This is exact since realizations are zoned.
By generation, cropping lands in the smaller screen; also by generation
each element of that screen is in the larger one. Use generation again to
promote labelwise focus to unique exact focusing beam.

The markers for a partition split the whole screen, by packing.
-/

@[expose] public section

noncomputable section

/-! ## Focusing an installed lens at one label -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : LowDeck k b F}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

variable (m : U.Mask X) (n : V.Mask Y)

/-- Marker on the joint mask. -/
def marker (F : Surface K S) (d : Shot) (m : U.Mask X) (n : V.Mask Y) (A) :
    (F.lens d X Y).screen.Cut A :=
  (F.left d X Y).cut (F.into m.starts ⊤) ⊓ (F.right d X Y).cut (F.into n.starts ⊤)

/-- Properties of the projection at one label. -/
structure Focuses (F : Surface K S) (d : Shot) (m : U.Mask X) (n : V.Mask Y)
    (f : (F.lens d X Y).screen.Cut A → (F.lens d U V).screen.Cut A) : Prop where
  inf (x y) : f (x ⊓ y) = f x ⊓ f y
  sup (x y) : f (x ⊔ y) = f x ⊔ f y
  left (x) : f ((F.left d X Y).cut x) = (F.left d U V).cut ((F.res m).cut x)
  right (y) : f ((F.right d X Y).cut y) = (F.right d U V).cut ((F.res n).cut y)
  onto : Function.Surjective f
  size (x) : d.area X Y * rk (x ⊓ marker F d m n A) = d.area U V * rk (f x)
  dist (x y) : let z := marker F d m n A; (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z

local notation "ap" U:arg => k.aper (b.r.tile A) w d.p (-t) 0 (Shape.thick U)

section
variable (r : D.Ready) (h : d.Setting k .low X Y w t)
variable {l : Sight (F.slot X) (F.slot Y)} (P : D.Pose d l w t A)
include r h

private theorem cut_single (x : l.screen.Cut A) :
    P.cut (x ⊓ l.left.cut (F.into m.starts ⊤)) = P.cut x ⊓ (ap U) := by
  have le : P.cut x ≤ ap Y :=
    ((P.mono le_top).trans_eq (P.top_lens r h)).trans inf_le_right
  rw [P.inf, P.left, pair, r.sp_into h.broad_left, r.sp_top (grow m.starts h.broad_left),
    r.sp_top h.broad_right, inf_comm _ (k.aper _ _ _ _ _ (Side.low.form Y.thick)),
    ← inf_assoc]
  exact congrArg (· ⊓ _) (inf_eq_left.mpr le)

include P in
private theorem dist_single [Arith.EvalRank] (g : l.Generates)
    (x y : l.screen.Cut A) :
    let z := l.left.cut (F.into m.starts ⊤)
    (x ⊔ y) ⊓ z = x ⊓ z ⊔ y ⊓ z := by
  apply P.inj
  rw [P.sup, cut_single m r h P, cut_single m r h P, cut_single m r h P, P.sup]
  exact r.zone_sup_mask h m (P.zone r h g x) (P.zone r h g y)
end

namespace Installed

variable [Arith.EvalRank] (r : D.Installed)
variable (h : d.Setting k .low X Y w t)
variable (P : D.Pose d (F.lens d X Y) w t A) (Q : D.Pose d (F.lens d U V) w t A)

omit [Arith.EvalRank] in
private theorem dist_double {L : Type*} [Lattice L] (a b : L)
    (ha : ∀ x y, (x ⊔ y) ⊓ a = x ⊓ a ⊔ y ⊓ a)
    (hb : ∀ x y, (x ⊔ y) ⊓ b = x ⊓ b ⊔ y ⊓ b) (x y) :
    (x ⊔ y) ⊓ (a ⊓ b) = x ⊓ (a ⊓ b) ⊔ y ⊓ (a ⊓ b) := by
  simp only [← inf_assoc, ha, hb]

local notation "mark" => marker F d m n A
local notation "L" => F.left d X Y
local notation "N" => F.right d X Y
local notation "L'" => F.left d U V
local notation "N'" => F.right d U V

section
include r h P

private theorem distrib (x y) :
    (x ⊔ y) ⊓ mark = x ⊓ mark ⊔ y ⊓ mark :=
  dist_double _ _ (dist_single m r.toReady h P (r.gen _ _ _))
    (dist_single n r.toReady h.flip P.flip (Sight.Generates.flip (r.gen _ _ _))) x y

omit [Arith.EvalRank] in
private theorem stamped :
    P.cut mark = ap U ⊓ ap V := by
  rw [marker, P.input, pair, r.sp_into h.broad_left, r.sp_into h.broad_right,
    r.sp_top (grow m.starts h.broad_left), r.sp_top (grow n.starts h.broad_right)]
  rfl

private theorem entersL (x) :
    P.cut ((L).cut x ⊓ mark) = Q.cut ((L').cut ((F.res m).cut x)) := by
  rw [P.inf, P.left, Q.left, r.stamped m n h P]
  exact (r.pair_mask_two h m n x ⊤).trans (by rw [Beam.cut_top])

private theorem entersN (y) :
    P.cut ((N).cut y ⊓ mark) = Q.cut ((N').cut ((F.res n).cut y)) := by
  rw [P.inf, P.right, Q.right, r.stamped m n h P]
  exact (r.pair_mask_two h m n ⊤ y).trans (by rw [Beam.cut_top])

open scoped RankMetric

private theorem enters (z) :
    P.cut (z ⊓ mark) ∈ Set.range Q.cut := by
  refine Sight.Generates.induct (r.gen d X Y)
    (fun z => P.cut (z ⊓ mark) ∈ Set.range Q.cut) ?_ ?_ ?_ ?_ ?_ z
  · rintro x y ⟨a,ea⟩ ⟨b,eb⟩
    refine ⟨a ⊓ b, ?_⟩
    rw [Q.inf, ea, eb, ← P.inf, inf_inf_inf_comm, inf_idem]
  · rintro x y ⟨a,ea⟩ ⟨b,eb⟩
    refine ⟨a ⊔ b, ?_⟩
    rw [Q.sup, ea, eb, ← P.sup, ← r.distrib m n h P]
  · let := Ranked.metricSpace ((F.lens d X Y).screen.Cut A)
    exact Q.topology.2.preimage (P.topology.1.comp (continuous_id.inf continuous_const))
  · exact fun x => ⟨_, (r.entersL m n h P Q x).symm⟩
  · exact fun y => ⟨_, (r.entersN m n h P Q y).symm⟩

omit [Arith.EvalRank] in
include m n in
private theorem lifts (z) :
    Q.cut z ∈ Set.range P.cut := by
  refine Sight.Generates.induct (r.gen d U V)
    (fun z => Q.cut z ∈ Set.range P.cut) ?_ ?_ ?_ ?_ ?_ z
  · rintro x y ⟨a,ea⟩ ⟨b,eb⟩
    exact ⟨a ⊓ b, by rw [P.inf, ea, eb, Q.inf]⟩
  · rintro x y ⟨a,ea⟩ ⟨b,eb⟩
    exact ⟨a ⊔ b, by rw [P.sup, ea, eb, Q.sup]⟩
  · let := Ranked.metricSpace ((F.lens d U V).screen.Cut A)
    exact P.topology.2.preimage Q.topology.1
  · intro x
    refine ⟨(L).cut (F.into m.starts x) ⊓ (N).cut (F.into n.starts ⊤), ?_⟩
    rw [P.input, pair, r.sp_into h.broad_left, r.sp_into h.broad_right, Q.left]
    rfl
  · intro y
    refine ⟨(L).cut (F.into m.starts ⊤) ⊓ (N).cut (F.into n.starts y), ?_⟩
    rw [P.input, pair, r.sp_into h.broad_left, r.sp_into h.broad_right, Q.right]
    rfl

include Q in
private theorem found : ∃ f, Focuses (A := A) F d m n f := by
  choose f eq using r.enters m n h P Q
  exact ⟨f, {
    dist := r.distrib m n h P
    left x := Q.inj ((eq _).trans (r.entersL m n h P Q x))
    right y := Q.inj ((eq _).trans (r.entersN m n h P Q y))
    inf x y := by
      apply Q.inj
      rw [Q.inf, eq, eq, eq, ← P.inf, inf_inf_inf_comm x mark, inf_idem]
    sup x y := by
      apply Q.inj
      rw [Q.sup, eq, eq, eq, ← P.sup, r.distrib m n h P]
    onto z := by
      obtain ⟨x,hx⟩ := r.lifts m n h P Q z
      refine ⟨x, Q.inj ?_⟩
      rw [eq, P.inf, hx, r.stamped m n h P]
      exact inf_eq_left.mpr ((Q.mono le_top).trans_eq
        (Q.top_lens r.toReady (h.mono m.starts n.starts)))
    size x := by rw [← P.size, ← Q.size, eq]
  }⟩

end

include r

theorem at_label (on : d.On X Y) : ∃ f, Focuses (A := A) F d m n f := by
  by_cases a : d.Aims X Y
  · obtain ⟨w,g⟩ := (a.eventually_wide (k := k) (s := .low)).exists
    obtain ⟨t,h⟩ := g.exists
    obtain ⟨P⟩ := r.pose h A
    obtain ⟨Q⟩ := r.pose (h.mono m.starts n.starts) A
    exact r.found m n h P Q
  have zero := r.law.unlit on a
  have z' : d.area U V = 0 := le_antisymm
    ((d.contact_mono m.starts n.starts).trans_eq zero) (d.area_nonneg ..)
  have b (x : (F.lens d X Y).screen.Cut A) :=
    (F.lens d X Y).screen.trivial_cut (r.dark a) x
  have s (y : (F.lens d U V).screen.Cut A) :=
    (F.lens d U V).screen.trivial_cut (r.rank_zero (on.mask m n) z') y
  exact ⟨fun _ => ⊤, {
    dist _ _ := (b _).trans (b _).symm
    size _ := by rw [zero, z', zero_mul, zero_mul]
    onto y := ⟨⊥, (s y).symm⟩
    left _ := (s _).symm
    right _ := (s _).symm
    inf _ _ := (s _).symm
    sup _ _ := (s _).symm
  }⟩

end Installed

end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

/-! ## Focus law and splitting -/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck

open ArithmeticIntersections Seat Filter _root_.MeasureTheory

variable {R : Arith} {K : Sky} {S : Static} {k : Seat R K} {b : MountOp S R}
variable {F : Surface K S} {D : LowDeck k b F}
variable {X Y U V : Shape K} {d : Shot} {w t : ℝ} {A : Alphabet}

namespace Installed

variable (r : D.Installed) (on : d.On X Y)
include r on

section
variable (m : U.Mask X) (n : V.Mask Y)

local notation "B" => Sight.screen (F.lens d X Y)
local notation "C" => Sight.screen (F.lens d U V)
local notation "a" => d.area X Y
local notation "c" => d.area U V

theorem lip {f : (B).Cut A → (C).Cut A} (p : Focuses F d m n f) :
    ∃ s, 0 ≤ s ∧ RankBound f s := by
  rcases (d.area_nonneg U V).eq_or_lt with h|h
  · refine ⟨0, le_rfl, fun x y _ => ?_⟩
    have z := (C).trivial_cut (A := A) (r.rank_zero (on.mask m n) h.symm)
    rw [z (f y), z (f x), zero_mul, sub_self]
  · have nn := d.area_nonneg X Y
    refine ⟨a / c, div_nonneg nn h.le, fun x y le => ?_⟩
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀' h).mpr
    rw [mul_sub, ← p.size, ← p.size, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (narrow_rank le _) nn

variable [Arith.EvalRank]

theorem findFocus :
    ∃ u, F.IsFocus d m n u ∧ ∀ A, Focuses (A := A) F d m n u.cut := by
  choose f p using fun A => r.at_label (A := A) m n on
  let g (A) : RankLip ((B).Cut A) ((C).Cut A) := {
    toFun := f A
    monotone := by
      intro x y le
      apply inf_eq_left.mp
      rw [← (p A).inf, inf_eq_left.mpr le]
    map_bot := by simpa using (p A).left ⊥
    map_top := by simpa using (p A).left ⊤
    bound := r.lip on m n (p A)
  }
  have ok := Sight.Generates.glue (r.gen d X Y)
    ((F.left d U V).comp (F.res m))
    ((F.right d U V).comp (F.res n))
    g (fun A => ⟨(p A).inf, (p A).sup⟩) (fun x => (p _).left x) (fun y => (p _).right y)
  exact ⟨ok.toBeam,
    ⟨ok.exact, Beam.ext (fun x => (p _).left x), Beam.ext (fun y => (p _).right y)⟩,
    fun A => p A⟩

end

variable [Arith.EvalRank]

omit on in
theorem hasFocus : F.HasFocus where
  unique on m n := by
    obtain ⟨u,hu,_⟩ := r.findFocus on m n
    refine ⟨u, hu, fun v hv =>
      Sight.Generates.beam_eq (r.gen _ _ _) hv.exact hu.exact ?_ ?_⟩
    · intro A x
      rw [← Beam.cut_comp, ← Beam.cut_comp, hv.left, hu.left]
    · intro A y
      rw [← Beam.cut_comp, ← Beam.cut_comp, hv.right, hu.right]

section
variable (m : U.Mask X) (n : V.Mask Y)

local notation "proj" => Surface.HasFocus.focus r.hasFocus on m n
local notation "M" => marker F d m n A

theorem focuses (A) :
    Focuses (A := A) F d m n (proj).cut := by
  obtain ⟨u,hu,p⟩ := r.findFocus on m n
  rw [← r.hasFocus.eq_focus on m n hu]
  exact p A

theorem home : (proj).cut M = ⊤ := by
  have p := r.focuses on m n A
  rw [marker, p.inf, p.left, p.right, Surface.res, Surface.res,
    r.slot.crop_into, r.slot.crop_into, Beam.cut_top, Beam.cut_top, inf_idem]

theorem away {U' V' : Shape K} (m' : U'.Mask X) (n' : V'.Mask Y)
    (apart : U.Apart U' ∨ V.Apart V') :
    (proj).cut (marker F d m' n' A) = ⊥ := by
  have p := r.focuses on m n A
  rw [marker, p.inf, p.left, p.right, Surface.res, Surface.res]
  rcases apart with l|r'
  · rw [r.slot.crop_into_of_apart _ _ l, Beam.cut_bot, bot_inf_eq]
  · rw [r.slot.crop_into_of_apart _ _ r', Beam.cut_bot, inf_bot_eq]

theorem scale (z : (F.lens d X Y).screen.Cut A) :
    d.area U V / d.area X Y * rk ((proj).cut z) = rk (z ⊓ M) := by
  rcases (d.area_nonneg X Y).eq_or_lt with e|e
  · have t := r.rank_zero on e.symm
    rw [← e, div_zero, zero_mul, (F.lens d X Y).screen.trivial_cut t (_ ⊓ _),
      Rack.rk_top, t]
  · rw [div_mul_eq_mul_div, ← (r.focuses on m n A).size]
    exact mul_div_cancel_left₀ _ e.ne'

theorem marker_rank : rk M = d.area U V / d.area X Y := by
  have eq := r.scale on m n (A := A) ⊤
  rw [Beam.cut_top, Rack.rk_top, top_inf_eq] at eq
  rw [← eq]
  rcases (d.area_nonneg U V).eq_or_lt with e|e
  · rw [← e, zero_div, zero_mul]
  · rw [(r.rank (on.mask m n)).mpr e, mul_one]

theorem disjoint {U' V' : Shape K} (m' : U'.Mask X) (n' : V'.Mask Y)
    (apart : U.Apart U' ∨ V.Apart V') :
    Disjoint M (marker F d m' n' A) := by
  apply Disjoint.symm
  apply disjoint_iff.mpr
  symm
  apply eq_of_le_of_rk_ge bot_le
  rw [← r.scale on, r.away on _ _ _ _ apart]
  simp
end

omit r on [Arith.EvalRank] in
private theorem map_finite {L M : Type*} [Lattice L] [Lattice M] [OrderBot L] [OrderBot M]
    {ι : Type*} (f : L → M) (sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (bot : f ⊥ = ⊥)
    (s : Finset ι) (x : ι → L) :
    f (s.sup x) = s.sup (fun i => f (x i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [bot]
  | @insert i s h ih => rw [Finset.sup_insert, sup, ih, Finset.sup_insert]

variable {ι : Type} [Fintype ι] {J T : ι → Shape K}
variable (p : d.Panes X Y J T)

local notation "M" i:arg => marker F d (p.left i) (p.right i) A
local notation "proj" i:arg => Surface.HasFocus.focus r.hasFocus on (p.left i) (p.right i)

private theorem paste (x : ∀ i, (F.lens d (J i) (T i)).screen.Cut A) :
    ∃ y, ∀ i, (proj i).cut y = x i := by
  choose u hu using fun i => (r.focuses on (p.left i) (p.right i) A).onto (x i)
  refine ⟨Finset.univ.sup (fun i => u i ⊓ M i), fun i => ?_⟩
  have f := r.focuses on (p.left i) (p.right i) A
  rw [map_finite _ f.sup (Beam.cut_bot ..)]
  have here : (proj i).cut (u i ⊓ M i) = x i := by rw [f.inf, r.home, inf_top_eq, hu]
  apply le_antisymm
  · apply Finset.sup_le
    intro j _
    by_cases e : i = j
    · subst j; exact here.le
    · rw [f.inf, r.away on _ _ _ _ (p.apart e), inf_bot_eq]
      exact bot_le
  · rw [← here]
    exact Finset.le_sup (f := fun j => (proj i).cut (u j ⊓ M j)) (Finset.mem_univ i)

private theorem splitPanes :
    Split (F.lens d X Y).screen (fun i => (F.lens d (J i) (T i)).screen)
      (fun i => proj i) (fun i => d.area (J i) (T i) / d.area X Y) where
  nonneg _ := div_nonneg (d.area_nonneg ..) (d.area_nonneg ..)
  pos i rank := by
    have pos := (r.rank (on.mask (p.left i) (p.right i))).mp rank
    exact div_pos pos (pos.trans_le (d.contact_mono (p.left i).starts (p.right i).starts))
  exact i := (r.hasFocus.isFocus on _ _).exact
  onto x := r.paste on p x
  rk_eq {A} z := by
    simp_rw [r.scale on]
    symm
    refine full_pack (by simp) _ (fun i => (r.focuses on _ _ A).dist)
      (fun _ _ ne => r.disjoint on _ _ _ _ (p.apart ne)) ?_ z
    simp_rw [r.marker_rank on]
    rw [← Finset.sum_div, ← p.sum, Rack.rk_top]
    rcases (d.area_nonneg X Y).eq_or_lt with e|e
    · rw [r.rank_zero on e.symm, ← e, div_zero]
    · rw [(r.rank on).mpr e, div_self e.ne']

omit on in
theorem focusLaw : F.FocusLaw :=
  ⟨r.hasFocus, fun on _ _ p => r.splitPanes on p⟩

end Installed
end OAI.NumberTheory.Langlands.GaloisReciprocity.SideDeck
