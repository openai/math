module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameRoute
import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Match.PostPrice
import OAI.NumberTheory.Langlands.ED.Pairing
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltBonus
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ED.Family

/-!
# Frame price change by extension and padding
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith MeasureTheory
open scoped Ac

attribute [local instance] rankCC

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {R : Arith} {P : R.B} {s : Scalar R}
  {Y Y' G : Type} [MeasurableSpace Y] [MeasurableSpace Y'] [MeasurableSpace G]


variable {S : Arith}

theorem split_post (L : AF R.B S.B)
    {A : Diagram d R.B} {B : Diagram d' R.B} {A' : Diagram d S.B} {B' : Diagram d' S.B}
    (i : ∀ w v, IsoA (L (A w ⊗ₒ B v)) (A' w ⊗ₒ B' v))
    (hi : ∀ {w w' v v'} (f : Division.Arrow w w') (g : Division.Arrow v v'),
      Fits (i w v) (i w' v') (L.map (A.map f ⊗ₐ B.map g)) (A'.map f ⊗ₐ B'.map g))
    {X} (k : TensorSplit A B X) :
    ∃ k' : TensorSplit A' B' (X.post L),
      baseSplit k' = (L.iso (baseSplit k)).trans (i 0 0) := by
  let j w v := (L.iso (k.iso (Set.mem_univ w) (Set.mem_univ v))).trans (i w v)
  let k' : TensorSplit A' B' (X.post L) := {
    hom := fun w v => (j w v).hom
    inv := fun w v => (j w v).inv
    hom_inv := fun _ _ _ _ => IsoA.hom_inv _
    inv_hom := fun _ _ _ _ => IsoA.inv_hom _
    natural := fun _ _ _ _ hw hw' hv hv' f g =>
      ((k.fits hw hw' hv hv' f g).map L).trans (hi f g)
  }
  have eq {w v u} (e : u = w.sum v) :
      k'.isoAt trivial trivial e = (L.iso (k.isoAt trivial trivial e)).trans (i w v) := by
    subst u
    simp [Splitting.isoAt]
    rfl
  exact ⟨k', eq _⟩


variable [PencilExtension.{0}] [Division.Laws] [R.Full]
  [StandardBorelSpace Y] [StandardBorelSpace Y']
  [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]
  {F : FramedList P d Y} {F' : FramedList P d' Y'} {r : Label (P ⊗ₒ P) G}

namespace Thread

variable (h : Thread s r F F')
include h

open Diagram in
theorem change_price [S.Full] {Q : S.B} {s₁ : Scalar S} {r₁ : Label (Q ⊗ₒ Q) G}
    {A : FramedList Q d Y} {B : FramedList Q d' Y'} (h₁ : Thread s₁ r₁ A B)
    (L : AF R.B S.B)
    (hh : ∀ {X : Diagram (d ⊕ d') R.B}, s.Horizontal X → s₁.Horizontal (X.post L))
    {a b : ℝ} (ha : 0 < a)
    (hr : ∀ X, brank (L X) = a * brank X)
    (hd : ∀ X, bdeg (L X) = a * bdeg X + b * brank X)
    (i : ∀ w v, IsoA (L (F.full w ⊗ₒ F'.full v)) (A.full w ⊗ₒ B.full v))
    (hi : ∀ {w w' v v'} (f : Division.Arrow w w') (g : Division.Arrow v v'),
      Fits (i w v) (i w' v') (L.map (F.full.map f ⊗ₐ F'.full.map g))
        (A.full.map f ⊗ₐ B.full.map g))

    (x y) {E} (he : MeasurableSet E)
    (hp : project (A.weave B r₁) E =
      (i 0 0).inv ≫ₐ L.map (project (F.weave F' r) E) ≫ₐ (i 0 0).hom) :
    A.crossPrice s₁ B r₁ x y E = F.crossPrice s F' r x y E := by
  obtain ⟨X,hx,⟨k⟩⟩ := h.exists_split
  obtain ⟨j,eq⟩ := split_post L i hi k
  rw [h.price hx k x y he, h₁.price (hh hx) j x y he]
  have p := h.paints hx k
  have p₁ := h₁.paints (hh hx) j
  have e := project_match (PostIso.post L X) p (integral_proj p₁) he he (by
    rw [h₁.integral.project_iso _ he, h.integral.project_iso _ he, eq, hp]
    simp [PostIso.post]
    exact (Mor.aid_seq _).symm)
  rw [e.price (hx.family h.valid) ((hh hx).family h₁.valid) p p₁ he he hr hd,
    div_self ha.ne', one_smul]


theorem post_price [S.Full] (m : Arith.Map R S)
    {Q : S.B} (j : IsoA (m.bundleAF P) Q) (x y) {E} (he : MeasurableSet E) :
    let r₁ := postPair m.toTMap m.rank_eq j j r
    let s₁ := scalarPost s m.toTMap
    let F₁ := F.post m.toTMap m.rank_eq j
    let F₁' := F'.post m.toTMap m.rank_eq j
    F₁.crossPrice s₁ F₁' r₁ x y E = F.crossPrice s F' r x y E := by
  dsimp only
  let k := posted m.toTMap m.rank_eq F j
  let k' := posted m.toTMap m.rank_eq F' j
  refine h.change_price (h.post m.toTMap m.rank_eq j) m.bundleAF
    (fun hx => horizontal_post m.toTMap m.rank_eq h.valid hx) (b := 0) one_pos ?_ ?_
    (fun w v => postPairIso m.toTMap (k.iso w) (k'.iso v)) ?_ _ _ he ?_
  · intro X; rw [one_mul]; exact m.rank_eq _
  · intro X; rw [one_mul, zero_mul, add_zero]; exact m.deg_eq _
  · intro w w' v v' f g
    have e := congrArg (fun z => (m.bundleT.mul (F.full w) (F'.full v)).inv ≫ₐ z)
      (congrArg₂ (· ⊗ₐ ·) (k.nat f) (k'.nat g))
    unfold Fits postPairIso
    exact Eq.trans (by strings! [m.bundleT]) (e.trans (by strings! [m.bundleT]))
  · rw [h.post_weave, postPair, (h.integral.post _ _).project_iso _ he,
      h.integral.project_post _ _ he]


theorem pad_price (N : R.B) (hn : 0 < brank N) (x y) {E} (he : MeasurableSet E) :
    (F.pad N).crossPrice s F' r x y E = F.crossPrice s F' r x y E := by
  refine h.change_price (h.pad N hn) (tRight N) (fun hx => hx.spect h.valid hn)
    (b := bdeg N) hn ?_ ?_ (fun w v => padPairIso (F.A w) (F'.A v) P N) ?_ _ _ he ?_
  · intro X; rw [mul_comm]; exact brank_tensor _ _
  · intro X
    exact (bdeg_tensor X N).trans (by ring)
  · intro w w' v v' f g
    change ((F.A.map f ⊗ₐ aid P) ⊗ₐ F'.full.map g) ⊗ₐ aid N ≫ₐ _ =
      _ ≫ₐ ((F.A.map f ⊗ₐ aid N) ⊗ₐ aid P) ⊗ₐ F'.full.map g
    unfold padPairIso padIso
    strings!
  · erw [h.pad_weave, (h.integral.cyl _).project_iso _ he,
      h.integral.project_cyl _ he]
    rfl


theorem rules : PairRules s r F F' where
  split hx i := ⟨h.paints hx i, fun x y _ => h.price hx i x y⟩
  integral := h.integral
  project_rect := h.project_rect
  extend hf M hπ h1 hgen q := by
    obtain ⟨X,hx,⟨i⟩⟩ := h.exists_split
    intro E he
    rw [h.price hx i _ _ he]
    apply price_extend (hx.family h.valid) (h.paints hx i) hf hπ h1 hgen _ E he
    intro A ha
    rw [← h.price hx i, q A ha]
    exact hgen.le _ (MeasurableSpace.measurableSet_generateFrom ha)
  map f g hf hg := by
    have k := h.read_map f g hf hg
    exact ⟨k.2.symm, fun x y _ he => h.price_read k x y he⟩
  pad N hn := by
    refine ⟨?_, fun x y _ => h.pad_price N hn x y⟩
    erw [h.pad_weave, Meter.iso_law, Meter.cyl_law]
    simp; exact hn
  post m _ i := by
    refine ⟨?_, fun x y _ => h.post_price m i x y⟩
    rw [h.post_weave, postPair_law]

end Thread


omit [Division.Laws] [StandardBorelSpace Y] in
theorem frame_rules (hs : s.Valid) (hr : Edge r) (h : F.Valid s r) :
    FrameRules s r F where
  horizontal := h.full hs hr.weak
  map := h.map
  pad := h.pad hs hr.weak
  proj_pad := h.proj_pad hs hr.weak
  leftComm := h.leftComm hs hr.weak
  rightComm W := (leftComm_iff_right hr.weak W).mp (h.leftComm hs hr.weak W)
  iso := h.iso hs hr.weak
  post m hm _ i := h.post m hm i hs hr.weak

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

end
end

/-!
# Strong frame transport
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith
open scoped Ac

variable {R S : Arith} {P : R.B} {Q : S.B}
  (m : Arith.Map R S) (hm : m.Strong)

theorem d_le_post (A : R.Bundle) (p : A.Cut) : A.d p ≤ (m.bundle A).d (m.g.sub p) := by
  apply A.d_le
  rintro U rfl
  rw [← m.fiber_sub, ← m.deg_eq,
    S.deg_iso (m.exactC.leftExact.objComp_isIso U).iso]
  exact (m.bundle A).deg_le_d_fiber _

include hm

theorem neutral_post (i : IsoA (m.bundleAF P) Q) (h : Bundle.Neutral P) :
    Bundle.Neutral Q :=
  ((hm.neutral_iff P).mpr h).of_iso (S.obj.iso i.symm)


theorem dPlus_post (i : IsoA (m.bundleAF P) Q) (t : ℝ) :
    Bundle.dPlus Q t = Bundle.dPlus P t := by
  unfold Bundle.dPlus
  erw [← hm.nil]
  exact congrArg EReal.toReal (Bundle.tiltSup_iso _ _ (S.obj.iso i) [] t)

theorem Clear.post {Y : Type} [MeasurableSpace Y] {y : Label P Y}
    (h : Clear y) (hp : Bundle.Neutral P) (i : IsoA (m.bundleAF P) Q) :
    Clear ((postLabel m.toAddMap m.rank_eq y).iso i) := by
  intro E he
  apply le_antisymm ((neutral_post m hm i hp).nonpos _)
  exact le_trans ((h _ he).ge.trans (d_le_post m P _))
    (Bundle.d_iso _ _ (S.obj.iso i) _).ge

theorem Edge.post [R.Full] {G : Type} [MeasurableSpace G] [Group G]
    [MeasurableMul₂ G] [StandardBorelSpace G]
    {r : Label (P ⊗ₒ P) G} (h : Edge r) (i : IsoA (m.bundleAF P) Q) :
    Edge (postPair m.toTMap m.rank_eq i i r) :=
  ⟨neutral_post m hm i h.neutral,
   (h.weak.post m.toTMap m.rank_eq i).cocycle,
   h.clear.post m hm (h.neutral.tensor h.neutral) _⟩


omit hm

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  (i : IsoA (m.bundleAF P) Q)

theorem post_law {Y : Type} [MeasurableSpace Y] (F : FramedList P d Y) :
    (F.post m.toTMap m.rank_eq i).m.law = F.m.law :=
  postPair_law ..

theorem post_rank {Y : Type} [MeasurableSpace Y] (F : FramedList P d Y) (w) :
    brank ((F.post m.toTMap m.rank_eq i).full w) = brank (F.full w) :=
  (brank_iso ((posted m.toTMap m.rank_eq F i).iso w)).symm.trans (m.rank_eq _)

include hm

variable {V : Type} [NormedAddCommGroup V] [MeasurableSpace V]

theorem firm_post_iff (F : Test P d V) :
    Firm (F.post m.toTMap m.rank_eq i) ↔ Firm F := by
  unfold Firm
  refine forall_congr' fun q => forall_congr' fun x => forall_congr' fun t => ?_
  rw [dPlus_post m hm ((posted m.toTMap m.rank_eq F i).iso _), post_rank, post_law]

theorem visible_post_iff (F : Test P d V) (x t) :
    VisibleCall (F.post m.toTMap m.rank_eq i) x t ↔ VisibleCall F x t := by
  unfold VisibleCall
  rw [dPlus_post m hm ((posted m.toTMap m.rank_eq F i).iso _), post_rank, post_law]


variable [PencilExtension.{0}] [Division.Laws] [R.Full] [S.Full]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V]
  {s : Scalar R} {r : Label (P ⊗ₒ P) (Rotation V)} (hs : s.Valid) (hr : Edge r)

include hs hr

theorem Partner.post {F : Test P d V} {B : Test P d' V}
    (h : Partner s r F B) (hb : B.Valid s r) :
    Partner (scalarPost s m.toTMap) (postPair m.toTMap m.rank_eq i i r)
      (F.post m.toTMap m.rank_eq i) (B.post m.toTMap m.rank_eq i) where
  valid := h.valid.post _ _ _ hs hr.weak
  compact := by rw [post_law]; exact h.compact
  neutral := neutral_post m hm ((posted _ _ F i).iso 0) h.neutral
  metric := by
    intro x x' E he z
    have t : Thread s r F B := ⟨hs,hr.weak,h.valid,hb⟩
    rw [t.post_price m i _ _ he, t.post_weave, postPair_law]
    exact h.metric x x' E he

theorem Reference.post {F : Test P d V} (h : Reference s r F) :
    ReferencePost m i F s r where
  reference := ⟨h.toPartner.post m hm i hs hr h.valid, by rw [post_law]; exact h.spans⟩
  firm := (firm_post_iff m hm i F).mpr
  partner hB := hB.post m hm i hs hr h.valid


omit hs hr hm

theorem frameProof : FrameAPI where
  clear_integral hp hc := hc.integral hp
  project_iso h i _ he := h.project_iso i he
  project_post h f hf _ he := h.project_post f hf he
  frame := frame_rules
  pair hs hr h h' := Thread.rules ⟨hs,hr.weak,h,h'⟩
  comm _ hr _ hp :=
    ⟨comm_iff_left hr.weak hp,
     (comm_iff_left hr.weak hp).trans (leftComm_iff_right hr.weak _)⟩
  project_eq_proj _ _ hy _ he := project_zero hy he
  post_edge hr m hm _ i := hr.post m hm i
  post_reference hs hr h m hm _ i := h.post m hm i hs hr

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
