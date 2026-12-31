module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Linked
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameEnd
import OAI.NumberTheory.Langlands.ED.Diagram.PostIso.Post
import OAI.NumberTheory.Langlands.ED.Ext
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DeviationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.IsoCut
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Integral
import OAI.NumberTheory.Langlands.Degree.HNMatch

/-!
# Reflecting hues across strong maps

Strong maps preserve prefixes. This conjugates mask cuts and
guarantees recovery of generated palettes after base change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections ED Arith Gauge MeasureTheory Filter Set
open scoped Ac RankMetric

attribute [local instance] rankCC costMeasurable costBorel

section

variable {R S : Arith} [R.Full] [S.Full] (m : Arith.Map R S) (hm : m.Strong)

local notation "route" => postRoute m.toTMap m.rank_eq
local notation "plan" => postPlan m.toTMap m.rank_eq

include hm in
theorem hn_post {X : R.B} {Y : S.B} (i : IsoA (m.bundleAF X) Y) (t) :
    (Bundle.hn Y).gt t = (route).cut (plan i) ((Bundle.hn X).gt t) := by
  have he : (Bundle.degree Y).profit = (Bundle.degree X).profit := by
    ext
    erw [← Bundle.dPlus_eq_profit, ← Bundle.dPlus_eq_profit]
    exact dPlus_post m hm i _
  apply Degree.match_gt he ((route).rk_cut _ _)
  exact (d_le_post m X _).trans (Bundle.d_iso _ _ (S.obj.iso i) _).ge

variable [Division] {d d' : Type} [Fintype d] [Fintype d']

section

variable {A : Diagram d R.B} {C : Diagram d S.B} {W : Width d}
  (p : Diagram.PostIso m.bundleAF A C) (j : Mask A W)

def Mask.post : Mask C W where
  iso := ((S.gen.iso (p.iso W)).symm.trans (m.g.iso j.iso)).trans (S.gen.iso (p.iso 0))
  section_cmp := by
    have k {w v} (a : Division.Arrow w v) :
        S.gen.map (C.map a) =
        ((S.gen.iso (p.iso w)).inv ≫ₐ m.g.map (R.gen.map (A.map a))) ≫ₐ
          (S.gen.iso (p.iso v)).hom := by
      change _ = (S.gen.map (p.iso w).inv ≫ₐ _) ≫ₐ S.gen.map (p.iso v).hom
      rw [← gen_post, Mor.seq_assoc, ← AF.map_seq, p.nat, ← AF.map_seq,
        ← Mor.seq_assoc, IsoA.inv_hom]
      simp
    rcases j.section_cmp with ⟨a,eq⟩ | ⟨a,eq⟩
    · exact .inl ⟨a, by rw [k, eq]; rfl⟩
    · exact .inr ⟨a, by rw [k, eq, Mor.seq_assoc]; rfl⟩

include hm in
theorem Mask.gt_post (t) :
    (j.post m p).gt t = (route).cut (plan (p.iso 0)) (j.gt t) := by
  unfold Mask.gt
  rw [hn_post m hm (p.iso W)]
  let k w := S.gen.iso (p.iso w)
  let x := (Bundle.hn (A W)).gt t
  change (((k W).inv ≫ₐ m.g.map j.iso.hom) ≫ₐ (k 0).hom).push ((k W).hom.push (m.g.sub x)) =
    (k 0).hom.push (m.g.sub (j.iso.hom.push x))
  rw [m.exactG.sub_push, Mor.seq_push, Mor.seq_push, ← Mor.seq_push (k W).hom,
    (k W).hom_inv]
  simp

end

variable {P : R.B} {Q : S.B} (i : IsoA (m.bundleAF P) Q)
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V]
  {r : Label (P ⊗ₒ P) (Rotation V)} {F : Test P d V} {B : Test P d' V}

local notation "r'" => postPair m.toTMap m.rank_eq i i r
local notation "F'" => FramedList.post m.toTMap m.rank_eq F i
local notation "B'" => FramedList.post m.toTMap m.rank_eq B i
local notation "Fp" => posted m.toTMap m.rank_eq F i

def basePlan (F : Test P d V) :
    (route).plan (F.full 0) ((F.post m.toTMap m.rank_eq i).full 0) :=
  (route).pair (plan (.refl _)) (plan i)

abbrev baseCut (F : Test P d V) :
    RankHom (BaseCuts F) (BaseCuts (F.post m.toTMap m.rank_eq i)) :=
  (route).cut (basePlan m i F)

omit [R.Full] [S.Full] [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem push_base : F.m.push (baseCut m i F) = (F').m :=
  send_pair ..

def postChart (n : Chart F) : Chart F' := n.push (baseCut m i F)

omit [R.Full] [S.Full] [InnerProductSpace ℝ V] in
theorem profile_post (n : Chart F) :
    (route).send (basePlan m i F) (profile n) = profile (postChart m i n) :=
  (Meter.snd_push _ _).symm

include hm in
omit [InnerProductSpace ℝ V] [NormedAddCommGroup V] in
theorem Mask.gt_posted {W} (j : Mask F.full W) (t) :
    (j.post m Fp).gt t = baseCut m i F (j.gt t) := by
  erw [j.gt_post m hm, baseCut, basePlan, pair_plan]; rfl

include hm in
theorem Hue.of_post (hf : HasMasks F) {n : Chart F'} (hn : Hue F' n) :
    ∃ p : Chart F, Hue F p ∧ postChart m i p = n := by
  apply Hue.recover hf ((route).scale _) hn.generated
  · exact hn.first.trans (push_base m i).symm
  · intro q x j t
    rw [← j.gt_posted m hm i, hn.gt]

omit [R.Full] [S.Full] in
theorem Spans.post (h : Spans F) : Spans F' := by
  unfold Spans
  rw [post_law]
  exact h

variable [FiniteDimensional ℝ V]

omit [S.Full] in
theorem Linked.of_post {p : Chart F} {n : Chart B}
    (h : Linked r' (postChart m i p) (postChart m i n)) :
    Linked r p n := by
  let f := (route).pair (basePlan m i F) (basePlan m i B)
  have hr : (route).send f (edge24 r (F.A 0) (B.A 0)) =
      edge24 r' ((F').A 0) ((B').A 0) := by
    unfold f basePlan
    rw [(route).send_edge24, send_pair]
  apply Lag.of_push ((route).pos f)
  change Lag ((route).send f (edge24 r _ _)) ((route).send f ((profile p).cyl _))
    ((route).send f ((profile n).lcyl _))
  rw [hr, (route).send_cyl, (route).send_lcyl, profile_post, profile_post]
  exact h

include hm

theorem Calibrated.of_post [PencilExtension.{0}] [BorelSpace V]
    {s : Scalar R} (hs : s.Valid) (hr : Edge r)
    (hf : F.Valid s r) (h : Calibrated F') : Calibrated F where
  firm := (firm_post_iff m hm i F).mp h.firm
  gt q x j t := by
    have eq := h.gt q x (j.post m Fp) t
    rw [j.gt_posted m hm i, ← push_base] at eq
    exact (route).injective _ eq
  slice q x t E he := by
    have k := integral_proj hf.paints
    have l := k.post _ m.rank_eq
    have hi : (Fp).Match F.m (F').m E E := by
      apply project_match _ hf.paints (l.iso _) he he
      erw [l.project_iso _ he, k.project_post _ m.rank_eq he]
      rfl
    have hs' := scalarPost_valid m.toTMap hs
    have hf' := hf.post _ m.rank_eq i hs hr.weak
    have hd := (hf'.full hs' (hr.post m hm i).weak).determined hs'
    have eq := h.slice q x t E he
    rwa [dPlus_post m hm ((hi.slice hd hf'.paints he).iso _), post_rank, post_law] at eq

end

/-- Calling and visibility statements for arbitrary placements. -/
theorem calibrationProof [Division] [Division.Laws] [PencilExtension.{0}] [Concentration] :
    Calibration where
  visible hs hr hx A B hA hB _ _ _ _ _ _ _ _ _ _ _ _ _ _ hab _ _ hp hw h := by
    obtain ⟨S, hS, m, hm, Q, i, u, hu, eq⟩ := hx
    have ha := (hA.post m hm i hs hr).reference
    have hb := hB.post m hm i hs hr hA.valid
    have K : Setting _ _ u := ⟨scalarPost_valid m.toTMap hs, hr.post m hm i, hu, eq⟩
    obtain ⟨e, ma⟩ := K.model ha
    have mb := K.partner_model hb ha ma
    obtain ⟨p,mp,ep⟩ := Hue.of_post m hm i h.masks.1
      (ma.hue K ha.valid ha.spans)
    obtain ⟨n,mn,en⟩ := Hue.of_post m hm i h.masks.2
      (mb.hue K hb.valid ((hab.spans hA.spans).post m i))
    obtain ⟨ht, hv⟩ := hab.visible hp hw h mp mn
      (Linked.of_post m i (by rw [ep]; exact K.palette_linked ha.valid ha.valid))
      (Linked.of_post m i (by rw [ep,en]; exact K.palette_linked hb.valid ha.valid))
    refine ⟨ht, (firm_post_iff m hm i _).mp (ma.call.firm K ha.valid ?_)⟩
    apply ma.isometry K ha ma.call
    intro x hx
    simp_rw [visible_post_iff m hm i]
    exact hv x hx
  partner hs hr hx A B hA hB h := by
    obtain ⟨S, hS, m, hm, Q, i, u, hu, eq⟩ := hx
    have ha := (hA.post m hm i hs hr).reference
    have hb := hB.post m hm i hs hr hA.valid
    have K : Setting _ _ u := ⟨scalarPost_valid m.toTMap hs, hr.post m hm i, hu, eq⟩
    obtain ⟨e, ma⟩ := K.model ha
    have mb := K.partner_model hb ha ma

    have hi := ma.isometry_of_firm K ha ma.call ((firm_post_iff m hm i _).mpr h)
    exact Calibrated.of_post m hm i hs hr hB.valid (mb.calibrated K hb.valid hi)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
