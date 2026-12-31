module

public import OAI.Probability.Langlands.Amal.Pure
public import OAI.NumberTheory.Langlands.GenerationAPI
public import OAI.NumberTheory.Langlands.TensorDense
import OAI.NumberTheory.Langlands.WireRealizationProof
import OAI.NumberTheory.Langlands.PreRange
import OAI.NumberTheory.Langlands.GenerationCutMap
import OAI.NumberTheory.Langlands.LengthPieces
import OAI.NumberTheory.Langlands.AI.AIRank
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination

/-!
# Pure tests to rectangle independence

Tensor law realization. For a pure rank law, after restricting to any PP
condition on the left slots, every PP pair on the right slots computes with
rank scaled by the rank of that condition. Thus one gets rectangle independence
on the generated category, permitting the tensor extension theorem to be used.
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {C M : Ac.{0}} [Abel M] [Measured M]


variable {X Y Z U V W : C}

lemma restrictedRank (L : AF C M) (S : ∀ X, Sb (L X))
    (strict : ∀ ⦃X Y⦄ (f : Mor X Y),
      (L.map f).push (S X) = (L.map f).range ⊓ S Y)
    (h : Mor U W) (k : Mor V W) :
    (len M).sb (S U ⊓ L.preRange h k) =
      (len M).sb (S U) -
        (len M).sb ((L.map (bip.desc h k)).push (S _)) +
          (len M).sb ((L.map k).push (S _)) := by
  have mono {X Y} (f : Mor X Y) : (L.map f).push (S X) ≤ S Y :=
    (strict f).trans_le inf_le_right
  have hd : (L.map (bip.desc h k)).push (S _) =
      (L.map h).push (S U) ⊔ (L.map k).push (S V) := by
    apply le_antisymm
    · rw [bip.desc, L.map_add, L.map_seq, L.map_seq]
      apply Mor.push_add_le_of <;> rw [Mor.seq_push]
      · exact le_sup_of_le_left ((L.map h).push_mono (mono _))
      · exact le_sup_of_le_right ((L.map k).push_mono (mono _))
    · apply sup_le
      · conv_lhs => rw [← bip.inl_desc h k, L.map_seq, Mor.seq_push]
        exact Mor.push_mono _ (mono _)
      · conv_lhs => rw [← bip.inr_desc h k, L.map_seq, Mor.seq_push]
        exact Mor.push_mono _ (mono _)
  have hi : (L.map h).push (S U) ⊓ (L.map k).range =
      (L.map h).push (S U) ⊓ (L.map k).push (S V) := by
    rw [strict k, ← inf_assoc, inf_eq_left.mpr (inf_le_left.trans (mono _))]

  have e := (len M).sb_push_add (L.map h) (S U ⊓ (L.map h).pull (L.map k).range)
  rw [Mor.push_inf_pull, hi, inf_assoc (S U),
    inf_eq_right.mpr ((L.map h).ker_le_pull _)] at e
  rw [AF.preRange, hd]
  linear_combination
    (len M).sb_push_add (L.map h) (S U) - e +
    (len M).modular ((L.map h).push (S U)) ((L.map k).push (S V))

lemma pairRank (F : AF C M) (h : Mor U W) (k : Mor V W) :
    (len M).sb (F.preRange h k) =
      len M (F U) - (len M).rk (F.map (bip.desc h k)) + (len M).rk (F.map k) := by
  simpa [Length.rk] using restrictedRank F (fun _ => ⊤) (by simp) h k

namespace Pure

variable {F : AF C M} {H : BiAF C C M} (p : Pure F H)
    (f : Mor X Z) (g : Mor Y Z)
include p

lemma push (h : Mor U V) :
    (len M).sb (((H.left X).map h).push ((H.right U).preRange f g)) =
      (len M).sb (F.preRange f g) * (len M).rk (F.map h) :=
  ((len M).rk_incl_seq ..).symm.trans (p.sub f g h)

lemma rank (X) (h : Mor U V) :
    (len M).rk ((H.left X).map h) =
      len M (F X) * (len M).rk (F.map h) := by
  simpa [AF.preRange, Length.rk] using p.push (aid X) (aid X) h


lemma side (U) :
    (len M).sb ((H.right U).preRange f g) =
      (len M).sb (F.preRange f g) * len M (F U) := by
  simpa using p.push f g (aid U)

lemma strict (h : Mor U V) :
    ((H.left X).map h).push ((H.right U).preRange f g) =
      ((H.left X).map h).range ⊓ (H.right V).preRange f g := by
  refine (len_faithful M).sb_eq (le_inf (Mor.push_le_range ..)
    (Mor.sends_iff_push.mp ((H.rightAT h).sends_preRange f g))) ?_
  have e : (len M).rk (((H.left X).map h) ≫ₐ ((H.right V).preRange f g).proj) =
      (len M (F X) - (len M).sb (F.preRange f g)) * (len M).rk (F.map h) := p.quo f g h
  have t := (len M).rk_seq_add ((H.left X).map h) ((H.right V).preRange f g).proj
  rw [Sb.ker_proj, e, p.rank] at t
  rw [p.push]
  linear_combination - t

lemma rectangle (h : Mor U W) (k : Mor V W) :
    (len M).sb ((H.right U).preRange f g ⊓ (H.left X).preRange h k) =
      (len M).sb (F.preRange f g) * (len M).sb (F.preRange h k) := by
  rw [restrictedRank (H.left X) (fun A => (H.right A).preRange f g)
      (fun _ _ l => p.strict f g l), p.side, p.push, p.push,
    pairRank F h k, mul_add, mul_sub]

end Pure


variable {D : Ac.{0}} [Abel D]

omit [Measured M] in
lemma hom_preRange {F : AF C D} {G : AF C M}
    (t : F.pp.Hom G.pp) (f : Mor X Z) (g : Mor Y Z) :
    (t (X := X) (F.preRange f g) : Sb (G X)) = G.preRange f g := by
  rw [AF.preRange, AF.preRange, ← Mor.push_top, ← Mor.push_top]
  change t (F.pp.pre f (F.pp.map g ⊤)) = G.pp.pre f (G.pp.map g ⊤)
  rw [t.app_pre, t.app_map, t.app_top]

variable [Measured D]

lemma ppMap {F : AF C D} {G : AF C M} {j : AF D M} {r}
    (hj : j.Scales r) (e : AI (F.seq j) G) :
    ∃ t : F.pp.Hom G.pp, ∀ {X} (P : Sb (F X)),
      (len M).sb (t (X := X) P) = r * (len D).sb P := by
  let m : CutMap F G := ⟨.id C, j, e, r, hj⟩
  refine ⟨m.ppMap, ?_⟩
  intro X P
  change (len M).sb (m.ppMap (X := X) P) = _
  rw [m.ppMap_app]
  change (len M).sb ((e.app X).hom.push (j.sub P)) = _
  rw [Length.sb_push_monic _ (IsoA.hom_monic _), hj.sb_mul]

variable [Tensor C] {F : AF C D}

abbrev whisk (F : AF C D) (U : C) : AF C D := (tRight U).seq F


section
omit [Measured D]

omit [Tensor C] in
lemma whiskIso (F : AF C D) {G H : AF C C} (e : AI G H)
    (f : Mor X Z) (g : Mor Y Z) :
    (F.map (e.app X).hom).push ((G.seq F).preRange f g) =
      (H.seq F).preRange f g := by
  let d := e.post F
  change (d.app X).hom.push _ = _
  refine le_antisymm (Mor.sends_iff_push.mp (d.hom.sends_preRange f g)) ?_
  rw [(d.app X).push_eq_pull]
  exact d.inv.sends_preRange f g

def mkTensor (gen : F.Generates)
    (t : ∀ U, F.pp.Hom (whisk F U).pp) :
    TensorPP F.pp.toRawPP where
  cyl U := (t U).app
  cyl_top U := (t U).app_top
  cyl_bot U := (t U).app_bot
  cyl_sup U := (t U).app_sup
  cyl_inf U := (t U).app_inf
  cyl_map U := (t U).app_map
  cyl_pre U := (t U).app_pre
  cyl_nat := by
    intro X U V h P
    obtain ⟨_, _, f, g, rfl⟩ := gen.present (X := X) P
    rw [hom_preRange, hom_preRange]
    exact Mor.sends_iff_push.mp ((((tensorBi C).post F).rightAT h).sends_preRange f g)

  cyl_assoc := by
    intro X P U V
    obtain ⟨_, _, f, g, rfl⟩ := gen.present (X := X) P
    rw [hom_preRange, hom_preRange]
    change (F.map _).push ((t V) (X := X ⊗ₒ U)
      (F.preRange (f ▷ₐ U) (g ▷ₐ U))) = _
    rw [hom_preRange]
    let e : AI ((tRight U).seq (tRight V)) (tRight (U ⊗ₒ V)) :=
      ⟨fun X => tAssoc X U V, fun h => by
        simpa only [tMap_aid] using! tAssoc_nat h (aid U) (aid V)⟩
    exact whiskIso F e f g
  cyl_unit := by
    intro X P
    obtain ⟨_, _, f, g, rfl⟩ := gen.present (X := X) P
    rw [hom_preRange]
    let e : AI (tRight (tUnit C)) (.id C) :=
      ⟨tRUnit, fun h => tRUnit_nat h⟩
    exact whiskIso F e f g

lemma lcyl (T : TensorPP F.pp.toRawPP)
    (X : C) (h : Mor U W) (k : Mor V W) :
    T.lcyl X (Y := U) (F.preRange h k) = ((tLeft X).seq F).preRange h k := by
  change (F.map _).push (T.cyl _ _ ) = _
  have r : (T.cyl X (X := U) (F.preRange h k) : Sb (F _)) =
      (whisk F X).preRange h k :=
    hom_preRange (G := whisk F X) (T.cylHom X) h k
  rw [r]
  let e : AI (tRight X) (tLeft X) :=
    ⟨fun Y => tBraid Y X, fun f => tBraid_nat f (aid X)⟩
  exact whiskIso F e h k

end


/-- Rectangle equation in PP-pair form. -/
def Box (F : AF C D) : Prop :=
  ∀ {X Y Z U V W} (f : Mor X Z) (g : Mor Y Z) (h : Mor U W) (k : Mor V W),
    (len D).sb (F.preRange (f ▷ₐ U) (g ▷ₐ U) ⊓ F.preRange (X ◁ₐ h) (X ◁ₐ k)) =
      (len D).sb (F.preRange f g) * (len D).sb (F.preRange h k)

lemma box_transfer {G : AF C M}
    (p : PureTensor G)
    (t : F.pp.Hom G.pp) (ht : ∀ {X} (P : Sb (F X)),
      (len M).sb (t (X := X) P) = (len D).sb P) :
    Box F := by
  intro X Y Z U V W f g h k
  have i {X} (P Q : Sb (F X)) :
      (t (X := X) (P ⊓ Q) : Sb (G X)) =
        (t (X := X) P : Sb (G X)) ⊓ t (X := X) Q := t.app_inf (X := X) P Q
  rw [← ht, i, ← ht, ← ht]
  rw [hom_preRange, hom_preRange, hom_preRange, hom_preRange]
  exact p.toPure.rectangle f g h k

lemma Box.horiz (box : Box F) (U) (f : Mor X Y) :
    (len D).rk ((whisk F U).map f) = len D (F U) * (len D).rk (F.map f) := by
  rw [mul_comm]
  simpa [tMap_aid, Length.rk, AF.preRange, whisk, tRight]
    using box (aid Y) f (aid U) (aid U)


lemma Box.indep (box : Box F) (gen : F.Generates) (T : TensorPP F.pp.toRawPP)
    (P : Sb (F X)) (Q : Sb (F U)) :
    (len D).sb (T.rect (X := X) (Y := U) P Q) =
      (len D).sb P * (len D).sb Q := by
  obtain ⟨_, _, f, g, rfl⟩ := gen.present P
  obtain ⟨_, _, h, k, rfl⟩ := gen.present Q
  have r : (T.cyl U (X := X) (F.preRange f g) : Sb (F _)) =
      (whisk F U).preRange f g :=
    hom_preRange (G := whisk F U) (T.cylHom U) f g
  rw [TensorPP.rect, r, lcyl]
  exact box f g h k

lemma Box.upgrade [GenerationAPI] [TensorRealization.{0}] (box : Box F) (gen : F.Generates)
    (unit : len D (F (tUnit C)) = 1) :
    ∃ (_ : Tensor D) (_ : TensorMeasured D), Nonempty F.Monoidal := by
  have H (U) : ∃ t : F.pp.Hom (whisk F U).pp, ∀ {X} (P : Sb (F X)),
      (len D).sb (t (X := X) P) = len D (F U) * (len D).sb P := by
    obtain ⟨j, hj, ⟨e⟩⟩ := gen.lift (whisk F U) ((len D).nonneg (F U))
      (fun _ _ f => box.horiz U f)
    exact ppMap hj e
  choose t ht using H
  let S : WireSys C := {
    toRankPP := F.rankPP
    ten := mkTensor gen t
    len_unit := ((len D).sb_top _).trans unit

    len_cyl U {X} P := by
      change (len D).sb ((t U) (X := X) P) =
        (len D).sb P * (len D).sb (⊤ : Sb (F U))
      rw [Length.sb_top, ht, mul_comm]
  }
  have : S.Independent := ⟨fun P Q => box.indep gen S.ten P Q⟩
  let R : S.Realization F :=
    ⟨gen.subquot, .id _, fun _ _ _ h => h, fun _ P => ⟨P, rfl⟩⟩
  obtain ⟨_, tm, m, _⟩ := S.upgrade_realization F R (fun _ => rfl)
  exact ⟨_, tm, ⟨m⟩⟩

public theorem tensorLawAPI [GenerationAPI] [TensorRealization.{0}] : TensorLawAPI where
  realize {C M _ _ _} G p := by
    obtain ⟨D, _, _, F, j, gen, hj, ⟨e⟩⟩ := GenerationAPI.factor G
    have h {X Y} (f : Mor X Y) :
        (len D).rk (F.map f) = (len M).rk (G.map f) :=
      (hj.rk_eq _).symm.trans (e.rk_eq f)
    obtain ⟨t, ht⟩ := ppMap hj e
    have box : Box F := box_transfer p t (fun P => (ht P).trans (one_mul _))
    have u : len D (F (tUnit C)) = len M (G (tUnit C)) := by
      simpa using h (aid (tUnit C))
    obtain ⟨_, tm, ⟨m⟩⟩ := box.upgrade gen (u.trans p.unit)
    exact ⟨D, _, _, _, tm, m.promote, gen, fun _ _ f => h f⟩

end OAI.Probability.Langlands.Amal
