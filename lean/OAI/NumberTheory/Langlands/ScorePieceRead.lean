module

public import OAI.NumberTheory.Langlands.ScorePiece
public import OAI.NumberTheory.Langlands.WoundRead
import OAI.NumberTheory.Langlands.Union

/-!
# Read wound pieces over passive grids

Also: age pairing with static cuts and stability in rank distance.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open Langlands

open Langlands.ArithmeticIntersections Price _root_.MeasureTheory

variable {G : Type} [Group G] [Fintype G] [TopologicalSpace G] [DiscreteTopology G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : Arith} [R.Coherent] {X Y : R.Bundle}
    {r w : ℝ} {P : Profile G → X.Cut} (hs : IsSlots X r w P)
    {b : ℝ} {I : FBand b} {β : G}

include hs

variable {Ω : Type*} [Preorder Ω] [MeasurableSpace Ω] {D : Grid Ω Y.Cut}

lemma reads_scorePiece (I : FBand b) (β : G)
    {A : Score Y.Cut} {f : Ω → ℝ} (hf : D.Realizes A f) :
    ((Sb.pair X.gen Y.gen).reader D).Reads
      (fun ω => P (stamp I β (f ω))) (scorePiece X Y P I β A) :=
  IndepPair.reads_wound _ hf (hs.mono.comp (monotone_stamp I β))

lemma scorePiece_inf (I : FBand b) (β : G) (A B : Score Y.Cut) :
    scorePiece X Y P I β (A ⊓ B) =
      scorePiece X Y P I β A ⊓ scorePiece X Y P I β B :=
  IndepPair.wound_min _ (hs.mono.comp (monotone_stamp I β)) A B

section

variable {A B : Score Y.Cut} {a : ℝ} (hw : (stamp I β a).mass ≤ w)

include hw

omit [R.Coherent] in
private lemma lin (x : ℝ) (hx : x ∈ Set.Icc 0 a) :
    rk (P (stamp I β x)) = r * (I.len / Nat.card G) * x := by
  have hm := (Profile.mass_le_mass (monotone_stamp I β hx.2)).trans hw
  rw [hs.rk_slot_of_mass hm, stamp_mass, max_eq_left hx.1, mul_assoc]

lemma rk_scorePiece_inf (hA : A.InRange 0 a) (z : Y.Cut) :
    rk (scorePiece X Y P I β A ⊓ (Sb.pair X.gen Y.gen).right z) =
      r * (I.len / Nat.card G) * A.pair (.ind z) :=
  IndepPair.rk_wound_inf_right _ (hs.mono.comp (monotone_stamp I β)) (lin hs hw) hA z

lemma rk_scorePiece (hA : A.InRange 0 a) :
    rk (scorePiece X Y P I β A) = r * (I.len / Nat.card G) * A.mean :=
  IndepPair.rk_wound_linear _ (hs.mono.comp (monotone_stamp I β)) (lin hs hw) hA

lemma dist_scorePiece (hA : A.InRange 0 a) (hB : B.InRange 0 a) :
    dist (scorePiece X Y P I β A) (scorePiece X Y P I β B) =
      r * (I.len / Nat.card G) * A.d1 B :=
  IndepPair.rdist_wound_linear _ (hs.mono.comp (monotone_stamp I β)) (lin hs hw) hA hB

end

omit hs in
lemma _root_.OAI.NumberTheory.Langlands.IndepPair.iSup_inf_right
    {L M N : Type*}
    [CompleteLattice L] [Ranked L] [CutOK L]
    [CompleteLattice M] [Ranked M] [CutOK M]
    [CompleteLattice N] [Ranked N] (Q : IndepPair L M N)
    {ι : Type*} [Finite ι] {x : ι → L} (hx : iSupIndep x)
    {y : ι → N} (hy : ∀ i, y i ≤ Q.left (x i))
    (z : M) :
    (⨆ i, y i) ⊓ Q.right z = ⨆ i, y i ⊓ Q.right z := by
  have hl : (⨆ i, y i) ≤ Q.left (⨆ i, x i) :=
    iSup_le fun i => (hy i).trans (OrderHomClass.monotone _ (le_iSup x i))
  have hi : iSupIndep (fun i => Q.left (x i)) := Q.leftHom.map_indep hx
  calc
    _ = (⨆ i, y i) ⊓ Q.rect (⨆ i, x i) z := by
      rw [IndepPair.rect, ← inf_assoc, inf_eq_left.mpr hl]
    _ = _ := by
      rw [Q.iSup_rect, hi.meet (z := fun i => Q.rect (x i) z) hy (fun i => inf_le_left)]
      exact iSup_congr fun i => by rw [IndepPair.rect, ← inf_assoc, inf_eq_left.mpr (hy i)]

variable {A B : G → Score Y.Cut} {a : G → ℝ} (hw : (coat I a).mass ≤ w)

include hw

lemma reads_scorePieces {f : Ω → G → ℝ} (hf : ∀ g, D.Realizes (A g) (fun ω => f ω g))
    (hA : ∀ g, (A g).InRange 0 (a g)) :
    ((Sb.pair X.gen Y.gen).reader D).Reads
      (fun ω => P (coat I (f ω))) (⨆ g, scorePieces X Y P I A g) := by
  have hle : ∀ᵐ ω ∂D.law, f ω ≤ a := by
    change ∀ᵐ ω ∂D.law, ∀ g, f ω g ≤ a g
    exact ae_all_iff.mpr fun g => (((hf g).inRange_iff _ _).mp (hA g)).mono (fun _ h => h.2)
  refine (RectReader.reads_iSup fun g => reads_scorePiece hs I g (hf g)).congr ?_
  filter_upwards [hle] with ω h
  exact (slot_coat hs ((Profile.mass_le_mass (coat_le_coat le_rfl h)).trans hw)).symm

lemma scorePieces_inf_right (hA : ∀ g, A g ≤ .constant (a g)) (z : Y.Cut) :
    (⨆ g, scorePieces X Y P I A g) ⊓ (Sb.pair X.gen Y.gen).right z =
      ⨆ g, scorePieces X Y P I A g ⊓ (Sb.pair X.gen Y.gen).right z :=
  (Sb.pair X.gen Y.gen).iSup_inf_right ((stamps_fits hw).indep hs)
    (fun g => scorePiece_le_left hs I g (hA g)) z

lemma rk_scorePieces_inf (hA : ∀ g, (A g).InRange 0 (a g)) (z : Y.Cut) :
    rk ((⨆ g, scorePieces X Y P I A g) ⊓ (Sb.pair X.gen Y.gen).right z) =
      r * (I.len / Nat.card G) * ∑ g, (A g).pair (.ind z) := by
  have ha g := (hA g).2
  rw [scorePieces_inf_right hs hw ha,
    ((indep_scorePieces hs hw ha).mono (fun _ => inf_le_left)).rk_iSup,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => rk_scorePiece_inf hs ((stamps_fits hw).single_mass g)
    (hA g) z

lemma rk_scorePieces (hA : ∀ g, (A g).InRange 0 (a g)) :
    rk (⨆ g, scorePieces X Y P I A g) =
      r * (I.len / Nat.card G) * ∑ g, (A g).mean := by
  simpa using rk_scorePieces_inf hs hw hA ⊤

lemma scorePieces_inf (hA : ∀ g, A g ≤ .constant (a g)) (hB : ∀ g, B g ≤ .constant (a g)) :
    (⨆ g, scorePieces X Y P I (A ⊓ B) g) =
      (⨆ g, scorePieces X Y P I A g) ⊓ (⨆ g, scorePieces X Y P I B g) := by
  have hi := indep_scorePieces hs hw (Y := Y) (A := fun g => .constant (a g)) (fun _ => le_rfl)
  rw [hi.meet (monotone_scorePieces X Y P I hA) (monotone_scorePieces X Y P I hB)]
  exact iSup_congr fun g => scorePiece_inf hs I g _ _

omit hs hw in
lemma _root_.OAI.NumberTheory.Langlands.iSupIndep.rdist_iSup {N : Type*} [CompleteLattice N] [Ranked N] [CutOK N]
    {ι : Type*} [Fintype ι] {x y z : ι → N} (hx : iSupIndep x)
    (hy : y ≤ x) (hz : z ≤ x) :
    rdist (⨆ i, y i) (⨆ i, z i) = ∑ i, rdist (y i) (z i) := by
  have h : iSupIndep (fun i => y i ⊔ z i) :=
    hx.mono fun i => sup_le (hy i) (hz i)
  simp only [rdist_eq]
  rw [← iSup_sup_eq, h.rk_iSup, hx.meet hy hz,
    (hx.mono (fun i => inf_le_of_left_le (hy i))).rk_iSup, Finset.sum_sub_distrib]

lemma dist_scorePieces (hA : ∀ g, (A g).InRange 0 (a g)) (hB : ∀ g, (B g).InRange 0 (a g)) :
    dist (⨆ g, scorePieces X Y P I A g) (⨆ g, scorePieces X Y P I B g) =
      r * (I.len / Nat.card G) * ∑ g, (A g).d1 (B g) := by
  have hi := indep_scorePieces hs hw (Y := Y) (A := fun g => .constant (a g)) (fun _ => le_rfl)
  change rdist _ _ = _
  rw [hi.rdist_iSup (monotone_scorePieces X Y P I (fun g => (hA g).2))
    (monotone_scorePieces X Y P I (fun g => (hB g).2)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun g _ => dist_scorePiece hs ((stamps_fits hw).single_mass g)
    (hA g) (hB g)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
