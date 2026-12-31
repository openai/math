module

public import OAI.NumberTheory.Langlands.ThroughBlend

/-!
# Blend naturalities

Extensionality on raw sequences; compatibility of blend with moves and
reindex composition.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open scoped Ac

open Cloud Filter

variable [Serre.Available.{0}] [Brew]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable (r : V.Reindex U) (P : I → Cloud) (Q : J → Cloud)
variable (e : ∀ j, Emb (P (r j)) (Q j))

section
variable (U)
local notation "A" => U.brew P

/-- Two multiplicative maps out of the brew agreeing on raw sequences agree
everywhere (provided one preserves identity). -/
lemma bmat_ext {C : Ac} (obj : (A).N → C)
    (a b : ∀ X Y, (A).W.Mat X Y → Mor (obj X) (obj Y))
    (a1 : ∀ X, a X X (aid _) = aid _)
    (asq : ∀ X Y Z f g, a X Z (f ≫ₐ g) = a X Y f ≫ₐ a Y Z g)
    (bsq : ∀ X Y Z f g, b X Z (f ≫ₐ g) = b X Y f ≫ₐ b Y Z g)
    (he : ∀ X Y f, a X Y (U.bmat P X Y f) = b X Y (U.bmat P X Y f)) :
    ∀ X Y f, a X Y f = b X Y f := by
  intro X Y f
  obtain ⟨u, v, ⟨g, _, hg⟩, hf⟩ := U.bmat_clear P X Y f
  have h : a X X (U.bmat P X X u) ≫ₐ a X Y f = a X X (U.bmat P X X u) ≫ₐ b X Y f := by
    rw [← asq, he X X, ← bsq, hf, he]
  rw [← Mor.aid_seq (a X Y f), ← Mor.aid_seq (b X Y f), ← a1, ← hg, asq X X X, Mor.seq_assoc,
    h, Mor.seq_assoc]

end

variable [Blend]
namespace Reindex

local notation "L" => U.brew P
local notation "H" => V.brew Q
local notation "eM" => r.mix P Q e

lemma mix_move (m : ∀ i, (P i).S.Move) (n : ∀ j, (Q j).S.Move)
    (he : ∀ᶠ j in V.f, (e j).Move (m (r j)) (n j)) :
    (eM).Move (U.bmove _ m) (V.bmove _ n) := by
  intro X Y f
  refine U.bmat_ext P (fun x => (H).W.wire ((eM).F x))
    (fun _ _ g => (eM).mat ((L).R.stored.move (U.cls m) g))
    (fun _ _ g => (H).R.stored.move (V.cls n) ((eM).mat g)) ?_ ?_ ?_ ?_ X Y f
  · intro X; simp
  · intros; rw [Stored.move_seq, Emb.mat_seq]
  · intros; rw [Emb.mat_seq, Stored.move_seq]
  · intro X Y f
    rw [← bmat_move, mix_bmat, mix_bmat, ← bmat_move]
    apply bmat_congr_ae
    filter_upwards [he] with j hj using hj _

lemma brook_move (m : ∀ i, (P i).S.Move) :
    (r.brook P).Move (U.bmove _ m) (V.bmove _ (fun j => m (r j))) :=
  mix_move _ _ _ _ _ _ (Eventually.of_forall fun _ => Emb.id_move _)

lemma brook_id {X Y} (f : (L).W.Mat X Y) :
    ((Reindex.id U).brook P).mat f = f := by
  refine U.bmat_ext P ((L).W.wire)
    (fun _ _ => ((Reindex.id U).brook P).mat) (fun _ _ g => g)
    (fun _ => Emb.mat_aid ..) (fun _ _ _ _ _ => Emb.mat_seq ..)
    (fun _ _ _ _ _ => rfl) (fun _ _ _ => brook_bmat ..) X Y f

lemma brook_comp {K : Type} {W : UFrame K} (t : W.Reindex V)
    {X Y} (f : (L).W.Mat X Y) :
    ((r.comp t).brook P).mat f = (t.brook _).mat ((r.brook P).mat f) := by
  refine U.bmat_ext P (fun x => (W.brew _).W.wire (((r.comp t).brook P).F x))
    (fun _ _ => ((r.comp t).brook P).mat)
    (fun _ _ g => (t.brook _).mat ((r.brook P).mat g))
    (fun _ => Emb.mat_aid ..) (fun _ _ _ _ _ => Emb.mat_seq ..) ?_ ?_ X Y f
  · intros; rw [Emb.mat_seq, Emb.mat_seq]
  · intros; rw [brook_bmat, brook_bmat, brook_bmat]; rfl

lemma brook_blend (R : I → Cloud) (b : ∀ i, Emb (P i) (R i))
    {X Y} (f : (L).W.Mat X Y) :
    (r.brook R).mat ((U.blend P R b).mat f) =
      (V.blend _ _ (fun j => b (r j))).mat ((r.brook P).mat f) := by
  refine U.bmat_ext P (fun x => (V.brew _).W.wire ((r.brook R).F ((U.blend P R b).F x)))
    (fun _ _ g => (r.brook R).mat ((U.blend P R b).mat g))
    (fun _ _ g => (V.blend _ _ (fun j => b (r j))).mat ((r.brook P).mat g))
    ?_ ?_ ?_ ?_ X Y f
  · intros; rw [Emb.mat_aid, Emb.mat_aid]
  · intros; rw [Emb.mat_seq, Emb.mat_seq]
  · intros; rw [Emb.mat_seq, Emb.mat_seq]
  · intros; rw [blend_bmat, brook_bmat, brook_bmat, blend_bmat]; rfl

lemma brook_tint (B : Cloud) {K : Type} (W : UFrame K)
    {X Y} (f : (U.brew fun _ => B).W.Mat X Y) :
    (r.brook _).mat ((U.tint B W).mat f) =
      (V.tint B W).mat ((r.brook _).mat f) :=
  r.brook_blend _ _ _ f

end Reindex

variable (U)

lemma blend_move (R : I → Cloud) (b : ∀ i, Emb (P i) (R i))
    (m : ∀ i, (P i).S.Move) (n : ∀ i, (R i).S.Move)
    (hb : ∀ᶠ i in U.f, (b i).Move (m i) (n i)) :
    (U.blend P R b).Move (U.bmove _ m) (U.bmove _ n) :=
  Reindex.mix_move _ _ _ _ _ _ hb

lemma tint_move (B : Cloud) (W : UFrame J) (m : I → B.S.Move) :
    (U.tint B W).Move (U.bmove _ m) (U.bmove _ (fun i => W.bmove _ fun _ => m i)) :=
  U.blend_move _ _ _ _ _ (Eventually.of_forall fun _ => W.bdiag_move ..)

omit [Serre.Available.{0}] [Brew] [Blend] in
lemma twins_store_of_forall (S : I → Store) {t : ∀ i, (S i).Region}
    {m n : ∀ i, (S i).Move} (h : ∀ i, (S i).Twins (t i) (m i) (n i)) :
    (U.store S).Twins (U.cls t) (U.cls m) (U.cls n) := by
  constructor
  · ultra with i; exact (h i).agree
  · ultra with i; exact (h i).inf

variable {U}

lemma Reindex.brook_carries (t : ∀ i, (P i).S.Region) :
    (r.brook P).Carries (U.cls t) (V.cls fun j => t (r j)) := by
  choose m n h using fun i => (P i).S.exists_twins (t i)
  refine ⟨_, _, _, _, (U.twins_store_of_forall _ h).agree, ?_,
    r.brook_move P m, r.brook_move P n⟩
  exact V.twins_store_of_forall _ (fun j => h (r j))

lemma tint_carries (U : UFrame I) (B : Cloud) (W : UFrame J) (t : I → B.S.Region) :
    (U.tint B W).Carries (U.cls t) (U.cls fun i => W.cls fun _ => t i) := by
  choose m n h using fun i => B.S.exists_twins (t i)
  refine ⟨_, _, _, _, (U.twins_store_of_forall _ h).agree, ?_,
    U.tint_move B W m, U.tint_move B W n⟩
  exact U.twins_store_of_forall _ fun i => W.twins_store_of_forall _ fun _ => h i

end OAI.NumberTheory.Langlands.UFrame
