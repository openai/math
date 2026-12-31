module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Grade

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Block.Pack

/-!
# Sector blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

open CategoryTheory.Langlands

open scoped Ac
open Backstage
variable {C D M : Ac.{0}} [Tensor C] [Tensor D]
    {W : Backstage C M} {f : TFun C D}
open Recording Equiv
variable {I L S : Type} [Finite I] [Finite S]

open Block

/-- Sector blocks: packed slots, permuted locally. -/
@[instance_reducible]
def panel (f : TFun C D) (X : S → C) (p : S → Perm I)
    {Y : I → C} (A : ∀ i, W.Lift (Y i)) (s : S) :
    Block W f I :=
  ⟨.single f (X s ⊗ₒ tAll Y), fun i => pieceLift (X s) A ((p s).symm i)⟩

lemma frame_panel (f : TFun C D) (X : S → C) (p : S → Perm I)
    {Y : I → C} (A : ∀ i, W.Lift (Y i)) :
    (sum (panel f X p A)).frame.iso = (f.biproIso _).symm := by
  change ((bipro.iso (fun _ => .refl _)).trans _) = _
  apply IsoA.ext
  erw [IsoA.trans_hom,bipro.iso_hom, bipro.map_aid, Mor.aid_seq]
  rfl

namespace Block

variable [Abel C] [Abel M]
variable (f) (X : S → C) (p : S → Perm I) {Y : I → C}

@[instance_reducible]
def panel_wire (hw : W.Good) (A : ∀ i, W.Lift (Y i)) (s : S) :
    ((pack f A).pad (.single f (X s))).Wire (panel f X p A s) (p s) :=
  ⟨.ofRaw _ _ (.refl _), fun i => by
    change ((cellLift A i).pad (X s)).Like
      (pieceLift (X s) A ((p s).symm ((p s) i)))
    rw [symm_apply_apply]
    exact (like_pieceLift A hw i (X s)).symm⟩

variable {f} [Abel D] [Measured D]
    {J : Type} [Fintype J] {B : Book M J L} {q : Params}

omit [Finite S] in
lemma panel_works (r : Regime W f B q) {A : ∀ i, W.Lift (Y i)}
    (h : ∀ i, (chip f (A i)).Works B q) (s) :
    (panel f X p A s).Works B q :=
  ((pack_works r h).pad _).wire (panel_wire f X p r.good A s)

lemma panel_steady [TensorExact C] [TensorMeasured D] [LengthComplete D] [Fintype I]
    (r : Regime W f B q)
    {A : ∀ i, W.Lift (Y i)} {μ v : I → ℝ}
    (h : ∀ i, (chip f (A i)).Steady (B.resting q) q.R (μ i) (v i)) :
    (sum (panel f X p A)).Steady (B.resting q) q.R (∑ i, μ i) (∑ i, v i) := by
  have a : (pack f A).Steady (B.resting q) q.R (∑ i, μ i) (∑ i, v i) :=
    pack_steady r.toStudio r.valid.R_pos.le h
  have b (s) := (a.pad _).move (panel_wire f X p r.good A s)
    (g := B.resting q) (fun _ => rfl)
  exact Steady.sum a.nn
    (Fair.sum r.toStudio r.valid.R_pos.le (fun _ => r.fixed) (fun s => (b s).toFair)) b

end Block

section

variable [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]

private lemma post_nat {X X' Y Y' : D} (a : IsoA X X') (b : IsoA Y Y') (F : Score (Sb X)) :
    (a.tensor b).score ((post Y X).mapScore F) = (post Y' X').mapScore (a.score F) := by
  rw [post_tensor,post_tensor,Score.tensor_nat,
    show (b.score 0) = 0 from b.rankHom.mapScore_zero]

private lemma rep_distance (Z X Y : Stage f)
    (e : IsoA Z.raw (X.raw ⊗ₒ Y.raw)) (G : Score (Sb Z.out)) (F : Score (Sb X.out)) :
    ((Stage.Link.ofRaw Z (X.tensor Y) e).out.score G).nd2
        ((post Y.out X.out).mapScore F)
      =
    ((f.iso e).score (Z.frame.iso.score G)).nd2
        ((f.mul _ _).score ((post (f Y.raw) (f X.raw)).mapScore (X.frame.iso.score F))) := by
  let i := (X.tensor Y).frame.iso
  have left : i.score ((Stage.Link.ofRaw Z (X.tensor Y) e).out.score G)
      = (f.iso e).score (Z.frame.iso.score G) := by
    change i.score ((Z.frame.iso.trans ((f.iso e).trans i.symm)).score G) = _
    rw [IsoA.trans_score, IsoA.trans_score, i.score_symm_score]
  have right : i.score ((post Y.out X.out).mapScore F) =
      (f.mul _ _).score ((post (f Y.raw) (f X.raw)).mapScore (X.frame.iso.score F)) := by
    change ((X.frame.iso.tensor Y.frame.iso).trans _).score _ = _
    rw [IsoA.trans_score,post_nat]
  rw [← left, ← right]
  exact (i.rankHom.nd2_mapScore (by simp) _ _).symm

end

variable {J K : Type} [Finite J] [Finite K]

/-- Spectator body X, detached product Y; identifying iso, allowing a unit
of error on the score. -/
def Beside [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
    (σ : J ⊕ K ≃ I)
    (Z : Block W f I) (G : Score (Sb Z.out))
    (X : Block W f J) (F : Score (Sb X.out)) (Y : Block W f K) : Prop :=
  ∃ e : Z.Wire (X.tensor Y) σ.symm,
    (e.out.score G).nd2 ((post Y.out X.out).mapScore F) ≤ 1

variable [Abel C] [Abel M]

theorem panel_beside [Abel D] [Measured D] [TensorMeasured D] [LengthComplete D]
    (hw : W.Good)
    (X : S → C) (p : S → Perm I) {Y : I → C} (A : ∀ i, W.Lift (Y i))
    (e σ : J ⊕ K ≃ I) (q : S → Perm J)
    (h : ∀ s, Spectator.Factors e σ (p s) (q s)) :
    let Z := sum (panel f X p A)
    let L := sum (panel f X q (fun j => A (e (.inl j))))
    let R := pack f (fun k => A (e (.inr k)))
    ∀ (G : Score (Sb Z.out)) (F : Score (Sb L.out)),
      ((f.iso (Spectator.split e X Y)).score ((f.biproIso _).symm.score G)).nd2
        ((f.mul L.raw R.raw).score
          ((post _ _).mapScore ((f.biproIso _).symm.score F))) ≤ 1 →
        Beside σ Z G L F R := by
  intro Z L R G F b
  refine ⟨⟨.ofRaw _ _ (Spectator.split e X Y), ?_⟩, ?_⟩
  · intro i
    obtain ⟨a,rfl⟩ := σ.surjective i
    rw [symm_apply_apply]
    cases a with
    | inl j => exact Spectator.has_inl hw X A h j
    | inr k =>
      exact (like_pieceLift _ hw k _).post (Spectator.has_inr hw X A h k)
  · apply le_trans (rep_distance Z.toStage L.toStage R.toStage _ G F).le
    dsimp only [Z,L]
    rw [frame_panel,frame_panel]
    exact b

end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
