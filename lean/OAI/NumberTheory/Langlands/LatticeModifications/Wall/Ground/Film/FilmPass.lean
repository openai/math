module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Lineup

/-!
A framed film is a canvas.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Ground
open _root_.OAI.NumberTheory.Langlands.Witt

variable (G : Ground) {X Y : Space G.k}

variable {G} {ι σ : Type} [Fintype ι] [Fintype σ]
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [FlatBasic G.k] [G.Basis]
variable [ChainOrientation G.p G.k G.n G.E] [ChainOrientationLaws G.p G.k G.n G.E]
    [PanelSliceLaw G.p G.k G.n G.E]
variable {x : AbsOp X} {f : G.meadow ι ⟶ X} {a : X ⟶ latSpace G.p G.k G.n G.E}
    (hf : Canvas x (G.meadowOp ι) f)

namespace Film
open chain
variable {s : Step G.n G.E} {w : List (Step G.n G.E)}

omit [Fintype σ] in
lemma canvas_head
    {l : G.Schedule (s::w) ι σ} {z : G.meadow σ ⟶ chain G.p G.k (s::w)} (F : G.Film l z)
    (u) (hu : z ≫ chain.src .. = meadow.reindex l.front ≫ u) :
    Canvas ((G.meadowOp ι).chain ((ChainOrientation.step s).base (pb.isPullback _ u)))
      (G.meadowOp _) (head u hu) := by
  obtain ⟨ho,h⟩ := PanelSliceLaw.chart (head_panel u hu F)
  have r := pb.isPullback (chain.src _ _ [s]) u
  let p := meadow.reindex (G:=G) (Sum.inl : ι → ι ⊕ s.UpperIdx)
  let b := meadow.reindex (G:=G) (Sum.inr : s.UpperIdx → ι ⊕ s.UpperIdx)
  have t := Canvas.push (G.meadowOp ι) (G.meadow_strong ι).rep ((ChainOrientation.step s).base r)
    ((ChainOrientationLaws.proper s).rep.base r) ho (show _ = p from rfl)
  erw [G.eq_oval (show Rect b p from split_upper.flip) _ h] at t
  rw [G.meadow_split (u:=Sum.inl) (v:=Sum.inr)
    (by simp)]
  exact t


lemma pass {w} {l : G.Schedule w ι σ}
    {v : Y ⟶ chain G.p G.k w} {p : Y ⟶ X} (r : IsPullback v p (chain.src ..) a)
    (g : G.meadow σ ⟶ Y) (e : g ≫ p = meadow.reindex l.front ≫ f)
    (F : G.Film l (g ≫ v)) (hf : Canvas x (G.meadowOp ι) f) :
    Canvas (x.chain ((orient ..).base r)) (G.meadowOp σ) g := by
  induction w generalizing X ι with
  | nil =>
    have h := hf.comp (G.meadow_rename l.front l.nil)
    rw [← e] at h
    have hp : IsIso p := r.isIso_snd_of_isIso
    rw [orient_nil,BEquiv.op_base]
    have pb := (OpenImm.of_isIso p).bsmooth
    have op : OpenImm g := by
      rw [← Category.comp_id g,← IsIso.hom_inv_id p,←Category.assoc]
      exact h.openImm.comp (.of_isIso _)
    refine ⟨op, ?_,pb.rep.comp h.rep⟩
    rw [← flatOp_iso, Op.chain_assoc _ _ _ h.rep pb.rep op.bsmooth.rep rfl,
      flatOp_thenAs pb.flat op.bsmooth.flat]
    exact h.chain
  | cons s w ih =>
    let S := chain.src G.p G.k [s]
    let L := left G.p G.k [s] w
    have sq := pb.isPullback S a
    let down : Y ⟶ pb S a := pb.lift (v ≫ L) p (by
      rw [Category.assoc]; exact (congrArg (v ≫ ·) left_src).trans r.w)
    have tail : IsPullback v down L (pb.fst S a) := by
      refine IsPullback.of_bot ?_ rfl sq
      change IsPullback v p (L ≫ S) a
      erw [show L ≫ S = chain.src .. from left_src]; exact r
    let endSq := (isPullback G.p G.k [s] w).flip
    have hs := (ChainOrientationLaws.proper (p:=G.p) (k:=G.k) s).rep
    have ht := (src_proper G.p G.k w).rep.base endSq
    rw [orient_cons]
    erw [Op.thenAs_base _ _ hs ht sq tail rfl r,
      ← Op.chain_assoc _ _ _ hf.rep (hs.base sq) (ht.base tail) rfl,
      Op.base_base]
    let u := f ≫ a
    have hu : (g ≫ v) ≫ chain.src .. = meadow.reindex l.front ≫ u := by
      rw [Category.assoc,r.w, ← Category.assoc, e]; rfl
    let up : pb S u ⟶ pb S a := pb.lift (pb.fst ..) (pb.snd .. ≫ f)
      (by rw [Category.assoc]; exact pb.condition ..)
    have rs : IsPullback up (pb.snd ..) (pb.snd ..) f :=
      IsPullback.of_right (pb.isPullback ..) rfl sq
    have can := hf.base ((ChainOrientation.step s).base sq) (hs.base sq) rs
    rw [Op.base_base] at can
    have nextHead := can.comp (F.canvas_head u hu)
    apply ih _ _ F.next nextHead
    apply pb.hom_ext
    · exact F.head_crop.symm
    · exact e

lemma base {w} {l : G.Schedule w Empty σ}
    {k : pt G.k ⟶ latSpace G.p G.k G.n G.E} {v : Y ⟶ chain G.p G.k w}
    (r : IsPullback v (toPt _) (chain.src ..) k)
    (g : G.meadow σ ⟶ Y) (F : G.Film l (g ≫ v)) :
    Canvas ((orient ..).base r) (G.meadowOp σ) g := by
  have h := pass r g (by exact rfl) F G.meadow_empty
  suffices Op.chain (show AbsOp (pt G.k) from Op.unit _) ((orient ..).base r) =
      (orient ..).base r by rwa [this] at h
  exact Op.unit_thenAs _ ((src_proper _ _ _).rep.base r)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.Film
