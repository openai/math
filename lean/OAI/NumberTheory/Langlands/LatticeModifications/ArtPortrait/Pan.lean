module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Overlay
public import OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait.Crop

/-! Translation across subpieces. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait

open AG Space _root_.CategoryTheory

open Wall Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
variable {Y : Special O} {A B : R.Alg}

section
variable (Y)
open MarkerPiece

private abbrev canvas := (frames Y).onCore R.p
private abbrev canvasGD := (action Y).gd.onCore R.p

private def pan (j : R.JAll) : canvas Y ⟶ canvas Y where
  app z := (fun x : RootPt Y _ ↦ j • x) z
  naturality _ _ := RootPt.ext (Wall.Badge.map_smul ..).symm rfl

private def swing (j : R.JAll) :
    (canvasGD Y).Map (canvasGD Y) (pan Y j) where
  arr :=
    { app := fun u ↦ ⟨(pan Y j).app u.src,u.actor,u.fits⟩
      naturality := fun φ u ↦ Reframe.Arrow.ext ((pan Y j).naturality φ u.src) rfl }
  src _ := rfl
  tgt u := RootPt.act_smul _ _ u.fits j
  comp _ _ _ := rfl
end

namespace Scene

abbrev Pane (p : Scene Y D) (u : Subsp p.Plate) := (u.preimage p.hang).space

abbrev pivot (p : Scene Y D) (j : R.JAll) (a : ℕ) : Scene Y D :=
  ⟨p.r,p.s,a,(MulOpposite.op j)⁻¹ • p.d⟩

lemma turn (p : Scene Y D) {j : R.JAll} {a : ℕ} (z : p.Frame A)
    (h : S.PoleBound (j • (p.raw z).badge).pole a) :
    (p.pivot j a).piece.Mem (j • p.raw z) := by
  refine ⟨h,?_,(p.mem z).selected⟩
  change (MulOpposite.op j)⁻¹ • p.d ∈ (j • p.raw z).event p.r
  rw [RootPt.mem_event_smul,smul_inv_smul]
  exact (p.mem z).event

private structure Fit (p : Scene Y D) (u : Subsp p.Plate)
    (q : Scene Y D) (v : Subsp q.Plate) (j : R.JAll) : Prop where
  first {A : R.Alg} (z : p.Pane u A) : q.piece.Mem (j • p.raw z.1)
  next {A : R.Alg} (z : p.Pane u A) :
    v.mem (q.hang.app ⟨_,first z⟩)

variable {p q : Scene Y D} {u : Subsp p.Plate} {v : Subsp q.Plate} {j : R.JAll}

private def slide (h : Fit p u q v j) : p.Pane u ⟶ q.Pane v where
  app z := ⟨_,h.next z⟩
  naturality φ z := Subtype.ext (Subtype.ext ((pan Y j).naturality φ (p.raw z.1)))

private def panIso (h : Fit p u q v j) (i : Fit q v p u j⁻¹) : p.Pane u ≅ q.Pane v where
  hom := slide h
  inv := slide i
  hom_inv_id := Space.hom_ext fun _ z ↦ Subtype.ext (Subtype.ext (inv_smul_smul j (p.raw z.1)))
  inv_hom_id := Space.hom_ext fun _ z ↦ Subtype.ext (Subtype.ext (smul_inv_smul j (q.raw z.1)))

private def panMap (h : Fit p u q v j) :
    (du p.piece.gd p.hang u).Map (du q.piece.gd q.hang v) (slide h) :=
  let f := (rim p.piece.gd p.hang u).trans
    ((GD.restrictMap (canvasGD Y) p.piece.locus.ι).trans (swing Y j))
  let f' := f.lift (f := q.piece.locus.ι) (slide h ≫ (v.preimage q.hang).ι) rfl
  f'.lift _ rfl

private abbrev fromPane (p : Scene Y D) (u : Subsp p.Plate) :=
  (rim p.piece.gd p.hang u).trans (p.r.sliceMap p.s p.a p.d)

private lemma commuting {a : ℕ} {w : Subsp (p.pivot j a).Plate}
    (h : Fit p u (p.pivot j a) w j) :
    (fromPane p u).arr = ((panMap h).trans (fromPane (p.pivot j a) w)).arr := by
  let f := fromPane p u
  let f' := (panMap h).trans (fromPane (p.pivot j a) w)
  exact Space.hom_ext fun _ t ↦ GD.Restrict.Arrow.ext
    ((f.src t).trans (f'.src t).symm) ((f.tgt t).trans (f'.tgt t).symm) rfl

abbrev Front (p : Scene Y D) (u : Subsp p.Plate) (j : R.JAll) (a : Border R) :=
  Realizes R.p p.hang (fun z ↦ Tight a (j • (p.raw z).badge)) u

abbrev Back (q : Scene Y D) (v : Subsp q.Plate) (j : R.JAll) (a : Border R) (b : ℕ) :=
  Realizes R.p q.hang (fun z ↦ Tight a (q.raw z).badge ∧
    S.PoleBound (j⁻¹ • (q.raw z).badge).pole b) v

variable {a : Border R} {w : Subsp (p.pivot j a.size).Plate}

private lemma forward_fit (f : Front p u j a) (g : Back (p.pivot j a.size) w j a p.a) :
    Fit p u (p.pivot j a.size) w j where
  first z := p.turn z.1 ((f.mem _).mp z.2).bound
  next z := by
    refine (g.mem _).mpr ⟨(f.mem _).mp z.2,?_⟩
    change S.PoleBound (j⁻¹ • j • (p.raw z.1).badge).pole p.a
    rw [inv_smul_smul]
    exact (p.mem z.1).pole

private lemma backward_fit (f : Front p u j a) (g : Back (p.pivot j a.size) w j a p.a) :
    Fit (p.pivot j a.size) w p u j⁻¹ where
  first z := by
    have h := (p.pivot j a.size).turn z.1 ((g.mem _).mp z.2).2
    have eq : (p.pivot j a.size).pivot j⁻¹ p.a = p := by simp [pivot]
    rwa [eq] at h
  next z := by
    refine (f.mem _).mpr ?_
    change Tight a (j • j⁻¹ • _)
    rw [smul_inv_smul]
    exact ((g.mem _).mp z.2).1

lemma pan_tint (d : Descent) (l : Lighting Y D)
    (f : Front p u j a) (g : Back (p.pivot j a.size) w j a p.a)
    {z : EPicR p.s.gd} {x : PrismHue p.Plate} {y : PrismHue (p.pivot j a.size).Plate}
    (mx : Matches p z x) (my : Matches (p.pivot j a.size) z y) :
    ∃ e : u.space ≅ w.space, tint u.ι x = tint e.hom (tint w.ι y) := by
  have h := forward_fit f g
  have i := backward_fit f g
  let q := p.pivot j a.size
  have := (l.display p).proper.qcSep
  have := (l.display q).proper.qcSep
  have := neat f.closed
  have := neat g.closed
  exact overlay d (relay p.piece.gd) (relay q.piece.gd)
    (l.display p).honest (l.display q).honest (publish_zarSurj _) (publish_zarSurj _)
    (panIso h i) (panMap h) (panMap i)
    (p.r.sliceMap p.s p.a p.d) (q.r.sliceMap q.s q.a q.d)
    rfl (commuting h) mx my

end Scene
end OAI.NumberTheory.Langlands.LatticeModifications.ArtPortrait
