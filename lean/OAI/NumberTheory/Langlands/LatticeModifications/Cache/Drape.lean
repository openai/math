module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sew
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sharp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stove
import OAI.NumberTheory.Langlands.Price.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Stitch
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Sight
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Dam

/-! # Drape argument -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Drape
open _root_.CategoryTheory DG

variable {M : Type} {G : Graph}
variable {R X Y Z W : DGCat.{0}}

attribute [local irreducible] DGCat.instCategoryObj

lemma point_square (F : Y.Obj ⥤ Z.Obj) :
    before F (point Z) = after (point Y) F := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) (fun x y f => ?_)
  obtain rfl : x = y := Subsingleton.elim _ _
  change (before F (point Z)).map (𝟙 x) = 𝟙 _ ≫ (after (point Y) F).map (𝟙 x) ≫ 𝟙 _
  erw [Category.id_comp, Category.comp_id, (before _ _).map_id, (after _ _).map_id]
  rfl

lemma sheet_point_post (a : Nick M R Y) (g : G.Rep R.Obj) (F : Enh Y Z) :
    (a.post F).sheet g (point Z) = (a.sheet g (point Y)).post F.h := by
  rw [Nick.sheet_post, point_square, Nick.sheet_after]

variable {g : G.Rep R.Obj} {f : G.Rep X.Obj} {j : Enh R X}


abbrev Fits (a : Nick M R Y) (c : Nick M X Y) (j : Enh R X) := Nonempty (c.pre j ≅ a)

lemma Fits.sheet {a : Nick M R W} {c : Nick M X W}
    (h : Fits a c j) (i : Nonempty (g.post j.h ≅ f)) {T : Type} [SmallCategory T]
    (k : T ⥤ W.Obj ⥤ Y.Obj) : (a.sheet g k).Equal (c.sheet f k) := by
  apply (Nick.sheet_iso _ _ h.some.symm).trans
  rw [Nick.sheet_pre]
  exact c.sheet_rep _ i.some

lemma Fits.post {a : Nick M R Y} {c : Nick M X Y}
    (h : Fits a c j) (F : Enh Y Z) : Fits (a.post F) (c.post F) j :=
  ⟨eqToIso (Nick.pre_post ..) ≪≫ Nick.postIso h.some F⟩

variable {ι : Type} {S : Test ι} {d : Unit → ℕ} {σ : Lab.Stencil Unit ι}

lemma Fits.strip [RoofLaw] {a : Nick M R (S.Rep Y)} {c : Nick M X (S.Rep Y)}
    (h : Fits a c j) (i : Nonempty (g.post j.h ≅ f)) (p : S.Pencil d σ) :
    (a.strip p g).Equal ((c.post (restring p Y)).sheet f (Probe.panel ℚ d Y)) := by
  rw [Nick.strip_eq, sheet_restring]
  exact h.sheet i _

variable [Stable X] [Stable Y] [Stable Z] [Stable W]
variable {P : Price X.triCat} {L : Price Y.triCat} {Q : Price Z.triCat} {V : Price W.triCat}

attribute [local irreducible] DGCat.Obj.comp DGCat.Obj.h


lemma Bound.post {a : Nick M X Y} {F : Enh Y Z} (h : Bound P L a)
    (b : L.MapBounded Q F.h) : Bound P Q (a.post F) := by
  have go (A : Enh X Y) (c : P.MapBounded L A.h) : P.MapBounded Q (F.comp A).h := by
    rw [F.comp_h]
    exact c.trans b
  exact ⟨go _ h.1, go _ h.2⟩

lemma Bound.pre {a : Nick M X Y} {F : Enh W X} (h : Bound P L a)
    (b : V.MapBounded P F.h) : Bound V L (a.pre F) := by
  have go (A : Enh X Y) (c : P.MapBounded L A.h) : V.MapBounded L (A.comp F).h := by
    rw [A.comp_h]
    exact b.trans c
  exact ⟨go _ h.1, go _ h.2⟩

abbrev LineBound (P : Price X.triCat) (Q : Price Z.triCat)
    (a : Nick M X (Probe.cat ℚ d Z)) : Prop :=
  ∀ x, a.Both (fun f => P.MapBounded Q (f.h ⋙ Probe.eval ℚ d Z x))

lemma lineBound {a : Nick M X (Probe.cat ℚ d Z)} :
    LineBound P Q a ↔ ∀ x, Bound P Q (a.spot x) := by
  apply forall_congr'
  intro x
  have e (F : Enh X (Probe.cat ℚ d Z)) :
      F.h ⋙ Probe.eval ℚ d Z x = ((dot Z d x).enh.comp F).h := by
    rw [DGCat.Obj.comp_h, Strict.enh_h]
  simp only [e]
  rfl


lemma LineBound.pre {a : Nick M X (Probe.cat ℚ d Z)} {F : Enh W X} (h : LineBound P Q a)
    (b : V.MapBounded P F.h) : LineBound V Q (a.pre F) := by
  rw [lineBound] at *
  intro x
  unfold Nick.spot
  rw [← Nick.pre_post]
  exact (h x).pre b

lemma line_hook [RoofLaw] (p : S.Pencil d σ) {a : Nick M X (S.Rep Y)} {F : Enh Y Z}
    (h : ∀ x, Bound P L (a.post (S.atPacket Y x).enh))
    (b : L.MapBounded Q F.h) : LineBound P Q (a.hook p F) := by
  rw [lineBound]
  intro x
  rw [Nick.spot_hook]
  exact (h _).post b


section Safety
open Filter

lemma pipes_tgt (c : Q.DirectComplete) (w : PipeWorks P j L)
    {a : Nick M R Y} {F : Enh Y Z} (disp : L.Display Q F.h)
    {b : Nick M X Z} (h : Fits (a.post F) b j) (k : Bound P Q b) :
    Pipe P j L a.tgt :=
  w.reflect Q F _ disp c ⟨_, k.2, ⟨Row.tgtIso h.some⟩⟩


lemma smoke_hook [RoofLaw] (c : Q.DirectComplete) (w : PipeWorks P j L)
    {a : Nick M R (S.Rep Y)} {F : Enh Y Z} (disp : L.Display Q F.h)
    {p : S.Pencil d σ} (o : σ.origin = 0) (pos : S.cone.Pos (Lab.qr (σ.dir ())))
    {b : Nick M X (Probe.cat ℚ d Z)}
    (h : Fits (a.hook p F) b j) (k : LineBound P Q b) :
    Smokes P j S L a.tgt := by
  refine ⟨_, pos, Eventually.of_forall (fun t => ?_)⟩
  let x := fun _ : Unit => t
  refine ⟨_, p.rank x, ?_, ?_⟩
  · rw [p.label]
    simp [x, Lab.Stencil.label, Lab.Stencil.mat, o, Euler.columns_apply]
  · have f : Fits ((a.hook p F).spot x) (b.spot x) j := h.post _
    rw [Nick.spot_hook] at f
    exact pipes_tgt c w disp f (lineBound.mp k x)

end Safety


variable [Stable R] [RoofLaw]

lemma Fits.drop {a : Nick M R Z} {b c : Nick M X Z}
    (u : Fits a b j) (v : Fits a c j) (h : Hearth P j) (q : Q.DirectComplete)
    (s : Bound P Q b) (t : Bound P Q c) :
    Nonempty (b ≅ c) :=
  h.drop_one q s t ⟨u.some ≪≫ v.some.symm⟩

lemma Fits.drop_line {a : Nick M R (Probe.cat ℚ d Z)}
    {b c : Nick M X (Probe.cat ℚ d Z)}
    (u : Fits a b j) (v : Fits a c j) (h : Hearth P j) (q : Q.DirectComplete)
    (s : LineBound P Q b) (t : LineBound P Q c) :
    Nonempty (b ≅ c) :=
  h.drop_probe q s t ⟨u.some ≪≫ v.some.symm⟩

variable [GeneralizedBooleanAlgebra M] {Ω : M}
variable {F : Enh Y Z} {s : Scanner Z}

lemma tie_point
    (i : Nonempty (g.post j.h ≅ f)) (k : Keen g Z)
    (h : Hearth P j) (q : Q.DirectComplete)
    {a : Nick M R Y} {c : Nick M X Y} {b : Nick M X Z}
    (fit : Fits a c j) (cb : Bound P L c)
    (disp : L.Display Q F.h)
    (bb : Bound P Q b)
    (good : s.Good)
    (fat : ((a.sheet g (point Y)).post F.h).Fat Ω s pointHigh)
    (patch : ((a.sheet g (point Y)).post F.h).Match (b.sheet f (point Z)) pointHigh) :
    Nonempty (c.post F ≅ b) := by
  rw [← sheet_point_post] at fat patch

  obtain ⟨e⟩ := Stitch.diagnose (clear_point Z) good k j i fat patch
  exact (fit.post F).drop ⟨e.symm⟩ h q (cb.post disp.mapBounded) bb

lemma tie_line
    (i : Nonempty (g.post j.h ≅ f)) (k : Keen g (Probe.cat ℚ d Z))
    (h : Hearth P j) (w : PipeWorks P j L) (q : Q.DirectComplete)
    {a : Nick M R (S.Rep Y)} {c : Nick M X (S.Rep Y)}
    {b : Nick M X (Probe.cat ℚ d Z)}
    (fit : Smokes P j S L a.tgt →
      Fits a c j ∧ ∀ x, Bound P L (c.post (S.atPacket Y x).enh))
    {p : S.Pencil d σ} (o : σ.origin = 0) (pos : S.cone.Pos (Lab.qr (σ.dir ())))
    (disp : L.Display Q F.h)
    (bb : LineBound P Q b)
    (good : s.Good)
    (fat : ((a.strip p g).post F.h).Fat Ω s (lineHigh d))
    (patch : ((a.strip p g).post F.h).Match
      (b.sheet f (Probe.panel ℚ d Z)) (lineHigh d)) :
    Smokes P j S L a.tgt ∧ Nonempty (c.hook p F ≅ b) := by
  rw [Nick.strip_eq, ← Nick.sheet_hook] at fat patch
  obtain ⟨e⟩ := Stitch.diagnose (clear_probe Z d) good k j i fat patch
  have ft : Fits (a.hook p F) b j := ⟨e.symm⟩
  have sm := smoke_hook q w disp o pos ft bb
  obtain ⟨fc,cb⟩ := fit sm
  have u : Fits (a.hook p F) (c.hook p F) j := (fc.post _).post _

  exact ⟨sm, u.drop_line ft h q (line_hook p cb disp.mapBounded) bb⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Drape
