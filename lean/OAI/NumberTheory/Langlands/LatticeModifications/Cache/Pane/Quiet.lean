module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Positive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-! Recovering rows by quiet FF. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory DG Rees

variable {A P M : Type} [SmallCategory A] [SmallCategory P]
    {D : DGCat.{0}} [Stable D]
    {g : A ⥤ P ⥤ D.Obj}

/-- Pairwise negative orthogonality on all corners of observed values. -/
def Mute (f : P → Row M D.Obj) : Prop :=
  ∀ x y, (f x).Across D.NoNeg (f y)

lemma row_realize (ff : QuietFF g) (f : P ⥤ Row M D.Obj) (q : Mute f.obj)
    (h : (Row.pack f).Both (fun b => ∃ a, Nonempty (g.obj a ≅ b))) :
    ∃ a : Row M A, Nonempty ((a.map g).play ≅ f) := by
  obtain ⟨⟨x, ⟨i⟩⟩, y, ⟨j⟩⟩ := h
  obtain ⟨z, e, _, _⟩ := Row.map_ess g i j
    (ff (Quiet.of_iso (fun p p' => (q p p').1.2) i.symm j.symm)).surjective
  exact ⟨_, ⟨NatIso.ofComponents (Row.appIso e) (fun u => e.hom.naturality u)⟩⟩

lemma row_iso (ff : QuietFF g) {a b : Row M A}
    (e : (a.map g).play ≅ (b.map g).play)
    (q : Mute (a.map g).play.obj) : Nonempty (a ≅ b) := by
  let k := Row.isoMkApp (r := a.map g) (s := b.map g) e.app (fun u => e.hom.naturality u)
  have qs : Quiet (g.obj a.src) (g.obj b.src) :=
    Quiet.of_iso (fun p p' => (q p p').1.1) (.refl _) (Row.srcIso k)
  have qt : Quiet (g.obj a.tgt) (g.obj b.tgt) :=
    Quiet.of_iso (fun p p' => (q p p').2.2) (.refl _) (Row.tgtIso k)
  have qst : Quiet (g.obj a.src) (g.obj b.tgt) :=
    Quiet.of_iso (fun p p' => (q p p').1.2) (.refl _) (Row.tgtIso k)
  obtain ⟨i, hi⟩ := ff.iso qs (Row.srcIso k)
  obtain ⟨j, hj⟩ := ff.iso qt (Row.tgtIso k)
  refine ⟨Row.isoMk i j fun m => (ff qst).injective ?_⟩
  rw [g.map_comp, g.map_comp, hi, hj]
  exact k.hom.comm m

variable [Preadditive P] [Linear ℚ P] [MoritaLaw]

lemma realize_seed (f : P ⥤ Row M D.Obj) (q : Mute f.obj)
    (hs : (f ⋙ Row.srcF).Additive) (ht : (f ⋙ Row.tgtF).Additive) :
    ∃ a : Row M (Enh (cpx P) D), Nonempty ((a.map (atGens D)).play ≅ f) := by
  apply row_realize atGens_quietFF f q
  obtain ⟨x, i⟩ := cpx.enhance (f ⋙ Row.srcF) (fun p p' => (q p p').1.1)
  obtain ⟨y, j⟩ := cpx.enhance (f ⋙ Row.tgtF) (fun p p' => (q p p').2.2)
  exact ⟨⟨x, ⟨eqToIso i⟩⟩, y, ⟨eqToIso j⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
