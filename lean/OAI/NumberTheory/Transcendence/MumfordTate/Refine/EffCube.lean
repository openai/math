module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.CubeAlong
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CubeRep
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellAPI
public import OAI.NumberTheory.Transcendence.Eff.Arithmetic
public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import OAI.NumberTheory.Transcendence.Eff.VectorMap

/-! # Effectivity of cube operations and associated cells -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Effective.CubeEff

open Cube

example [CatAPI] : Can (EFIN ι, finCatData (Cube ι)) := by eff

local macro "INDEX " i:ident ", " b:term : term =>
  `(ALL ($i:ident : Type) [ERep $i], $b)

@[effect] lemma empty :
    Can (INDEX ι, getE (Cube.empty (ι := ι))) := by
  unfold Cube.empty
  eff

@[effect] lemma one :
    Can (INDEX ι, INPUT i : ι, getE (Cube.one i)) := by
  unfold Cube.one
  eff

@[effect] lemma face :
    Can (INDEX ι, ALL (a b : Cube ι) (h : b.unop ⊆ a.unop),
      getE (Cube.face (a := a) (b := b) h)) := by
  unfold Cube.face
  eff

@[effect] lemma stop :
    Can (INDEX ι, ALL a : Cube ι, getE (Cube.stop a)) := by
  unfold Cube.stop
  eff

@[effect] lemma tooth :
    Can (INDEX ι, ALL (a : Cube ι) (i : ι) (h : i ∈ a.unop),
      getE (Cube.tooth (a := a) h)) := by
  unfold Cube.tooth
  eff

/-- Finite ordered set indexing a cube-cell. -/
scoped macro "AXES " i:ident ", " b:term : term =>
  `(ALL ($i:ident : Type) [LinearOrder $i] [Fintype $i] [ERep $i],
    finData $i ⟶ₑ decLeE $i ⟶ₑ $b)

@[effect] lemma erase :
    Can (AXES ι, INPUT (a : Cube ι) (i : ι), getE (Cube.erase a i)) := by
  unfold Cube.erase
  eff

@[effect] lemma sign :
    Can (AXES ι, INPUT (a : Cube ι) (i : ι), getE (Cube.sign a i)) := by
  unfold Cube.sign
  eff

@[effect] lemma δ [CatAPI] :
    Can (AXES ι, INPUT a b : Cube ι, getE (Cube.δ a b)) := by
  unfold Cube.δ
  eff

@[effect] lemma d [CatAPI] [FreeAbAPI] :
    Can (AXES ι, INPUT a b : Cube ι, getE (Cube.d a b)) := by
  unfold Cube.d
  eff

section

variable (ι : Type) [LinearOrder ι] [Fintype ι] [ERep ι]

instance : ERep (Cube.baseCell ι).ι := inferInstanceAs (ERep (Cube ι))
instance : ERep (Cube.punctBase ι).ι := inferInstanceAs (ERep (Punct ι))

instance (priority := low) {C : Type*} [Category* C] (F : Cube ι ⥤ C) :
    ERep (Cube.cell F).ι := inferInstanceAs (ERep (Cube ι))
instance (priority := low) {C : Type*} [Category* C] (F : Cube ι ⥤ C) :
    ERep (Cube.punctCell F).ι := inferInstanceAs (ERep (Punct ι))

instance {R : Type} [CommRing R] (F : Cube ι ⥤ SchFT R) [∀ a, AGFrame (F.obj a)] :
    CellRep (Cube.punctCell F) where
  frame a := inferInstanceAs (AGFrame (F.obj a.val))

end

variable [CellAPI]

lemma baseCell :
    Can (AXES ι, idxCellData (Cube.baseCell ι)) := by
  unfold Cube.baseCell
  eff

lemma punctBase :
    Can (AXES ι, idxCellData (Cube.punctBase ι)) := by
  unfold Cube.punctBase
  eff

section
attribute [local irreducible] idxCellData
attribute [effect] baseCell punctBase
end

lemma cell :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F, cellData (Cube.cell F)) := by
  unfold Cube.cell
  eff

lemma idx_cell :
    Can (AXES ι, ECAT J, INPUT F : Cube ι ⥤ J, idxCellData (Cube.cell F)) := by
  unfold Cube.cell
  eff

lemma punctCell :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F, cellData (Cube.punctCell F)) := by
  unfold Cube.punctCell
  eff

lemma idx_punctCell :
    Can (AXES ι, ECAT J, INPUT F : Cube ι ⥤ J, idxCellData (Cube.punctCell F)) := by
  unfold Cube.punctCell
  eff

section
attribute [local irreducible] cellData idxCellData
attribute [effect] cell idx_cell punctCell idx_punctCell
end

@[effect] lemma cellMap :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F G,
      INPUT τ : F ⟶ G, getE (Cube.cellMap τ)) := by
  unfold Cube.cellMap
  eff

@[effect] lemma punctCellMap :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F G,
      INPUT τ : F ⟶ G, getE (Cube.punctCellMap τ)) := by
  unfold Cube.punctCellMap
  eff

@[effect] lemma along :
    Can (AXES ι, ERING R S, EDIAG (Cube ι) R F, EDIAG (Cube ι) S G,
      INPUT (u : Sp R ⟶ Sp S) (c : SFT.CartNat u F G), getE (Cube.along c)) := by
  unfold Cube.along
  eff

@[effect] lemma augBase :
    Can (AXES ι, getE (Cube.augBase ι)) := by
  eff_intro' ι a u
  eff_change getE (Cube.d a.val Cube.empty)
  eff

@[effect] lemma aug :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F, getE (Cube.aug F)) := by
  eff_intro' ι R F a u
  rw [Cube.aug_f]
  eff

@[effect] lemma semi_factors :
    Can (EFIN ι, ERING R, EDIAG (Cube ι) R F, ESCH R U,
      INPUT j : U ⟶ F.obj Cube.empty, semi (Factors F j)) := by
  unfold Factors
  eff

@[effect] lemma toPair :
    Can (AXES ι, ERING R, EDIAG (Cube ι) R F, ESCH R U,
      INPUT j : U ⟶ F.obj Cube.empty, ALL [Mono j] (h : Factors F j), getE (Cube.toPair F j h)) := by
  eff_intro' ι R F U j h a b
  change Cube ι at a
  change Unit ⊕ Unit at b
  eff_cases e : a.unop.Nonempty
  · eff
  · let v : Punct ι := ⟨a,e⟩
    eff_destruct! b with [u] [u]
    · eff_obtain f hf : FIND f : F.obj a ⟶ U, f ≫ j = F.map (Cube.stop _)
      · eff_search
        · exact h.all v
        all_goals eff
      rw [Cube.toPair_inl F j h v f hf]
      eff
    · rw [Cube.toPair_inr F j h v]
      eff
  · obtain rfl : a = Cube.empty := unop_injective (Finset.not_nonempty_iff_eq_empty.mp e)
    eff_destruct! b with [u] [u]
    · rw [Cube.toPair_empty_inl]
      eff
    · rw [Cube.toPair_empty_inr]
      eff

end OAI.NumberTheory.Transcendence.Effective.CubeEff
