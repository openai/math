module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Stage
public import OAI.NumberTheory.Langlands.TriAc
public import OAI.NumberTheory.Langlands.BiproDefs

/-! # Pack bookkeeping -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack

open CategoryTheory Limits Preadditive

variable {C D : TriCat.{0}} {V W : C} {J : Type} [Fintype J]

def ofData {X : J → C.ac} (B : BiproData X) : Pack (C.unpack B.obj) J where
  obj j := C.unpack (X j)
  incl j := (B.incl j).untri
  proj j := (B.proj j).untri
  same j := B.diag j
  diff h := B.off h
  total := B.total

def iso (p : Pack V J) (e : V ≅ W) : Pack W J where
  obj := p.obj
  incl j := p.incl j ≫ e.hom
  proj j := e.inv ≫ p.proj j
  same j := by simp [p.same]
  diff h := by simp [p.diff h]
  total := by
    calc ∑ j, (e.inv ≫ p.proj j) ≫ p.incl j ≫ e.hom
        = e.inv ≫ (∑ j, p.proj j ≫ p.incl j) ≫ e.hom := by
          simp [sum_comp, comp_sum]
      _ = 𝟙 _ := by simp [p.total]

def map (p : Pack V J) {F : C ⥤ D} (ex : TriCat.Exact F) : Pack (F.obj V) J where
  obj j := F.obj (p.obj j)
  incl j := F.map (p.incl j)
  proj j := F.map (p.proj j)
  same j := by rw [← F.map_comp, p.same, F.map_id]
  diff h := by rw [← F.map_comp, p.diff h, ex.map_zero]
  total := by
    have := ex.additive
    simp only [← F.map_comp, ← F.map_sum, p.total, F.map_id]

lemma ext_out (p : Pack V J) {a b : V ⟶ W}
    (h : ∀ j, p.incl j ≫ a = p.incl j ≫ b) : a = b := by
  rw [← Category.id_comp a, ← Category.id_comp b, ← p.total]
  simp [sum_comp, h]

def data (p : Pack V J) : BiproData (fun j => C.pack (p.obj j)) where
  obj := C.pack V
  incl j := C.packMor (p.incl j)
  proj j := C.packMor (p.proj j)
  diag := p.same
  off := p.diff
  ext_out {_ a b} h := show a.untri = b.untri from p.ext_out h

end OAI.NumberTheory.Langlands.LatticeModifications.Replay.Pack
