module

public import OAI.NumberTheory.Langlands.RecordCoords
public import OAI.NumberTheory.Langlands.Recording.Record.RecordValid
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-! # The record coordinates give a basis for the recorded layers -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Recording.Record

open CategoryTheory.Langlands

open scoped Ac
open bipro

attribute [local instance_reducible] source target layers

variable {C : Ac.{0}} [Tensor C] [Abel C] {I S L R : Type}
    [Fintype I] [Finite S] [Finite L] [LinearOrder L] {A : Room I C}
    (X : S → C) (p : S → Equiv.Perm I) {P : A.PairLayers L}
    [Finite R] [LinearOrder R] {r : Label S I L R} (hr : Ordered r)
    (e : Room.Splitting P)

include hr in
lemma diag :
    ∀ z, (layers X p P r).inc z ≫ₐ (coords X p r e).hom ≫ₐ proj (stack X p P r) z =
      (layers X p P r).read z := by
  intro z
  refine ext_out fun a => ext_in fun b => ?_
  erw [← Mor.seq_assoc, incl_layers_inc, incl_layers_read,
    Mor.seq_assoc, Mor.seq_assoc, coords_hom_proj, Mor.seq_assoc]
  rw [inc, tMap_seq_tMap]
  by_cases h : a = b
  · subst b
    rw [incl_proj, incl_proj, Mor.seq_aid, slotProj_def]
    simp only [Mor.seq_assoc, IsoA.inv_hom_seq, ← tAllMap_seq, read]
    simp only [Layers.Basis.row, Layers.Basis.diag]
  · rw [incl_proj_ne _ h, incl_proj_ne _ ((hr.fiber_inj z).ne h), zero_tMap, Mor.seq_zero]

include hr in
lemma tri {y z} (h : y < z) :
    (layers X p P r).inc y ≫ₐ (coords X p r e).hom ≫ₐ proj (stack X p P r) z = 0 := by
  refine ext_out fun a => ext_in fun b => ?_
  erw [← Mor.seq_assoc, incl_layers_inc, Mor.seq_assoc, Mor.seq_assoc, coords_hom_proj,
    Mor.seq_zero, Mor.zero_seq]
  rw [inc, tMap_seq_tMap]
  rcases a with ⟨⟨s,l⟩, ha⟩
  rcases b with ⟨⟨t,k⟩, hb⟩
  by_cases hst : s = t
  · subst t
    have : ∃ i, l i < k i := by
      by_contra! hn
      exact h.not_ge (hb.ge.trans ((hr.mono s hn).trans ha.le))
    obtain ⟨i, hi⟩ := this
    rw [slotProj_def, Mor.seq_assoc, IsoA.inv_hom_seq, ← tAllMap_seq,
      tAllMap_zero _ i ((e i (p s i)).tri hi), tMap_zero]
  · rw [incl_proj_ne _ hst, zero_tMap]

def basis [TensorExact C] : (layers X p P r).Basis where
  iso := coords X p r e
  diag := diag X p hr e
  tri := tri X p hr e
  epic := (valid_layers X p P r hr fun i j => (e i j).valid).epic

omit [LinearOrder R] in
lemma coords_signs (g : R → Bool) (h : I → I → L → Bool)
    (hg : ∀ s l, parity (fun i => h i (p s i) (l i)) = g (r s l)) :
    matched X p (Room.signs e h) ≫ₐ (coords X p r e).hom =
      (coords X p r e).hom ≫ₐ (signFlip _ g).hom := by
  have row (i j l) :
      Room.signs e h i j ≫ₐ (e i j).row l = zsign (h i j l) • (e i j).row l := by
    refine Mor.ext fun x => ?_
    cases v : h i j l <;> simp [Room.signs, Layers.Basis.row_sign, v]
  refine ext_in fun z => ext_in fun a => ?_
  simp only [Mor.seq_assoc]
  rw [coords_hom_proj, matched, ← wr_seq_wl, ← Mor.seq_assoc, bySector_proj, tMap_seq_tMap,
    Mor.seq_aid, slotProj_def, slotMap, Mor.seq_assoc, Mor.seq_assoc,
    IsoA.inv_hom_seq, ← tAllMap_seq]
  simp only [row, tAllMap_zsmul, ← zsign_parity, hg, a.2]
  rw [signFlip_hom, ← Mor.seq_assoc (map _), map_proj]
  cases g z <;> simp [coords_hom_proj, slotProj_def, tMap_neg]

end OAI.NumberTheory.Langlands.Recording.Record
