module

public import OAI.NumberTheory.Langlands.PortArray
public import OAI.NumberTheory.Langlands.Port.Sub

/-! # Inserting rectangular matrices at a port -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Port

open CategoryTheory.Langlands

open scoped Ac
open bipro hiding map_zero

variable {A : Ac} [Tensor A] {X Y : A} (p : Port X Y)
  {I J K : Type*} [Finite I] [Finite J] [Finite K]

def rect (f : Mor (copies I X) (copies J X)) : Mor (copies I Y) (copies J Y) :=
  matrix fun j i => p.insert (entry f j i)

@[simp] theorem entry_rect (f : Mor (copies I X) (copies J X)) (j i) :
    entry (p.rect f) j i = p.insert (entry f j i) := entry_matrix ..

theorem rect_aid :
    p.rect (aid (copies I X)) = aid _ := by
  refine ext fun j i => ?_
  by_cases h : j = i
  · subst h; simp
  · rw [entry_rect, entry_aid_ne _ h, entry_aid_ne _ h, map_zero]

theorem rect_seq (f : Mor (copies I X) (copies J X)) (g : Mor _ (copies K X)) :
    p.rect (f ≫ₐ g) = p.rect f ≫ₐ p.rect g := by
  let := Fintype.ofFinite J
  refine ext fun k i => ?_
  simp [entry_seq, map_sum, insert_seq]

theorem rect_map (f : I → Mor X X) :
    p.rect (bipro.map f) = bipro.map (fun i => p.insert (f i)) := by
  refine ext fun j i => ?_
  by_cases h : j = i
  · subst h; simp
  · rw [entry_rect, entry_map_ne _ h, entry_map_ne _ h, map_zero]

def bundle (I : Type*) [Finite I] (P : A) (e : IsoA (X ⊗ₒ P) Y) :
    IsoA (copies I X ⊗ₒ P) (copies I Y) :=
  ((tRight P).biproIso _).trans (bipro.iso (fun _ => e))

theorem array_bundle (P : A) (e : IsoA (X ⊗ₒ P) Y) :
    (mk P e).array I = mk P (bundle I P e) := array_mk ..

theorem rect_mk (P : A) (e : IsoA (X ⊗ₒ P) Y) (f : Mor (copies I X) (copies J X)) :
    (mk P e).rect f = (bundle I P e).inv ≫ₐ (tRight P).map f ≫ₐ (bundle J P e).hom := by
  refine ext fun j i => ?_
  simp only [entry_rect, insert_mk, bundle, IsoA.trans_inv, IsoA.trans_hom,
    iso_hom, iso_inv, Mor.seq_assoc, entry_map_seq]
  rw [← Mor.seq_assoc _ _ (bipro.map _), ← Mor.seq_assoc _ _ (bipro.map _),
    entry_seq_map, AF.biproIso_entry]
  rfl

theorem insert_array (f : Mor (copies I X) (copies I X)) :
    (p.array I).insert f = p.rect f := by
  cases p
  rw [array_bundle, insert_mk, rect_mk]
  rfl

variable [Abel A] [TensorExact A]

theorem array_push (f : Mor (copies I X) (copies J X)) (U : Sb (copies I X)) :
    (p.array J).sub (f.push U) = (p.rect f).push ((p.array I).sub U) := by
  cases p
  rw [array_bundle, array_bundle, sub_mk, sub_mk, rect_mk, (tRight_exact _).sub_push]
  simp [← Mor.seq_push]

theorem array_pull (f : Mor (copies I X) (copies J X)) (U : Sb (copies J X)) :
    (p.array I).sub (f.pull U) = (p.rect f).pull ((p.array J).sub U) := by
  cases p
  rw [array_bundle, array_bundle, sub_mk, sub_mk, rect_mk, (tRight_exact _).sub_pull,
    Mor.seq_pull, Mor.seq_pull, IsoA.hom_monic _ |>.pull_push, IsoA.push_eq_pull]

end OAI.NumberTheory.Langlands.Port
