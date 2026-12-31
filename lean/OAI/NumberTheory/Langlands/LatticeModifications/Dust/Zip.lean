module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Mill.Emit
public import OAI.NumberTheory.Langlands.BiproWhisker
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.DustStack

/-!
# Columns on a product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

section
variable {N : Ac} [Tensor N] {I J K : Type} [Finite I] [Finite J] [Finite K]

open bipro

private def scatter (A : I → N) (B : J → N) :
    IsoA (bipro A ⊗ₒ bipro B) (bipro fun ij : I × J => A ij.1 ⊗ₒ B ij.2) :=
  (wrIso ..).trans <|
  (iso fun i => (tLeft (A i)).biproIso _).trans <|
    flattenProd (fun ij : I × J => A ij.1 ⊗ₒ B ij.2)

variable {A : I → N} {B : J → N}

private lemma scatter_proj (i : I) (j : J) :
    (scatter A B).hom ≫ₐ proj _ (i,j) = proj A i ⊗ₐ proj B j := by
  simp [scatter]
  erw [map_proj_seq, AF.biproIso_hom_proj]
  erw [← Mor.seq_assoc, wrIso_hom_proj]
  exact wr_seq_wl (proj A i) (proj B j)

lemma split_ext {X} {f g : Mor X (bipro A ⊗ₒ bipro B)}
    (h : ∀ i j, f ≫ₐ proj _ i ⊗ₐ proj _ j = g ≫ₐ proj _ i ⊗ₐ proj _ j) : f = g := by
  apply (scatter A B).hom_isIso.cancel_right.mp
  apply ext_in
  rintro ⟨i,j⟩
  rw [Mor.seq_assoc, Mor.seq_assoc, scatter_proj]
  apply h

lemma split_iso (e : K ≃ I × J) {C : K → N} {f : Mor (bipro A ⊗ₒ bipro B) (bipro C)}
    {g : ∀ k, Mor (A (e k).1 ⊗ₒ B (e k).2) (C k)}
    (h : ∀ k, f ≫ₐ proj _ k = proj _ (e k).1 ⊗ₐ proj _ (e k).2 ≫ₐ g k)
    (hg : ∀ k, (g k).IsIso) : f.IsIso := by
  let r := reindex (fun ij : I × J => A ij.1 ⊗ₒ B ij.2) e
  have : f = (scatter A B).hom ≫ₐ r.inv ≫ₐ bipro.map g := by
    apply ext_in
    intro k
    rw [h, Mor.seq_assoc, Mor.seq_assoc, map_proj, ← Mor.seq_assoc r.inv]
    unfold r
    rw [reindex_inv_proj, ← Mor.seq_assoc, scatter_proj]
  rw [this]
  exact (scatter ..).hom_isIso.seq (r.inv_isIso.seq (iso fun k => (hg k).iso).hom_isIso)

end

variable {N : Ac.{0}} [Tensor N]
variable {α : Type} [DecidableEq α]
variable {F : Finset α} {c d e : Cell α}

namespace Mill

def zip (m : Mill N α) (c d e : Cell α) :
    Mor ((m.cell c).col ⊗ₒ (m.cell d).col) (m.cell e).col :=
  bipro.lift fun s =>
    bipro.proj _ (s.res _) ⊗ₐ bipro.proj _ (s.res _) ≫ₐ m.mul c d e

variable {m : Mill N α}

lemma zip_proj (s : Bits e.G) :
    m.zip c d e ≫ₐ bipro.proj _ s =
      bipro.proj _ (s.res _) ⊗ₐ bipro.proj _ (s.res _) ≫ₐ m.mul c d e :=
  bipro.lift_proj ..

lemma Valid.zip_braid (v : m.Valid F) (j : Join c d e) (fit : e.Fits F) :
    m.zip c d e = (tBraid ..).hom ≫ₐ m.zip d c e := by
  have hm : m.mul c d e = (tBraid ..).hom ≫ₐ m.mul d c e :=
    v.prod_braid j.base fit.sub j.dust fit.grains
  apply bipro.ext_in
  intro s
  rw [zip_proj, Mor.seq_assoc, zip_proj, hm]
  strings

private lemma res_bij {G H J : Finset α} (j : CatWords G H J) :
    Function.Bijective (fun s : Bits J => (s.res G,s.res H)) := by
  rcases j with ⟨h,rfl⟩
  constructor
  · intro x y e
    obtain ⟨a,b⟩ := Prod.mk.inj e
    exact x.res_join.symm.trans ((congrArg₂ Bits.join a b).trans y.res_join)
  · rintro ⟨a,b⟩
    exact ⟨a.join b, Prod.ext (a.join_left b h) (a.join_right b h)⟩

lemma zip_iso (j : Join c d e) (h : (m.mul c d e).IsIso) : (m.zip c d e).IsIso :=
  split_iso (Equiv.ofBijective _ (res_bij j.dust))
    (g := fun _ => m.mul c d e) zip_proj (fun _ => h)

end Mill

namespace Join

lemma swapCells (j : Join c d e) : Join d c e := ⟨j.base.symm, j.dust.symm⟩

lemma leftCell (j : Join c d e) (fit : e.Fits F) : c.Fits F :=
  ⟨j.base.left.trans fit.sub, j.dust.left.trans fit.grains,
    fun h => (fit.apart (j.dust.left h)).mono_left j.base.left⟩

end Join

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
