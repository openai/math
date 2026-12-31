module

public import OAI.NumberTheory.Langlands.MGL.CatMeasure
public import OAI.NumberTheory.Langlands.UnipMeasure
public import OAI.NumberTheory.Langlands.MGL.BinaryLemmas
public import OAI.NumberTheory.Langlands.MGL.BinaryTop

/-! # Adding a last row and column; disintegration of unipotent Haar -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.MGL

open MeasureTheory.Langlands
open _root_.MeasureTheory

variable {R : Type} {n : ℕ}

section
variable {ι : Type}

/-- Matrix extended with a last column. -/
def addCol (A : Matrix ι (Fin n) R) (x : ι → R) : Matrix ι (Fin (n+1)) R :=
  hcat rfl A (Matrix.of fun i _ => x i)

/-- Matrix extended with a last row. -/
def addRow (A : Matrix (Fin n) ι R) (x : ι → R) : Matrix (Fin (n+1)) ι R :=
  vcat rfl A (Matrix.of fun _ => x)

lemma addRow_castSucc (A : Matrix (Fin n) ι R) (x) (i : Fin n) :
    addRow A x i.castSucc = A i :=
  vcat_top (b:=1) ..

lemma addRow_last (A : Matrix (Fin n) ι R) (x) :
    addRow A x (Fin.last n) = x :=
  vcat_bot (b:=1) rfl A (Matrix.of fun _ => x) 0

lemma addCol_castSucc (A : Matrix ι (Fin n) R) (x) i (j : Fin n) :
    addCol A x i j.castSucc = A i j :=
  hcat_left (b:=1) ..

lemma addCol_last (A : Matrix ι (Fin n) R) (x) i :
    addCol A x i (Fin.last n) = x i :=
  hcat_right (b:=1) rfl A (Matrix.of fun i _ => x i) i 0

variable [MeasurableSpace R] [Fintype ι] (μ : Measure R) [SigmaFinite μ]

omit [SigmaFinite μ] in
lemma measurePreserving_oneRow :
    MeasurePreserving (fun x => Matrix.of fun _ => x)
      (Measure.pi fun _ => μ) (matMeasure (Fin 1) ι μ) := by
  let e := MeasurableEquiv.piUnique (fun _ : Fin 1 => ι → R)
  have eq : (fun x => Matrix.of (fun _ => x) : _ → Matrix (Fin 1) ι R) = e.symm := by
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  rw [eq]
  exact (measurePreserving_piUnique (fun _ : Fin 1 => Measure.pi fun _ => μ)).symm _

lemma measurePreserving_addRow :
    MeasurePreserving (fun p => addRow p.1 p.2)
      ((matMeasure (Fin n) ι μ).prod (Measure.pi fun _ => μ)) (matMeasure _ _ μ) :=
  (measurePreserving_vcat (b:=1) rfl ι μ).comp
    ((MeasurePreserving.id _).prod (measurePreserving_oneRow μ))

lemma measurePreserving_addCol :
    MeasurePreserving (fun p => addCol p.1 p.2)
      ((matMeasure ι (Fin n) μ).prod (Measure.pi fun _ => μ)) (matMeasure _ _ μ) :=
  (measurePreserving_hcat (b:=1) rfl ι μ).comp ((MeasurePreserving.id _).prod
    ((measurePreserving_matTranspose _ _ μ).comp (measurePreserving_oneRow μ)))
end

variable [CommRing R]

/-- Last-column extension in the mirabolic. -/
def frame (g : MGL n R) (x : Fin n → R) :=
  column x * embedUL (Nat.le_succ n) g

lemma frame_apply (g : MGL n R) (x) (i j : Fin n) :
    (frame g x).val i.castSucc j.castSucc = g.val i j := by
  let p := mirabColumn (.ofAdd x) * mirabLift g
  have e : mirabProj p = g := by
    rw [show p = _ from rfl, map_mul, mirabProj_mirabColumn, mirabProj_mirabLift, one_mul]
  exact (mirabProj_apply p i j).symm.trans (congrArg (fun a => a.val i j) e)

lemma frame_last (g : MGL n R) (x) (i : Fin n) :
    (frame g x).val i.castSucc (Fin.last n) = x i := by
  rw [← lastCol_apply, frame, lastCol_mul_embedUL, lastCol_column]

lemma frame_mirab (g : MGL n R) (x) : frame g x ∈ mirab (n+1) R :=
  (mirab _ _).mul_mem (column_mem_mirab _) (embedUL_mem_mirab _ _ (by omega))

lemma frame_rows (g : MGL n R) (x) :
    (frame g x).val = addRow (addCol g.val x) (eLast _ R) := by
  ext i j
  cases i using Fin.lastCases with
  | last =>
    rw [addRow_last, ← lastRow_apply]
    exact congrFun (frame_mirab g x) j
  | cast i =>
    rw [addRow_castSucc]
    cases j using Fin.lastCases with
    | last => rw [frame_last, addCol_last]
    | cast => rw [frame_apply, addCol_castSucc]

lemma frame_of_unit (A : Matrix (Fin n) (Fin n) R) (x)
    (h : IsUnit (addRow (addCol A x) (eLast _ R))) : IsUnit A := by
  have hm : h.unit ∈ mirab (n+1) R := by
    change lastRow h.unit = _
    funext j
    rw [lastRow_apply, IsUnit.unit_spec, addRow_last]
  refine ⟨mirabProj ⟨_,hm⟩, ?_⟩
  ext
  rw [mirabProj_apply]
  dsimp only
  rw [IsUnit.unit_spec, addRow_castSucc, addCol_castSucc]

def uframe (u : unip n R) (x : Fin n → R) : unip (n+1) R :=
  ⟨frame u x, (unip _ _).mul_mem (column_mem_unip _) ((embedUL_mem_unip ..).mpr u.prop)⟩

private abbrev U (n : ℕ) := (Blocks.ones n).Upper

private lemma indices (n : ℕ) : ∃ e : U n ⊕ Fin n ≃ U (n+1),
    (∀ p, (e (.inl p)).val = (p.val.1.castSucc, p.val.2.castSucc)) ∧
    (∀ i, (e (.inr i)).val = (i.castSucc, Fin.last n)) := by
  let f : U n ⊕ Fin n → U (n+1) := Sum.elim
    (fun p => ⟨(p.val.1.castSucc, p.val.2.castSucc),
      by simpa [Blocks.idx_ones] using p.prop⟩)
    (fun i => ⟨(i.castSucc, Fin.last n), by simp [Blocks.idx_ones]⟩)
  refine ⟨Equiv.ofBijective f ⟨?_,?_⟩, fun _ => rfl, fun _ => rfl⟩
  · rintro (⟨⟨i,j⟩,h⟩|i) (⟨⟨k,l⟩,h'⟩|k) e <;> simp [f] at e ⊢ <;> simp_all
    exact (Fin.castSucc_lt_last _).ne e.2.symm
  · rintro ⟨⟨i,j⟩,h⟩
    simp only [Blocks.idx_ones] at h
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last _) h).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact ⟨.inr i, rfl⟩
      | cast j =>
        exact ⟨.inl ⟨(i,j), by simpa [Blocks.idx_ones] using h⟩, rfl⟩

variable [TopologicalSpace R] [IsTopologicalRing R] [T2Space R]
  [LocallyCompactSpace R] [SecondCountableTopology R]
  [MeasurableSpace R] [BorelSpace R] (μ : Measure R) [μ.IsAddHaarMeasure]

lemma measurePreserving_uframe :
    MeasurePreserving (fun p => uframe p.1 p.2)
      ((unipHaar n μ).prod (Measure.pi fun _ => μ)) (unipHaar (n+1) μ) := by
  obtain ⟨e,el,er⟩ := indices n
  let F (p : unip n R × (Fin n → R)) :=
    Sum.elim ((Blocks.ones n).unipotentEquiv p.1) p.2 ∘ e.symm
  have eq : (fun p => uframe p.1 p.2) =
      (Blocks.ones (n+1)).unipotentEquiv.symm ∘ F := by
    funext p
    refine ((Blocks.ones (n+1)).unipotentEquiv.eq_symm_apply).mpr ?_
    funext t
    obtain ⟨t,rfl⟩ := e.surjective t
    rw [Blocks.unipotentEquiv_apply]
    cases t with
    | inl t =>
      simp only [el, F, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      exact frame_apply ..
    | inr i =>
      simp only [er, F, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact frame_last ..
  rw [eq]
  apply ((Blocks.ones (n+1)).measurePreserving_unipotentEquiv_symm μ).comp
  have h1 := measurePreserving_sumPiEquivProdPi_symm (fun _ : U n ⊕ Fin n => μ)
  have h2 := measurePreserving_arrowCongr' (fun _ => μ) (fun _ => μ) e
    (MeasurableEquiv.refl R) (fun _ => MeasurePreserving.id _)
  let : SecondCountableTopology ((Blocks.ones n).unipotent R) :=
    inferInstanceAs (SecondCountableTopology ↥((Blocks.ones n).unipotent R : Set (MGL n R)))
  exact (h2.comp h1).comp
    (((Blocks.ones n).measurePreserving_unipotentEquiv μ).prod (MeasurePreserving.id _))
end OAI.NumberTheory.Langlands.MGL
