module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Read
public import OAI.NumberTheory.Langlands.Cube.LayerEff
public import OAI.NumberTheory.Langlands.Cube.Rest

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Limits


namespace Test
open Cube cpx
open scoped Ac

variable {ι : Type} {S : Test ι} {C : Ac.{0}}

section
variable [Abel C]

private theorem ker_transfer {A B D A' B' D' : C} (a : IsoA A A') (b : IsoA B B')
    (c : IsoA D D') {f : Mor A B} {g : Mor B D} {f' : Mor A' B'} {g' : Mor B' D'}
    (ef : f ≫ₐ b.hom = a.hom ≫ₐ f') (eg : g ≫ₐ c.hom = b.hom ≫ₐ g')
    (h : g'.ker ≤ f'.range) :
    g.ker ≤ f.range := by
  intro y hy
  have hy : g y = 0 := hy
  have : g' (b.hom y) = 0 := by
    rw [← Mor.seq_apply, ← eg,Mor.seq_apply,hy]; simp
  obtain ⟨x,hx⟩ := h this
  refine ⟨a.inv x,?_⟩
  have e : b.hom (f (a.inv x)) = b.hom y := by
    rw [← Mor.seq_apply, ef,Mor.seq_apply]
    simpa
  simpa using congrArg (fun z => b.inv z) e

end

variable {n : ℕ}

open Rest

lemma late_rest {k : ℕ} (late : 2 ≤ k) (i : Layer (n+1) k) :
    i.val ≠ foot n false ∧ i.val ≠ foot n true := by
  have h := i.property
  constructor
  · intro e; rw [e,level_false] at h; omega
  · intro e; rw [e,level_true] at h; omega

def layerRest {k : ℕ} (late : 2 ≤ k) (i : Layer (n+1) k) : restIdx n :=
  (restEquiv n).symm ⟨i.val,late_rest late i⟩

lemma r_layerRest {k : ℕ} (late : 2 ≤ k) (i : Layer (n+1) k) :
    r n (layerRest late i) = i.val :=
  congrArg Subtype.val (Equiv.apply_symm_apply ..)

variable [QLinear C]
variable (R : S.Reading C) (X : Vtx (n+1) ⥤ S.Packet) (h : Cover (rest X) R.dom)
variable (Y : Vtx (n+1) → C) (f : ∀ s t, Edge s t → Mor (Y s) (Y t))

lemma enum_layerRest {k : ℕ} (late : 2 ≤ k) :
    Enumerates (R.apply (rest X) h) (2-k) (layerRest late) where
  inj _ _ e := Subtype.ext <| by rw [← r_layerRest late,e,r_layerRest late]
  shift i := by
    change 2 - (level (r n _) : ℤ) = _
    rw [r_layerRest,i.property]
  all j e := by
    change 2 - (level (r n j) : ℤ) = _ at e
    refine ⟨⟨r n j,by omega⟩, (restEquiv n).symm_apply_eq.mpr (Subtype.ext rfl)⟩

variable (e : ∀ i : restIdx n,
  R.eval.obj ⟨X.obj (r n i),h i⟩ ≅ Y (r n i))

def AwayEdges (e : ∀ i : restIdx n, R.eval.obj ⟨X.obj (r n i),h i⟩ ≅ Y (r n i)) :=
  ∀ i j (d : Edge (r n i) (r n j)),
    R.eval.map (show (⟨_,h i⟩ : FullDom R.dom) ⟶ ⟨_,h j⟩ from X.map (hom d.le)) ≫ (e j).hom =
      (e i).hom ≫ (f _ _ d).cat


variable {R X h Y e f}
open Preadditive

private theorem AwayEdges.delta (m : AwayEdges R X h Y f e) (i j : restIdx n) :
    (R.apply (rest X) h).d i j ≫ (e j).hom =
      (e i).hom ≫ (Cube.inc _ _ (f (r n i) (r n j))).cat := by
  let v : restIdx n → FullDom R.dom := fun i => ⟨_,h i⟩
  by_cases d : Edge (r n i) (r n j)
  · let g : v i ⟶ v j := X.map (hom d.le)
    have a : (R.apply (rest X) h).d i j =
        sign (r n i) (r n j) • R.eval.map g := by
      rw [← R.eval.map_zsmul]
      apply congrArg R.eval.map
      exact delta_le X d.le
    have b : (Cube.inc _ _ (f (r n i) (r n j))).cat =
        sign (r n i) (r n j) • (f _ _ d).cat :=
      inc_edge d _
    rw [a,b,zsmul_comp,comp_zsmul]
    exact congrArg _ (m i j d)
  · have a : (R.apply (rest X) h).d i j = 0 := by
      refine Eq.trans ?_ (R.eval.map_zero (X := v i) (Y := v j))
      apply congrArg R.eval.map
      exact delta_zero X d
    have b : (Cube.inc _ _ (f (r n i) (r n j))).cat = 0 := inc_zero d _
    rw [a,b,zero_comp,comp_zero]


variable (e)

private def compareR (i : restIdx n) (v : Vtx (n+1)) (a : r n i = v) :
    IsoA ((R.apply (rest X) h).cell i) (Y v) := by
  subst v
  exact ⟨(e i).hom,(e i).inv,(e i).hom_inv_id,(e i).inv_hom_id⟩

private def compareB {k : ℕ} (late : 2 ≤ k) :
    IsoA (bipro fun i => (R.apply (rest X) h).cell (layerRest late i))
      (bipro fun i : Layer (n+1) k => Y i.val) :=
  bipro.iso (fun i => compareR e _ _ (r_layerRest late i))

variable {e}

private theorem AwayEdges.panes (m : AwayEdges R X h Y f e)
    {i j : restIdx n} {v w} (a : r n i = v) (b : r n j = w) :
    Mor.ofCat ((R.apply (rest X) h).d i j) ≫ₐ (compareR e _ _ b).hom =
      (compareR e _ _ a).hom ≫ₐ Cube.inc _ _ (f v w) := by
  subst v w
  exact m.delta i j

private theorem AwayEdges.block (m : AwayEdges R X h Y f e) {k : ℕ} (late : 2 ≤ k)
    (next : 2 ≤ k+1) :
    block (R.apply (rest X) h) (layerRest late) (layerRest next) ≫ₐ (compareB e next).hom =
      (compareB e late).hom ≫ₐ diff Y f k := by
  apply bipro.ext
  intro j i
  rw [compareB,compareB,bipro.iso_hom,bipro.iso_hom,bipro.entry_seq_map,bipro.entry_map_seq,
    entry_diff,cpx.block,bipro.entry_matrix]
  exact m.panes _ _


/-- Clearance of late gaps in an edge diagram matching a reading
away from the initial edge gives suffix acyclicity in high degrees. -/
theorem AwayEdges.reads [Abel C] (m : AwayEdges R X h Y f e)
    (late : ∀ k, 3 ≤ k → Tight Y f k)
    (i : ℤ) (hi : 0 < i) : R.reads (rest X) (-i) := by
  let k := i.toNat + 1
  have l : 2 ≤ k := by omega
  have l' : 2 ≤ k+1 := by omega
  have l'' : 2 ≤ k+1+1 := by omega
  refine ⟨h,(eff_iff_block_le (s := layerRest l) (t := layerRest l')
    (u := layerRest l'') ?_ ?_ ?_).mpr ?_⟩
  · rw [show -i+1 = (2 : ℤ)-k by omega]; exact enum_layerRest ..
  · rw [show -i = (2 : ℤ)-((k+1 : ℕ) : ℤ) by omega]; exact enum_layerRest ..
  · rw [show -i-1 = (2 : ℤ)-((k+1+1 : ℕ) : ℤ) by omega]; exact enum_layerRest ..
  · exact ker_transfer _ _ _ (m.block l l') (m.block l' l'') <|
      (tight_succ ..).mp (late _ (by omega))

end Test
end OAI.NumberTheory.Langlands.LatticeModifications
