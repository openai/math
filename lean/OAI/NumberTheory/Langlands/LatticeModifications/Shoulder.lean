module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtlasGear
public import OAI.NumberTheory.Langlands.LatticeModifications.ToastPair
public import OAI.NumberTheory.Langlands.LatticeModifications.PanelGeo

import OAI.NumberTheory.Langlands.AG.Space.TargetProj
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Passport
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasStandard
public import OAI.NumberTheory.Langlands.AG.EQC.Exterior

/-! Equivariant Plücker on the inlet -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} [Finite E] (σ : E ≃ E)
    (A v B : List (Step n E)) (x y : Step n E)

public lemma chain.panel.affine [Grass.API] [TargetLocal (k := k) Affine] :
    Affine (chain.panel p k y) := by
  have := chain.panel_iso p k y
  rw [← perfection.homLift_proj p (chain.panel p k y)]
  exact Affine.comp (.of_isIso _) (perfection.lateral_affine p (Grass.representable_π ..))

namespace uAtlas
open chain

private abbrev slot (l : ℕ∞) :
    uAtlas p k σ (A ++ ([y,x] ++ B)) l ⟶ chain p k [y] :=
  returnLeg.path .. ≫ mid .. ≫ left p k [y] [x]

private lemma shoulder {l m : ℕ∞} (h : Room (A ++ ([y,x] ++ B)) l m)
    (hl : 0 < l) :
    ∃ L : ELine (action p k σ h).gd, L.val = (panel.stripe p k y).pull (slot ..) := by
  let f := slot p k σ A B x y l
  have old : VertexSeat f y.factor (panel.high p k y) := by
    refine ⟨A.length,0,?_⟩
    intros; rw [shrinkBy_zero]; rfl
  have young : VertexSeat f y.factor (panel.low p k y) :=
    ⟨A.length+1, y.grShift, fun _ => rfl⟩
  let q := vertexPassport h (hl.trans_le h.le) old young
    (d := 1) (by simpa using Order.one_le_iff_ne_zero.mpr hl.ne') (panel.down ..).shrink_le
  exact ⟨(q.descend (panel.down ..).le).det ((panel.quotient_rank ..).pull f), rfl⟩

end uAtlas

namespace uGear
open uAtlas

public lemma shoulder [AmpleAPI] [Grass.API] [TargetLocal (k := k) Affine]
    {l m : ℕ∞} (h : Room (A ++ (v ++ B)) l m) (h' : Room (A ++ ([y,x] ++ B)) l m)
    (hl : 0 < l) (rep : Representable (pair.fst p k v [y,x]))
    (u : UniversallyClosed (pair.fst p k v [y,x])) :
    ∃ L : ELine (action p k σ h h').gd, RelAmple (fst ..) L.val := by
  obtain ⟨L,e⟩ := uAtlas.shoulder p k σ A B x y h' hl
  refine ⟨L.pull (equivariant_snd p k σ h h').map,?_⟩
  change RelAmple _ (L.val.pull (snd ..))
  have z : snd p k σ A v [y,x] B l ≫ slot .. = core .. ≫ pair.strip .. := by
    rw [slot,snd_path_assoc,gear.snd_mid_assoc]; rfl
  rw [e, ← QC.Line.pull_comp,z]
  exact (pair.strip_ample p k _ _ _ (chain.panel.affine ..) rep u).base
    (core_isPullback ..)

end OAI.NumberTheory.Langlands.LatticeModifications.uGear
