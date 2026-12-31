module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Cashbox
import OAI.CategoryTheory.Langlands.CatRat
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Footlight

/-!
# Edges at positive cubes

An actual printing implies that every Koszul cube wholly inside
the seating domain satisfies the edge statements in the unminted
heart: joint mono at the source, joint epi at the sink.

Compare realizations on complexes over the full subcategory of
visible points of one row. One comes from pack restriction to
a seed; one from enhancing the mint. The Koszul total vanishes.
The elementary extreme-term test suffices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Rees DG _root_.CategoryTheory Filter Topology
open scoped Ac

set_option autoImplicit false

variable {S : Type} [SmallCategory S] [Preadditive S] [Linear ℚ S]
    {ι : Type} {d : ι → ℕ} {H : Heart}
    {u : S → Probe.Line ℚ d → Prop}

open Limits Preadditive
open Probe (koszul)

def Stepped {C : Type} [SmallCategory C] [Preadditive C]
    {n : ℕ} (X : Cube.Vtx n ⥤ C) : Prop :=
  ∀ s {A B} (f : A ⟶ X.obj s) (g : X.obj s ⟶ B),
    (∀ t (e : Cube.Edge s t), f ≫ X.map (Cube.hom e.le) = 0) →
    (∀ t (e : Cube.Edge t s), X.map (Cube.hom e.le) ≫ g = 0) →
    f ≫ g = 0

-- Faster unification of enhanced pack and vertex components
set_option backward.isDefEq.lazyProjDelta false

def Responds {C : Type} [SmallCategory C] [Preadditive C]
    (s : Pad u ⥤ C) : Prop :=
  ∀ (e : S) p i {h : ℚ} (hh : 0 ≤ h)
    (ok : ∀ j, u e ((koszul d p i hh).obj j)),
    Stepped (FullDom.lift (koszul d p i hh) ok ⋙ Pad.row u e ⋙ s)

private lemma litfoot {C : Type} [SmallCategory C] [Preadditive C] [Linear ℚ C]
    {D : DGCat.{0}} [Stable D] {F : Enh (cpx C) D} (faith : (cpx.ι C ⋙ F.h).Faithful)
    {n : ℕ} {X : Cube.Vtx n ⥤ C}
    (z : IsZero (F.ob (Cube.tot X))) : Stepped X := by
  intro s A B f g hf hg
  apply footlight F faith (Cube.tot X) z s
  · intro t
    change f ≫ Cube.delta X s t = 0
    by_cases e : Cube.Edge s t
    · rw [Cube.delta_le X e.le,comp_zsmul,hf t e,smul_zero]
    · rw [Cube.delta_zero X e,comp_zero]
  · intro t
    change Cube.delta X t s ≫ g = 0
    by_cases e : Cube.Edge t s
    · rw [Cube.delta_le X e.le,zsmul_comp,hg t e,smul_zero]
    · rw [Cube.delta_zero X e,zero_comp]

private theorem switch_on
    {S' : Type} [SmallCategory S'] [Preadditive S'] [Linear ℚ S']
    {D : DGCat.{0}}
    (F : S ⥤ S') [F.Additive] (G : Enh (cpx S') D) :
    (atGens D).obj (G.comp (cpx.map F).enh) = F ⋙ cpx.ι _ ⋙ G.h := by
  change cpx.ι _ ⋙ (G.comp (cpx.map F).enh).h = _
  rw [DGCat.Obj.comp_h,Strict.enh_h, ← Functor.assoc, cpx.ι_map, Functor.assoc]

variable {A : Mint H} {s : Pad u ⥤ H.C}

theorem Printed.responds [MoritaLaw] {X} (x : Printed A s X)
    (faith : A.up.Faithful) (bi : Pad.Bi s) : Responds s := by
  obtain ⟨G,gen⟩ := cpx.enhance A.up (sotto A (𝟭 _) (𝟭 _))
  intro e p i h hh ok
  let F := Pad.row u e ⋙ s
  have _ : F.Additive := bi.row e
  let I := FullDom.inc (u e)
  let R := X.ob ((cpx.ι _).obj e)
  let L := (Probe.spec ℚ d).under R
  let g := G.comp (cpx.map F).enh
  let j := L.comp (cpx.map I).enh
  have ug : (atGens _).obj g = F ⋙ A.up :=
    (switch_on F G).trans (by rw [gen])
  have uj : (atGens _).obj j = Pad.row u e ⋙ stalls u X :=
    (switch_on I L).trans ((seating u).glance_row X e).symm
  obtain ⟨ex⟩ := x
  let iv : (atGens _).obj j ≅ F ⋙ A.up :=
    eqToIso uj ≪≫ Functor.isoWhiskerLeft (Pad.row u e) ex
  obtain ⟨ig,_⟩ := atGens_quietFF.iso ((sotto A F F).of_iso iv.symm (eqToIso ug.symm))
    (iv ≪≫ eqToIso ug.symm)
  let K := FullDom.lift (koszul d p i hh) ok
  apply litfoot (F := G) (by rwa [gen])
  change IsZero (G.ob (Cube.tot (K ⋙ F)))
  rw [← Cube.map_tot]
  change IsZero (g.ob (Cube.tot K))
  have z : IsZero (j.ob (Cube.tot K)) := by
    change IsZero (L.ob ((cpx.map I).obj (Cube.tot K)))
    rw [Cube.map_tot]
    exact Probe.kills R p i hh
  exact z.of_iso ((vert _ _).h.mapIso ig.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
