module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert.Tray
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Pastry
public import OAI.NumberTheory.Langlands.CategoryTheory.IsPullback.PointPullback

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Ordnance.Dessert

open Langlands

open _root_.CategoryTheory Langlands.AG Space Mint

variable {R : Roster} {S T : Shape R}

variable {σ : Type} {A : Ordnance S} {E : A.Edition σ} {O O' : Layer S}
  {X : A.Cell O} {Y : A.Cell O'}
  {N : Node R.k}

private lemma sp (a : X.Arrow Y) (x y) (e : ptMap X.farm.spIncl x = ptMap a.farmMap.map y) :
    y ∈ Set.range (ptMap Y.farm.spIncl) := by
  obtain ⟨p,-,rfl⟩ := (pb.isPullback ..).exists_pt x y e
  induction p with | point C z t =>
    rcases z with ⟨⟨b,c⟩,h⟩
    let d : Y.M.special.space C := ⟨(c,⟨_,by
      change Y.farm.t.app c = _
      have k := a.farmMap.t c
      have u : a.farmMap.layer.e = 1 := a.unit
      erw [u, Ground.ram_one] at k
      exact k.symm.trans ((congrArg _ h.symm).trans (X.farm.t_spIncl b))⟩),rfl⟩
    exact ⟨point d t, rfl⟩


private lemma comm {k : Type} [Field k] {X Y Z T : Space k} {x : GD X} {y : GD Y}
    {z : GD Z} {t : GD T} {f g h i}
    (a : GD.Map x y f) (b : GD.Map y z g) (c : GD.Map x t h) (d : GD.Map t z i)
    (e : f ≫ g = h ≫ i) (q : (a.trans b).arr = (c.trans d).arr)
    {r s u v} {l : ptMap f ⁻¹' s ⊆ r} {m : ptMap g ⁻¹' u ⊆ s}
    {n : ptMap h ⁻¹' v ⊆ r} {o : ptMap i ⁻¹' u ⊆ v} (w) :
    WK.pullG a l (WK.pullG b m w) = WK.pullG c n (WK.pullG d o w) := by
  rw [← WK.pullG_trans, ← WK.pullG_trans]
  · suffices ∀ {j r'} (A : GD.Map x z j) (B : GD.Map x z r') (h : ptMap j ⁻¹' u ⊆ r) (i),
        j = r' → A.arr = B.arr → WK.pullG A h w = WK.pullG B i w from this _ _ _ _ e q
    rintro _ _ A B _ _ rfl e
    cases A; cases B; cases e; rfl
  · exact fun _ p => n (o (by simpa using p))
  · exact fun _ p => l (m (by simpa using p))

variable (w : Window N (E.q X)) (a : X.Arrow Y)

def reach : Window N (E.q Y) := ⟨_,a.special.gdMap.trans w.map⟩

def link : (reach w a).view.Map w.view := ⟨_,a.special.gdMap,fun p => by
  change _ → ptMap (a.special.map ≫ w.f) p ∈ N.cap
  erw [ptMap_comp]
  exact id⟩


lemma total {x} (h : w.FromTotal x) : (reach w a).FromTotal ((link w a).kPull x) := by
  obtain ⟨m,y,rfl⟩ := h
  let W := reach w a
  have thru (z) (ez : ptMap a.farmMap.map (ptMap Y.farm.spIncl z) ∈ w.tin) :
      z ∈ W.view.cap :=
    (link w a).sub (m (show ptMap X.farm.spIncl (ptMap a.farmMap.special.map z) ∈ _ by
      rwa [← ptMap_comp,a.farmMap.comm,ptMap_comp]))
  have t : ptMap a.farmMap.map ⁻¹' w.tin = W.tin := by
    ext z
    constructor
    · intro e
      obtain ⟨b,r,p⟩ := e
      obtain ⟨u,rfl⟩ := sp a b z p
      exact ⟨u,thru _ ⟨b,r,p⟩,rfl⟩
    rintro ⟨u,r,rfl⟩
    refine ⟨ptMap a.farmMap.special.map u,?_,?_⟩
    · change ptMap w.f (ptMap _ u) ∈ N.cap
      rw [← ptMap_comp]
      exact r
    · change ptMap X.farm.spIncl _ = _
      rw [← ptMap_comp,a.farmMap.comm,ptMap_comp]
      rfl
  have s : ptMap Y.farm.spIncl ⁻¹' W.tin ⊆ W.view.cap := by
    rw [← t]; exact fun z => thru z
  exact ⟨s, WK.pullG a.farmMap.gdMap t.le y,
    (comm _ _ _ _ a.farmMap.comm a.farmMap.comm_arr y).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Dessert
