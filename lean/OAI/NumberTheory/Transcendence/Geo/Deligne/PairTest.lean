module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.LerayTest
public import OAI.NumberTheory.Transcendence.Geo.Deligne.ExtendPair
public import OAI.NumberTheory.Transcendence.Geo.Topos.SubcomplexDiagramPairing

/-!
# Multiplicativity of weight test
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory Deligne AlgebraicGeometry

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  CxSh.Arrow.god Geom.pushCx CxSh.Arrow.push
  CxSh.Pairing.onCochains Geom.leray

namespace Coeffs.Pairing

variable {J : Type*} [Category* J]
  {S : Sites J} {T : Sites J}
  {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}
  (p : Pairing A B C) (f : S.Map T)

def Rpush : Pairing (f.Rpush A) (f.Rpush B) (f.Rpush C) where
  app i := (p.app i).Rpush (f.app i)
  naturality g := by
    rw [Sites.Map.Rpush_map,Sites.Map.Rpush_map,Sites.Map.Rpush_map]
    exact (p.naturality g).Rpush _ _ _ (f.naturality g)

lemma maps_leray :
    p.rg.Maps (p.Rpush f).rg (f.leray A) (f.leray B) (f.leray C) :=
  fun i => (p.app i.unop).maps_leray (f.app i.unop)


private lemma rg_pair_trunc_mem (a b : ℤ) (i : Jᵒᵖ) {m n k : ℤ} (e : m+n=k) (x y) :
    (p.rg.app i).f e (((A.truncLE a).ι.rg.app i).f m x) (((B.truncLE b).ι.rg.app i).f n y)
      ∈ Set.range (((C.truncLE (a+b)).ι.rg.app i).f k) :=
  ⟨_, (p.maps_restrict (truncLE.pairing p (le_refl (a+b)))).rg i e x y⟩

lemma weightTest_pairs :
    (f.weightTest A).Pairs (f.weightTest B) (f.weightTest C) p.rg :=
  ⟨(p.Rpush f).rg, p.maps_leray f,
    (f.weights A).pair_dec (f.weights B) (f.weights C)
      (p.Rpush f).rg ((p.Rpush f).rg_pair_trunc_mem)⟩

end Coeffs.Pairing

namespace Deligne

variable {K : Type} [Field K]

lemma FilTest.Pairs.extended
    {F : (SchFT K)ᵒᵖ ⥤ Cx} {G : (SchFT K)ᵒᵖ ⥤ Cx} {H : (SchFT K)ᵒᵖ ⥤ Cx}
    {X : FilTest (restrictBasis F)} {Y : FilTest (restrictBasis G)} {Z : FilTest (restrictBasis H)}
    {p : Cx.PairingF F G H} (h : X.Pairs Y Z (restrictPair p)) :
    X.extended.Pairs Y.extended Z.extended p := by
  obtain ⟨q,m,n⟩ := h
  refine ⟨extendPair q, fun i => (extendPair_maps m i).comp (extendPair_fullUnit p i),
    fun a b => ?_⟩
  obtain ⟨r,e⟩ := n a b
  exact ⟨extendPair r,extendPair_maps e⟩

lemma snTest_pairs {S : Sites (SchFT K)} {A : Coeffs S} {B : Coeffs S} {C : Coeffs S}
    (p : A.Pairing B C) :
    (snTest A).Pairs (snTest B) (snTest C) (restrictPair p.rg) :=
  (p.whisker (SnPair.openF _)).weightTest_pairs (S.preMap (snOpen _))

end Deligne

end OAI.NumberTheory.Transcendence
