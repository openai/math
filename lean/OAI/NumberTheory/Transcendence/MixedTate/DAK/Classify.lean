module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.EBar
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Part
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.YTools
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism

/-!
# Classifying maps

A Classifier for a cell L in BMat is a strict arrow Y(L)→Z[EG].
On forgetting matrices this gives a classifying map Y(forget L)→Z[BG]
and hence an augmentation forget L→point. Conversely every augmentation
arises this way.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open Modular.Segre BMat Parts Cell
open EBar (base total project)
open YTools

variable {k : Type} [Field k] {ι κ : Type} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

abbrev ground (L : Cell (BMat k ι)) := L.map (BMat.forget k ι)

abbrev forgetMap {L L' : Cell (BMat k ι)} (a : L ⟶ L') : ground L ⟶ ground L' :=
  mapMap _ a

abbrev Classifier (L : Cell (BMat k ι)) := L.yoneda ⟶ Chains (total k ι)

namespace Classifier

variable {L L' : Cell (BMat k ι)}

def down (f : Classifier L) : (ground L).yoneda ⟶ Chains (base k ι) :=
  send _ (f ≫ chainMap _ (project k ι))

def pre (a : L' ⟶ L) (f : Classifier L) : Classifier L' := yonedaMap a ≫ f

lemma down_pre (a : L' ⟶ L) (f : Classifier L) :
    down (pre a f) = yonedaMap (forgetMap a) ≫ down f := by
  rw [down, pre, Category.assoc, send_pre]; rfl

lemma here_down (f : Classifier L) (i : L.ι) (n) :
    here (down f) i n = ((chainMap _ (project k ι)).app _).f n (here f i n) :=
  here_send _ _ i n

lemma down_realize (R : Piece (total k ι)) (h : R.Good) :
    down (R.realize h) = R.realizeAlong h _ (project k ι) := rfl

def push (ρ : Rho ι κ) (f : Classifier L) : Classifier (L.map ρ.push) :=
  send _ (f ≫ chainMap _ (EBar.totalMap k ρ))

variable (k) in
def basechange (ρ : Rho ι κ) : Chains (base k ι) ⟶ Chains (base k κ) :=
  Functor.whiskerRight (EBar.baseMap k ρ) (SC.chainFunctor ℤ)

abbrev identify (L : Cell (BMat k ι)) (ρ : Rho ι κ) :
    ground L ⟶ ground (L.map ρ.push) :=
  (L.mapCompIso ρ.push (BMat.forget k κ)).hom

lemma down_push (ρ : Rho ι κ) (f : Classifier L) :
    yonedaMap (identify L ρ) ≫ down (push ρ f) = down f ≫ basechange k ρ := by
  refine here_ext fun i n =>
    (here_throughMapCompIso _ _ (down (push ρ f)) i n).trans ?_
  rw [here_down, push, here_send, here_comp, here_comp, here_down]
  have w := congrArg (SC.chainFunctor ℤ).map (EBar.project_map k ρ (Opposite.op (L.X i)))
  have w := ((SC.chainFunctor ℤ).map_comp _ _).symm.trans (w.trans ((SC.chainFunctor ℤ).map_comp _ _))
  exact congrArg (fun g => g.f n (here f i n)) w

def augMap {C : Type*} [Category.{0} C] (X : Cᵒᵖ ⥤ SSet.{0}) :
    Chains X ⟶ constant C where
  app s := SC.aug ℤ (X.obj s)
  naturality _ _ f := by
    change _ = _ ≫ 𝟙 _
    rw [Category.comp_id]
    exact SC.aug_map ℤ (X.map f)

variable (k) in
lemma basechange_aug (ρ : Rho ι κ) :
    basechange k ρ ≫ augMap _ = augMap _ :=
  NatTrans.ext (funext fun s => SC.aug_map ℤ ((EBar.baseMap k ρ).app s))

abbrev tip (k : Type) [Field k] := Cell.single (SmFT.base k)

abbrev ptIso (k : Type) [Field k] : (tip k).yoneda ≅ constant (SmFT k) :=
  pointIso (SmFT.isTerminal k)

def aug (f : Classifier L) : ground L ⟶ tip k :=
  yonedaPreimage (down f ≫ augMap _ ≫ (ptIso k).inv)

lemma aug_pre (a : L' ⟶ L) (f : Classifier L) :
    aug (pre a f) = forgetMap a ≫ aug f := by
  apply yonedaMap_injective
  simp [aug, down_pre]

lemma aug_push (ρ : Rho ι κ) (f : Classifier L) :
    identify L ρ ≫ aug (push ρ f) = aug f := by
  apply yonedaMap_injective
  simp only [aug, yonedaMap_comp, yonedaMap_yonedaPreimage]
  rw [← Category.assoc, down_push, Category.assoc, ← Category.assoc (basechange ..),
    basechange_aug]

lemma res_down_aug (f : Classifier L) :
    res _ (down f ≫ augMap _) = f ≫ augMap _ := by
  refine here_ext fun i n => ?_
  rw [here_res, here_comp, here_down]
  exact congrArg (fun g => g.f n (here f i n))
    (SC.aug_map ℤ ((project k ι).app (Opposite.op (L.X i))))

lemma exists_of_aug (a : ground L ⟶ tip k) :
    ∃ f : Classifier L, aug f = a := by
  obtain ⟨f,e⟩ := yoneda_lift (augMap (total k ι))
    (fun i => (SC.terminalContract ℤ (Limits.IsTerminal.ofUnique (Codiscrete.mk 1))).aug_qiso)
    (fun i x => ⟨_, congrArg (fun g => g.f _ x) (SC.aug_atVertex ℤ (X := (total k ι).obj
      (Opposite.op (L.X i))) (ComposableArrows.mk₀ (Codiscrete.mk 1)))⟩)
    (res _ (yonedaMap a ≫ (ptIso k).hom))
  refine ⟨f, yonedaMap_injective ?_⟩
  have w := res_injective (BMat.forget k ι) ((res_down_aug f).trans e)
  rw [aug, yonedaMap_yonedaPreimage, ← Category.assoc, w, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

end Classifier
end OAI.NumberTheory.Transcendence.MixedTate.DAK
