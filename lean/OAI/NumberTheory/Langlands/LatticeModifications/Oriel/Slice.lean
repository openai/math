module
public import OAI.NumberTheory.Langlands.LatticeModifications.Sightline
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse
import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Sum

/-! # Pulse additivity along any packets -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel
open _root_.CategoryTheory Category Preadditive

open DG Lab
open scoped Ac

variable {κ : Type} {U : Studio κ} {L : Lab κ} {c : Seal.Mode}
  {Y : Mint U.heart} (S : U.Sightline L c Y)
  {w : U.seed.Obj} {r : ℝ} {p q : U.test.Packet}

-- Studio composites
set_option backward.isDefEq.lazyProjDelta false

private lemma additive (X) : ((U.sight L c Y).obj X).Additive := by
  let H : Enh U.test.T Y.metal.C := (U.look Y L c).h.obj X
  change (U.test.gen ⋙ H.h).Additive
  infer_instance

/-- A fee at one live packet. -/
structure Slice (U : Studio κ) (w : U.seed.Obj) (p : U.test.Packet) where
  live : U.roll.live w p
  X : U.heart.C
  fee : Mor X (U.roll.obj w p)
  monic : fee.Monic

namespace Slice

variable (a : Slice U w p) (b : Slice U w q)

def moves (f : p ⟶ q) :=
  ∃ u, u ≫ₐ b.fee = a.fee ≫ₐ U.roll.map w f

private def back :
    Y.up.obj a.X ⟶
      ((U.sight L c Y).obj (((U.stage L).gen c).obj w)).obj p :=
  Y.up.map a.fee ≫ (S.iso w p a.live).inv

private lemma fee_eq :
    a.back S ≫ (S.iso w p a.live).hom = Y.up.map a.fee :=
  (assoc ..).trans ((congrArg (Y.up.map a.fee ≫ ·) (Iso.inv_hom_id _)).trans (comp_id _))

private theorem inlet (y : Y.Good r) :
    Inlet Y.metal.price (-1/2) (a.back S) := by
  refine (Green.transfer (S.iso w p a.live) ?_ (green_up y a.monic)).inlet
  erw [a.fee_eq S]



private lemma cancel {C : Type} [Category C] {W A B : C} (i : A ≅ B)
    {x y : W ⟶ A} : x ≫ i.hom = y ≫ i.hom → x = y :=
  (cancel_mono _).mp

private lemma cancel_iff {C : Type} [Category C] {W T A B : C} (i : A ≅ B)
    {x : W ⟶ A} {y : T ⟶ A} :
    Same (x ≫ i.hom) (y ≫ i.hom) ↔ Same x y :=
  ⟨Same.cancel _, fun h => h.post _⟩

private lemma leads {f : p ⟶ q} (g : a.moves b f) :
    Leads (a.back S ≫ ((U.sight L c Y).obj (((U.stage L).gen c).obj w)).map f) (b.back S) := by
  obtain ⟨u,e⟩ := g
  refine ⟨Y.up.map u, cancel (S.iso w q b.live) ?_⟩
  have e' :
    ((U.sight L c Y).obj (((U.stage L).gen c).obj w)).map f ≫ (S.iso w q b.live).hom =
    (S.iso w p a.live).hom ≫ Y.up.map (U.roll.map w f) :=
      (S.vertex w).naturality f a.live b.live
  erw [assoc,e',← assoc,a.fee_eq, assoc,b.fee_eq]
  exact (Y.up.map_comp _ _).symm.trans
    ((congrArg Y.up.map e.symm).trans (Y.up.map_comp _ _))

variable {X : ((U.stage L).sec c).C.Obj} (f : X ⟶ ((U.stage L).gen c).obj w)

abbrev reads : Prop :=
  Same ((U.seen L c Y p).map f ≫ (S.iso w p a.live).hom) (Y.up.map a.fee)

private lemma iff_back :
    a.reads S f ↔ Same (((U.sight L c Y).map f).app p) (a.back S) := by
  unfold reads
  rw [← a.fee_eq S]
  exact cancel_iff _


attribute [local instance] additive

lemma total {ι : Type} [Fintype ι] {q : ι → U.test.Packet}
    (y : Y.Good r)
    (b : ∀ i, Slice U w (q i))
    (u : ∀ i, p ⟶ q i) (v : ∀ i, q i ⟶ p) (e : ∑ i, u i ≫ v i = 𝟙 p)
    (up : ∀ i, a.moves (b i) (u i)) (down : ∀ i, (b i).moves a (v i))
    (h : ∀ i, (b i).reads S f) :
    a.reads S f :=
  (a.iff_back ..).mpr <| by_total (C := Y.metal.C.triCat) u v e ((U.sight L c Y).map f)
    (a.inlet S y) (fun i => (b i).inlet S y)
    (fun i => leads S _ _ (up i)) (fun i => leads S _ _ (down i))
    fun i => ((b i).iff_back ..).mp (h i)

end Slice
end OAI.NumberTheory.Langlands.LatticeModifications.Oriel

