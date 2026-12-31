module

public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Relight
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Row

/-!
# Transport pinned saturation along a relighting
-/

@[expose] public noncomputable section



namespace OAI.NumberTheory.Langlands.LatticeModifications.Studio.BeamLink

open _root_.CategoryTheory DG Cache

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable {ι : Type} {U : Studio ι} {H : Heart} {f : AF U.heart.C H.C}
  {L : Lab ι} {c : Seal.Mode} {Y : Mint H} (b : BeamLink U f L c Y)
  (s : U.Sightline L c (Y.withView f))

variable {X : ((U.stage L).sec c).C.Obj} {a}
  (pin : X ⟶ ((U.stage L).gen c).obj a)
  {p} (h : U.roll.live a p)

abbrev aim := b.F.map pin ≫ (b.gen a).hom

local notation "A" => U.seen L c (Y.withView f) p
local notation "B" => seen (U.relight f) L c Y p

variable {K M : Y.metal.C.Obj}
  (link : Y.up.obj (f (U.roll.obj a p)) ⟶ M)

lemma square :
    ((b.sees p).app X).hom ≫ (B).map (b.aim pin) ≫
        (((b.lit s).iso a p h).hom ≫ link) =
    (A).map pin ≫ ((s.iso a p h).hom ≫ link) := by
  erw [aim, (B).map_comp, Category.assoc ((B).map (b.F.map pin)), ← b.sq,
    Category.assoc ((b.sees p).hom.app _) _ link,
    Category.assoc ((B).map (b.gen a).hom) _ link, NatTrans.naturality_assoc]
  rfl

lemma track (insert : K ⟶ M) (i : K ≅ (A).obj X)
    (hi : i.hom ≫ (A).map pin ≫ ((s.iso a p h).hom ≫ link) = insert) :
    ∃ j : (B).obj (b.F.obj X) ≅ K,
      j.hom ≫ insert = (B).map (b.aim pin) ≫ (((b.lit s).iso a p h).hom ≫ link) := by
  let r := i ≪≫ ((b.sees p).app X)
  refine ⟨r.symm, ?_⟩
  erw [← cancel_epi r.hom, Iso.hom_inv_id_assoc]
  change _ = (i.hom ≫ _) ≫ _
  erw [Category.assoc, b.square, hi]

variable {Z : Type} {T} (cash : Z → (b.F.obj X ⟶ T))

lemma fetch :
    ∃ Y, ∃ d : Z → (X ⟶ Y), ∃ j : b.F.obj Y ≅ T,
      ∀ z, b.F.map (d z) ≫ j.hom = cash z := by
  let j := b.F.objObjPreimageIso T
  exact ⟨_, fun z => b.F.preimage (cash z ≫ j.inv), j,
    fun z => by rw [Functor.map_preimage, Category.assoc, j.inv_hom_id, Category.comp_id]⟩

lemma read {T₀} {d : Z → (X ⟶ T₀)} (j : b.F.obj T₀ ≅ T)
    (hj : ∀ z, b.F.map (d z) ≫ j.hom = cash z)
    (r : Row Z Y.metal.C.Obj) (insert : r.src ⟶ M)
    (i : (Row.mk _ _ cash).map (B) ≅ r)
    (hi : i.hom.src ≫ insert = (B).map (b.aim pin) ≫ (((b.lit s).iso a p h).hom ≫ link)) :
    ∃ j : (Row.mk _ _ d).map (A) ≅ r,
      j.hom.src ≫ insert = (A).map pin ≫ ((s.iso a p h).hom ≫ link) := by
  let k : (Row.mk _ _ d).map b.F ≅ Row.mk _ _ cash :=
    Row.isoMk (Iso.refl _) j (fun a => (hj a).trans (Category.id_comp _).symm)
  refine ⟨Row.moveIso _ (b.sees p) ≪≫ Row.mapIso k (B) ≪≫ i, ?_⟩
  change (((b.sees p).app X).hom ≫ (B).map (𝟙 _) ≫ i.hom.src) ≫ insert = _
  erw [(B).map_id, Category.id_comp, Category.assoc, hi, b.square]
end OAI.NumberTheory.Langlands.LatticeModifications.Studio.BeamLink
