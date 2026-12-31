module

public import OAI.NumberTheory.Langlands.Over
public import OAI.NumberTheory.Langlands.AmplificationAndReversal
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.MeasureTheory.Langlands.LocallyCompactPolish
import OAI.NumberTheory.Langlands.WireSys.Estimates

/-!
# Propagating all-splitting along amplification-dense functors
-/

public section
namespace OAI.NumberTheory.Langlands.Meter
open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {G : Type*} [MeasurableSpace G]
  {X X' Y Y' Z Z' : C}

theorem iso_iso_of_square (m : S.Label X G)
    {e : IsoA X Y} {f : IsoA Y Z} {g : IsoA X Y'} {h : IsoA Y' Z}
    (he : e.hom ≫ₐ f.hom = g.hom ≫ₐ h.hom) :
    (m.iso e).iso f = (m.iso g).iso h := by
  refine Meter.ext fun D _ ↦ ?_
  change S.map _ (S.map _ (m.cell D)) = S.map _ (S.map _ (m.cell D))
  rw [← S.map_seq, he, S.map_seq]

variable (e : IsoA X X') (f : IsoA Y Y') (g : IsoA Z Z')

theorem iso_tensor_cyl12 (m : S.Label (X ⊗ₒ Y) G) :
    (m.cyl12 Z).iso (e.tensor (f.tensor g)) = (m.iso (e.tensor f)).cyl12 Z' := by
  rw [cyl12_eq, cyl12_eq, ← iso_tensor_cyl _ g]
  exact iso_iso_of_square _ (tAssoc_nat ..).symm


theorem iso_tensor_cyl13 (m : S.Label (X ⊗ₒ Z) G) :
    (m.cyl13 Y).iso (e.tensor (f.tensor g)) = (m.iso (e.tensor g)).cyl13 Y' := by
  rw [cyl13_eq, cyl13_eq, ← iso_tensor_cyl12 _ _ f]
  apply iso_iso_of_square
  change aid X ⊗ₐ _ ≫ₐ e.hom ⊗ₐ (f.hom ⊗ₐ g.hom) =
    e.hom ⊗ₐ (g.hom ⊗ₐ f.hom) ≫ₐ aid X' ⊗ₐ _
  rw [← tMap_seq, ← tMap_seq, tBraid_nat]
  simp

end OAI.NumberTheory.Langlands.Meter

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac
open Meter

universe u
variable {C D : Ac.{u}} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D}
  {X Y : C} {F : TFun C D} {G : Type*} [MeasurableSpace G]

section
variable [Group G] [MeasurableMul₂ G]

theorem IsCocycle.iso {p : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X p) (e : IsoA X Y) :
    S.IsCocycle Y (p.iso (e.tensor e)) := by
  refine ⟨(S.mass_iso e) ▸ h.pos, ?_⟩
  rw [Triangle, ← iso_tensor_cyl12 _ _ e, ← iso_tensor_lcyl e, ← iso_tensor_cyl13 _ e]
  exact HasMul.push h.triangle _


theorem EmbOver.pairLabel_isCocycle [S.Complete] [StandardBorelSpace G]
    (f : S.EmbOver F T) {p : S.Label (X ⊗ₒ X) G} :
    T.IsCocycle (F X) (f.pairLabel p) ↔ S.IsCocycle X p := by
  refine ⟨fun h ↦ ⟨by rw [f.mass_eq]; exact h.pos, ?_⟩, IsCocycle.over _⟩
  refine HasMul.of_push (f := f.triple X X X) ?_ (by simp)
  rw [push_cyl12, push_cyl13, push_lcyl_triple]
  exact h.triangle

end

theorem EmbOver.surjective_pairLabel (f : S.EmbOver F T)
    (hf : Function.Surjective (fun p : S.pred (X ⊗ₒ Y) ↦ f p)) :
    Function.Surjective (f.pairLabel (G := G) (X := X) (Y := Y)) := by
  have hp : Function.Surjective (f.pair X Y) := by
    intro y
    obtain ⟨x,hx⟩ := hf (T.map (F.mul X Y).hom y)
    refine ⟨x, ?_⟩
    change T.map (F.mul X Y).inv (f x) = y
    change f x = _ at hx
    rw [hx, T.map_inv_hom]
  intro m
  exact Meter.exists_push (by simp) (fun _ _ ↦ hp _)

attribute [local instance 90] polishSpace_of_lc

/-- If all wires up to amplification come from a full subtheory with all-splitting,
all cocycles split. -/
theorem allSplit_of_pull [T.Attained] [T.Independent] (F : TFun C D)
    (hF : ∀ Y : D, 0 < T.mass Y → ∃ Z X, 0 < T.mass Z ∧ Nonempty (IsoA (Y ⊗ₒ Z) (F X)))
    (h : (T.pull F).AllSplit) : T.AllSplit := by
  intro G _ _ _ _ _ Y p hp
  obtain ⟨Z,X,hZ,⟨e⟩⟩ := hF Y hp.pos
  have hpos : 0 < T.mass (Y ⊗ₒ Z) := by rw [mass_tensor]; exact mul_pos hp.pos hZ
  let l := Ctx.Emb.inl (.leaf Y) (.leaf Z)
  let q : T.Label (F X ⊗ₒ F X) G := (p.place (l.pair l) id).iso (e.tensor e)
  have hq : T.IsCocycle (F X) q := (hp.place id l hpos).iso e
  refine (hp.canSplit_place id l hpos).mp ((canSplit_iso e _).mp ?_)
  obtain ⟨r,hr⟩ := (T.pullEmb F).surjective_pairLabel (fun x ↦ ⟨x,rfl⟩) q
  change T.CanSplit (F X) q
  rw [← hr] at hq ⊢
  exact ((T.pullEmb F).canSplit_iff (fun x ↦ ⟨x,rfl⟩)).mpr
    (h G _ r ((T.pullEmb F).pairLabel_isCocycle.mp hq))

end OAI.NumberTheory.Langlands.WireSys
