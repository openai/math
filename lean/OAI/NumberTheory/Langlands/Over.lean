module

public import OAI.NumberTheory.Langlands.WireSys.Compact
public import OAI.NumberTheory.Langlands.WireSys.CocycleEmb
public import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor
import OAI.NumberTheory.Langlands.Meter.Pull
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.MeasureTheory.Langlands.LocallyCompactPolish

/-!
# Label cocycles after changing wires
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open MeasureTheory.Langlands
open scoped Ac

section

variable {C : Ac} {D : Ac} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D}
  {F : TFun C D} (f : S.EmbOver F T)
  {G : Type*} [MeasurableSpace G] {X Y Z : C}

namespace EmbOver

/-- Image label. -/
abbrev label (m : S.Label X G) : T.Label (F X) G := m.push (f.rankHom X)

/-- Image on paired wire. -/
abbrev pairLabel (m : S.Label (X ⊗ₒ Y) G) : T.Label (F X ⊗ₒ F Y) G := m.push (f.pair X Y)

theorem surjective_label (hf : Function.Surjective (fun p : S.pred X ↦ f p)) :
    Function.Surjective (f.label (G := G) (X := X)) :=
  fun _ ↦ Meter.exists_push (by simp) (fun _ _ ↦ hf _)

@[simp] theorem pairLabel_cyl (Y : C) (m : S.Label X G) :
    f.pairLabel (m.cyl Y) = (f.label m).cyl (F Y) :=
  Meter.ext (fun _ _ ↦ f.pair_cyl ..)

@[simp] theorem pairLabel_lcyl (X : C) (m : S.Label Y G) :
    f.pairLabel (m.lcyl X) = (f.label m).lcyl (F X) :=
  Meter.ext (fun _ _ ↦ f.pair_lcyl ..)

@[simp] theorem push_cyl12 (Z : C) (m : S.Label (X ⊗ₒ Y) G) :
    (m.cyl12 Z).push (f.triple X Y Z) = (f.pairLabel m).cyl12 (F Z) :=
  Meter.ext (fun _ _ ↦ f.triple_cyl12 ..)

@[simp] theorem push_cyl13 (Y : C) (m : S.Label (X ⊗ₒ Z) G) :
    (m.cyl13 Y).push (f.triple X Y Z) = (f.pairLabel m).cyl13 (F Y) :=
  Meter.ext (fun _ _ ↦ f.triple_cyl13 ..)

@[simp] theorem push_lcyl_triple (X : C) (m : S.Label (Y ⊗ₒ Z) G) :
    (m.lcyl X).push (f.triple X Y Z) = (f.pairLabel m).lcyl (F X) :=
  Meter.ext (fun _ _ ↦ f.triple_lcyl ..)

end EmbOver

variable [Group G] [MeasurableMul₂ G]

theorem Triangle.over {p q r} (h : S.Triangle X Y Z (G := G) p q r) :
    T.Triangle (F X) (F Y) (F Z) (f.pairLabel p) (f.pairLabel q) (f.pairLabel r) := by
  rw [Triangle, ← EmbOver.push_cyl12, ← EmbOver.push_lcyl_triple, ← EmbOver.push_cyl13]
  exact Meter.HasMul.push h _

theorem IsCocycle.over {p : S.Label (X ⊗ₒ X) G} (h : S.IsCocycle X p) :
    T.IsCocycle (F X) (f.pairLabel p) :=
  ⟨(f.mass_eq X) ▸ h.pos, h.triangle.over f⟩

variable [MeasurableInv G] [StandardBorelSpace G] [S.Complete] [S.Independent]

namespace EmbOver

@[simp] theorem pairLabel_cross (u : S.Label X G) (v : S.Label Y G) :
    f.pairLabel (u.cross v) = (f.label u).cross (f.label v) := by
  conv_rhs => rw [Meter.cross, ← pairLabel_cyl, ← pairLabel_lcyl]
  exact Meter.push_cross ..

@[simp] theorem pairLabel_edge (u : S.Label X G) :
    f.pairLabel u.edge = (f.label u).edge :=
  f.pairLabel_cross u u

@[simp] theorem splits {p : S.Label (X ⊗ₒ X) G} {u} :
    T.Splits (F X) (f.pairLabel p) (f.label u) ↔ S.Splits X p u := by
  rw [Splits, ← pairLabel_edge]
  exact (Meter.push_injective (by simp)).eq_iff

theorem canSplit_iff (hf : Function.Surjective (fun p : S.pred X ↦ f p))
    {p : S.Label (X ⊗ₒ X) G} :
    T.CanSplit (F X) (f.pairLabel p) ↔ S.CanSplit X p := by
  rw [CanSplit, (f.surjective_label hf).exists]
  simp only [splits, CanSplit]

end EmbOver
end

attribute [local instance 90] polishSpace_of_lc

universe v
variable {C D : Ac.{v}} [Tensor C] [Tensor D] {T : WireSys D}

theorem AllSplit.pull [T.Complete] [T.Independent]
    (ht : T.AllSplit) (F : TFun C D) : (T.pull F).AllSplit := by
  intro G _ _ _ _ _ X p hp
  exact ((T.pullEmb F).canSplit_iff (fun x ↦ ⟨x,rfl⟩)).mp
    (ht _ _ _ (hp.over _))

theorem AllSplit.transfer {S : WireSys D} [S.Complete] [S.Independent]
    (h : S.AllSplit) (f : S.Emb T) (hf : f.Surjective) : T.AllSplit := by
  intro G _ _ _ _ _ X p hp
  have hp' : f.range.HasLabel p := fun _ ↦ hf _
  obtain ⟨q,rfl⟩ := f.hasLabel_range.mp hp'
  obtain ⟨u,hu⟩ := h G _ _ (f.label_isCocycle.mp hp)
  exact ⟨_,hu.emb f⟩

end OAI.NumberTheory.Langlands.WireSys

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C}
  {X X' Y Y' : C} {G : Type*} [MeasurableSpace G]

namespace Meter

theorem iso_surjective (e : IsoA X Y) :
    Function.Surjective (fun m : S.Label X G ↦ m.iso e) :=
  fun m ↦ ⟨m.iso e.symm, Meter.ext (fun _ _ ↦ S.map_hom_inv e _)⟩

theorem iso_tensor_cyl (e : IsoA X X') (f : IsoA Y Y') (m : S.Label X G) :
    (m.cyl Y).iso (e.tensor f) = (m.iso e).cyl Y' :=
  Meter.ext (fun _ _ ↦ S.ten.map_cyl _ f _)

theorem iso_tensor_lcyl (e : IsoA X X') (f : IsoA Y Y') (m : S.Label Y G) :
    (m.lcyl X).iso (e.tensor f) = (m.iso f).lcyl X' :=
  Meter.ext (fun _ _ ↦ S.ten.map_lcyl e _ _)

end Meter

variable [S.Complete] [S.Independent]
  [Group G] [MeasurableMul₂ G] [MeasurableInv G] [StandardBorelSpace G]

theorem Meter.iso_cross (e : IsoA X X') (f : IsoA Y Y') (m : S.Label X G) (n : S.Label Y G) :
    (m.cross n).iso (e.tensor f) = (m.iso e).cross (n.iso f) := by
  conv_rhs => rw [Meter.cross, ← iso_tensor_cyl _ f, ← iso_tensor_lcyl e]
  exact push_cross ..

theorem WireSys.canSplit_iso (e : IsoA X X') (p : S.Label (X ⊗ₒ X) G) :
    S.CanSplit X' (p.iso (e.tensor e)) ↔ S.CanSplit X p := by
  rw [CanSplit, (Meter.iso_surjective e).exists]
  refine exists_congr (fun u ↦ ?_)
  rw [Splits, Meter.edge, ← Meter.iso_cross]
  exact (Meter.push_injective (by simp)).eq_iff

theorem WireSys.canSplit_of_pull
    (F : TFun C C) (f : S.Emb (S.pull F)) (p : S.Label (X ⊗ₒ X) G)
    (e : IsoA X (F X))
    (hf : ∀ D, (S.pullEmb F).pair X X (f (p.cell D)) =
      S.map (e.tensor e).hom (p.cell D))
    (hs : (S.pull F).CanSplit X (f.label p)) : S.CanSplit X p := by
  have he : (S.pullEmb F).pairLabel (f.label p) = p.iso (e.tensor e) :=
    Meter.ext fun D _ ↦ hf D
  rw [← canSplit_iso e, ← he, (S.pullEmb F).canSplit_iff (fun _ ↦ ⟨_,rfl⟩)]
  exact hs

end OAI.NumberTheory.Langlands
