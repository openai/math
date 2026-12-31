module

public import OAI.NumberTheory.Langlands.LatticeModifications.SlotLevel.Sight
public import OAI.NumberTheory.Langlands.LatticeModifications.TransferPD
public import OAI.NumberTheory.Langlands.AG.GD.Action.Span.Ferry

/-!
# Ferrying across a transfer
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Transfer

open Set _root_.CategoryTheory AG Space SlotLevel Wall.Mint

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E} {u v w : List (Step n E)} {L : SlotLevel v} {H : SlotLevel w}
  {b : uAtlas p k σ w H.l ⟶ uAtlas p k σ v L.l}
  {F : GD.Map (H.world p k σ) (L.world p k σ) b}
  {r : Transfer L H F}

variable [ChowBM k] [Biv (Space k)] [TrayAPI p k n E]

def ferryMap (h : r.span.Valid) : H.canvas p k σ ⟶ L.canvas p k σ :=
  (r.span.exists_unit h (L.wrap ..) (H.wrap ..)).choose

lemma ferries (h : r.span.Valid) : r.span.Ferries some (ferryMap h) :=
  (r.span.exists_unit h (L.wrap ..) (H.wrap ..)).choose_spec.1

def ferry (h : r.span.Valid) : Node.Map (H.plate p k σ) (L.plate p k σ) where
  f := ferryMap h
  map := (ferries h).equivariant.map
  sub := (ferries h).sub

lemma ferry_arr (h : r.span.Valid) :
    (ferry h).map.arr ≫ (L.tray p k σ Unit).map.arr =
      (H.tray p k σ Unit).map.arr ≫ F.arr :=
  rfl

lemma ferry_sight {A : CommAlgCat.{0} k} {I : Type} (hA : IsField A)
    {x : I → L.page p k σ A} {y : I → H.page p k σ A} (ha : ∀ i, r.Aligned (x i) (y i))
    (h : r.span.Valid) (d : H.canvas p k σ A) :
    Sight ((ferry h).f.app d) d x y := by
  refine ⟨fun a b => ∃ z, r.lo.app z = a ∧ r.hi.app z = b, fun a i => ?_, fun a => ?_⟩
  · refine (r.aligned_iff (ha i) a).trans ?_
    exact ⟨fun ⟨z,e,g⟩ => ⟨_,⟨z,e,rfl⟩,g⟩,by rintro ⟨_,⟨z,e,rfl⟩,g⟩; exact ⟨z,e,g⟩⟩
  · refine ((ferries h).picked hA d a ()).trans ?_
    exact ⟨fun ⟨z,(),g,e,_⟩ => ⟨_,⟨z,e,rfl⟩,g⟩,
      by rintro ⟨_,⟨z,e,rfl⟩,g⟩; exact ⟨z,(),g,e,rfl⟩⟩

variable [Orientation k] [MarkerOrientation p k n E] [JetOrientation p k n E]
  [ChainOrientation p k n E]

variable (p k n E) in
class Courier : Prop where
  petal {σ : E ≃ E} {v w : List (Step n E)} {L : SlotLevel v} {H : SlotLevel w} {b : _}
    {F : GD.Map (H.world p k σ) (L.world p k σ) b}
    {r : Transfer L H F} {c} (h : r.Comparison c) (x) :
    (ferry h.valid).pull (L.petal p k σ x) =
      c • H.petal p k σ (x.post r.put rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch.Transfer
