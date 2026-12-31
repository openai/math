module

public import OAI.NumberTheory.Langlands.Porthole.PullControl
public import OAI.NumberTheory.Langlands.Stock.Tandem
import OAI.NumberTheory.Langlands.AcReassociation

/-!
Changing wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Stock

open scoped Ac

variable {K : Ac} [Tensor K] {S : Store} (W : Stock K S)
  {L : Ac} [Tensor L] (T : TFun L K)

@[instance_reducible]
def pull : Stock L S where
  C := W.C
  F := T.toAF.seq W.F
  port := W.port.pull T
  ctrl := W.port.pullControl T W.ctrl

theorem pull_rank (X : L) : (W.pull T).rank X = W.rank (T X) := rfl

theorem sound_pull [W.Sound]
    (avail : ∀ r : ℝ, 0 ≤ r → ∃ X, W.rank (T X) = r) : (W.pull T).Sound where
  unit := Sound.unit (W := W)
  avail := avail
  rich := Sound.rich (W := W)
  split := Sound.split (W := W)

variable {X X' Y Y' : L} (f : W.arr (T X) (T X'))

theorem pull_move (m) : (W.pull T).stored.move m f = W.stored.move m f :=
  W.port.pullControl_move T W.ctrl m f

theorem pull_wr (Y) :
    W.A.wr f (T Y) ≫ₐ W.F.map (T.mul X' Y).hom =
    W.F.map (T.mul X Y).hom ≫ₐ (W.pull T).A.wr f Y :=
  W.port.pull_wr T f Y

theorem pull_wl (Y) :
    W.A.wl (T Y) f ≫ₐ W.F.map (T.mul Y X').hom =
    W.F.map (T.mul Y X).hom ≫ₐ (W.pull T).A.wl Y f :=
  W.port.pullControl_wl T Y f

theorem pull_join (g : W.arr (T Y) (T Y')) (p) :
    W.join p f g ≫ₐ W.F.map (T.mul X' Y').hom =
    W.F.map (T.mul X Y).hom ≫ₐ (W.pull T).join p f g := by
  unfold join Active.map
  rw [W.pull_move,W.pull_move,Mor.seq_assoc,W.pull_wl,raₐ% W.pull_wr]

/-- Transport on wired objects. Fully faithful. -/
@[instance_reducible] def fromPull : AF (W.pull T).wired W.wired where
  obj X := W.on (T ((W.pull T).off X))
  map f := f
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

theorem fromPull_full : (W.fromPull T).Full := fun _ _ f => ⟨f,rfl⟩
theorem fromPull_faithful : (W.fromPull T).Faithful := fun _ _ _ _ h => h

theorem fromPull_equiv [(W.pull T).Sound] : (W.fromPull T).IsEquiv := by
  refine ⟨W.fromPull_full T,W.fromPull_faithful T,fun Y => ?_⟩
  obtain ⟨X,⟨e⟩⟩ := (W.pull T).essSurj (W.realize Y)
  exact ⟨(W.pull T).on X, ⟨W.F.imageIso e⟩⟩

theorem fromPull_scales [W.Sound] [(W.pull T).Sound] : (W.fromPull T).Scales 1 :=
  AF.scales_one_iff.mpr ⟨(W.pull T).exact_wired _, fun _ => rfl⟩

end OAI.NumberTheory.Langlands.Stock
