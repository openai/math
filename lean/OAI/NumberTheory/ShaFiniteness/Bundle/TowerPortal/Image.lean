module
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Impose
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Join
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Transferring sums with images
-/

public section

open Filter

namespace OAI.NumberTheory.ShaFiniteness
open Stage Tower

namespace Tower.Lat
variable {C : Stage} {M : C.Motion} {X : Tower M} {Y : Tower M}
variable {L A : X.Lat} {B K : Y.Lat} {f : X ⟶ₜ Y}

theorem image_sup_iff (le : K ≤ B) (p : f.Sends L B) (q : f.Sends A K) :
    B.sg = L.sg.map f.toAdd ⊔ K.sg ↔ Function.Surjective (f.peek L A B K) := by
  constructor
  · intro h y
    obtain ⟨y, rfl⟩ := B.cls_surj K y
    have hy : (y : Y) ∈ L.sg.map f.toAdd ⊔ K.sg := h ▸ y.property
    obtain ⟨_, ⟨x, hx, rfl⟩, v, hv, e⟩ := AddSubgroup.mem_sup.mp hy
    refine ⟨L.cls A ⟨x, hx⟩, ?_⟩
    rw [Tower.Hom.peek_cls p q, eq_comm, cls_eq_cls]
    change y.val - f x ∈ K
    rw [← e]
    simpa using hv
  · intro h
    refine le_antisymm ?_ (sup_le (AddSubgroup.map_le_iff_le_comap.mpr p) le)
    intro y hy
    obtain ⟨x, e⟩ := h (B.cls K ⟨y, hy⟩)
    obtain ⟨x, rfl⟩ := L.cls_surj A x
    rw [Tower.Hom.peek_cls p q, eq_comm, cls_eq_cls] at e

    exact AddSubgroup.mem_sup.mpr ⟨f x, ⟨_, x.property, rfl⟩, _, e, add_sub_cancel ..⟩

end Tower.Lat

namespace StagePortal.Swing.TLink

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N} [D.Strict]
variable {X Y : TowerFam M} {x y : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y}
variable {L : X.Lats} {B K : Y.Lats} {L' : x.Lat} {B' K' : y.Lat}

theorem Maps.image_sup {f : X.Arrow Y} {f' : x ⟶ₜ y} (p : l.Maps m f f')
    (h : l.Join L L') (k : m.Join K K') (b : m.Join B B')
    (src : ∀ᶠ i in s.filter, (B i).sg = (L i).sg.map (f i).toAdd ⊔ (K i).sg) :
    B'.sg = L'.sg.map f'.toAdd ⊔ K'.sg := by
  have le : ∀ᶠ i in s.filter, K i ≤ B i := src.mono fun i e =>
    show _ ≤ (B i).sg by
      rw [e]; exact le_sup_right
  have send : ∀ᶠ i in s.filter, (f i).Sends (L i) (B i) := src.mono fun i e _ hx =>
    show _ ∈ (B i).sg by
      rw [e]
      exact AddSubgroup.mem_sup_left ⟨_, hx, rfl⟩
  have q (i) : (f i).Sends ((L i).impose (f i) (K i)) (K i) := fun _ hv => hv.2
  refine (Lat.image_sup_iff (k.le b le) (p.sends h b send)
    (p.sends (h.impose k p) k (.of_forall q))).mpr ?_
  rw [← p.peek h (h.impose k p) b k send (.of_forall q)]
  apply Link.surjective'
  filter_upwards [le, send, src] with i hi hfi he
  exact (Lat.image_sup_iff hi hfi (q i)).mp he

end OAI.NumberTheory.ShaFiniteness.StagePortal.Swing.TLink
