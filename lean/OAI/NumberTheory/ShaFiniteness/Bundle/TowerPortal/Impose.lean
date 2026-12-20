module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Impose
public import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Defs
import OAI.NumberTheory.ShaFiniteness.Bundle.TowerPortal.Bound
import OAI.NumberTheory.ShaFiniteness.Bundle.StagePortal.Basic

/-!
# Transferring intersections with preimages
-/

@[expose] public section

noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness

open Stage Tower

namespace Tower.Lat
variable {C : Stage} {M : C.Motion} {X : Tower M} {Y : Tower M}
variable {L A : X.Lat} {B K : Y.Lat} {f : X ⟶ₜ Y}

private theorem eq_impose_iff (le : A ≤ L) (p : f.Sends L B) (q : f.Sends A K) :
    A = L.impose f K ↔ Function.Injective (f.peek L A B K) := by
  constructor
  · rintro rfl
    apply (injective_iff_map_eq_zero _).mpr
    intro x
    obtain ⟨x,rfl⟩ := (L.cls_surj _ x)
    rw [Tower.Hom.peek_cls p q, cls_eq_zero, cls_eq_zero, mem_impose]
    exact fun h => ⟨x.prop,h⟩
  · intro h
    ext x
    rw [mem_impose]
    refine ⟨fun hx => ⟨le hx,q hx⟩, fun ⟨hx,hf⟩ => (L.cls_eq_zero A ⟨x,hx⟩).mp (h ?_)⟩
    rw [map_zero,Tower.Hom.peek_cls p q,cls_eq_zero]
    exact hf

variable {ι : Type*}

private theorem imp_empty (L : X.Lat) (f : ι → X ⟶ₜ Y) (K : Y.Lat) :
    L.imposeSet ∅ f K = L := by
  ext; simp

private theorem imp_insert [DecidableEq ι] (a : ι) (s : Finset ι)
    (L : X.Lat) (f : ι → X ⟶ₜ Y) (K : Y.Lat) :
    L.imposeSet (insert a s) f K = (L.imposeSet s f K).impose (f a) K := by
  ext
  simp only [mem_impose, mem_imposeSet, Finset.forall_mem_insert]
  tauto

end Tower.Lat

namespace StagePortal.Swing.TLink

variable {I : Type} {s : ScoreScale I} {C : I → Stage} {D : Stage}
variable {P : StagePortal s C D} {M : ∀ i, (C i).Motion} {N : D.Motion}
variable {S : P.Swing M N} [D.Strict]
variable {X Y : TowerFam M} {x y : Tower N}
variable {l : S.TLink X x} {m : S.TLink Y y}
variable {L : X.Lats} {K : Y.Lats} {L' : x.Lat} {K' : y.Lat}

theorem Join.impose (h : l.Join L L') (k : m.Join K K')
    {f : X.Arrow Y} {f' : x ⟶ₜ y} (p : l.Maps m f f') :
    l.Join (fun i => (L i).impose (f i) (K i)) (L'.impose f' K') := by
  let A : X.Lats := fun i => (L i).impose (f i) (K i)
  obtain ⟨a,hf,ha⟩ :=
    ((p.bounded.sends h.bound k.bound).and (eventually_le_atBot 0)).exists
  have hl (i) : A i ≤ L i := fun _ hx => hx.1
  have hs (i) : (f i).Sends (A i) (K i) := fun _ hx => hx.2
  have bd : l.Bound A := by
    refine ((h.down (-a)).bound.between h.bound ?_ (.of_forall hl))
    filter_upwards [hf] with i hi
    have hh := hi.down (-a)
    simp only [Lat.down_down, add_neg_cancel, Lat.down_zero] at hh
    have hd : (L i).down (-a) ≤ L i := by
      simpa using (L i).down_anti (neg_nonneg.mpr ha)
    exact fun _ hx => ⟨hd hx,hh hx⟩
  have e := bd.join
  refine join_iff.mpr ⟨bd,(Lat.eq_impose_iff (e.le h (.of_forall hl))
    (p.sends h (k.down a) hf) (p.sends e k (.of_forall hs))).mpr ?_⟩
  rw [← p.peek h e (k.down a) k hf (.of_forall hs)]
  apply Link.injective'
  filter_upwards [hf] with i hi
  exact (Lat.eq_impose_iff (hl i) hi (hs i)).mp rfl

theorem Join.imposeSet (h : l.Join L L') (k : m.Join K K')
    {ι : Type*} {t : Finset ι}
    {f : ∀ i, ι → X i ⟶ₜ Y i} {f' : ι → x ⟶ₜ y}
    (p : ∀ a ∈ t, l.Maps m (fun i => f i a) (f' a)) :
    l.Join (fun i => (L i).imposeSet t (f i) (K i)) (L'.imposeSet t f' K') := by
  classical
  induction t using Finset.induction_on
  · simp only [Lat.imp_empty]; exact h
  · rename_i a t _ ih
    rw [Finset.forall_mem_insert] at p
    simp only [Lat.imp_insert]
    exact (ih p.2).impose k p.1

end StagePortal.Swing.TLink

end OAI.NumberTheory.ShaFiniteness
