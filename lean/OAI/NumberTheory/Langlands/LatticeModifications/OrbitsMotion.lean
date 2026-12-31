module

public import OAI.NumberTheory.Langlands.LatticeModifications.Frame
public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsLow
public import OAI.NumberTheory.Langlands.LatticeModifications.AtStd

/-! # Action on the standard atlas -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace uAtlas
open Orbits

variable [Finite E] (hu : Room w l u) (pos : 0 < u)

omit [Finite E] in
lemma arrow_link (g : jetPerf p k n E u A) (x : std p k σ w l A) :
    (isoJet.src ..).app ((jetPerf.arrow _ _ _ _ pos).app g) = x.val.1.base :=
  (jetPerf.src_arrow ..).trans (std_base x).symm

variable (p k σ w) in
/-- Action of a sufficiently rich group of changes of frame. -/
def actStd :
    Gr.Ac (jetPerf p k n E u) (std p k σ w l) where
  act g x := ofBase (move hu _ _ (arrow_link pos g x)) (jetPerf.tgt_arrow ..)
  one_act x := by
    apply std_ext
    simp only [ofBase, jetPerf.arrow_one, move_refl]
  mul_act g h x := by
    apply std_ext
    simp only [ofBase, jetPerf.arrow_mul]
    exact move_follow ..
  natural φ g x := by
    apply std_ext
    change (uAtlas ..).map φ (move hu _ _ (arrow_link pos g x)) = _
    simp only [map_move, ← Hom.naturality]; rfl

lemma val_actStd (g : jetPerf p k n E u A) (x : std p k σ w l A) :
    ((actStd _ _ _ _ hu pos).act g x).val.1 = move hu _ _ (arrow_link pos g x) :=
  Eq.refl _

lemma lowerStd_act {l' u' : ℕ∞} (hu' : Room w l' u') (hl : l' ≤ l) (hm : u' ≤ u) (pos' : 0 < u')
    (g : jetPerf p k n E u A) (x : std p k σ w l A) :
    (lowerStd hl).app ((actStd _ _ _ _ hu pos).act g x) =
      (actStd _ _ _ _ hu' pos').act ((jetPerf.lower hm).app g) ((lowerStd hl).app x) := by
  apply std_ext
  change (returnLeg.lower _ _ _ hl).app (move hu _ _ (arrow_link pos g x)) = _
  rw [val_actStd]
  simp only [← jetPerf.lower_arrow pos' hm]
  exact lower_move ..


end uAtlas
end OAI.NumberTheory.Langlands.LatticeModifications
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace uAtlas
open Orbits

variable [Finite E] (hu : Room w l u) (pos : 0 < u)

lemma neighbors_eq_range (x : std p k σ w l A) :
    neighbors hu x = Set.range (fun g => (actStd _ _ _ _ hu pos).act g x) := by
  ext y
  constructor
  · rintro ⟨j,e,m⟩
    have t : (isoJet.tgt ..).app j = latSpace.std p n E A := by
      rw [← base_move hu j x.val.1 e, m, std_base]
    obtain ⟨g,rfl⟩ := jetPerf.arrow_surj pos (e.trans (std_base x)) t
    exact ⟨g, std_ext m⟩
  · rintro ⟨g,rfl⟩
    exact ⟨_,arrow_link pos g x,rfl⟩


lemma neighbors_eq_top [PerfectRing A p] (pos : 0 < u) (x : std p k σ w l A) :
    neighbors hu x = neighbors (show Room w l ⊤ from le_top) x := by
  let h : Room w l ⊤ := le_top
  have hp : 0 < (⊤ : ℕ∞) := by simp
  rw [neighbors_eq_range hu pos, neighbors_eq_range h hp]
  have e (y : std p k σ w l A) : (lowerStd le_rfl).app y = y := by
    apply std_ext
    change (returnLeg.lower _ _ _ le_rfl).app y.val.1 = _
    rw [returnLeg.lower_refl]; rfl
  ext y
  constructor
  · rintro ⟨g,rfl⟩
    obtain ⟨g,rfl⟩ := jetPerf.trunc_surj pos g
    exact ⟨jetPerf.trunc ⊤ g, by
      simpa [e, jetPerf.lower_trunc] using
        lowerStd_act h hp hu le_rfl le_top pos (jetPerf.trunc ⊤ g) x⟩
  · rintro ⟨g,rfl⟩
    exact ⟨(jetPerf.lower le_top).app g, by
      simpa [e] using
        (lowerStd_act h hp hu le_rfl le_top pos g x).symm⟩

end uAtlas
end OAI.NumberTheory.Langlands.LatticeModifications
