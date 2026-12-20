module
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx

/-!
# Local two-cut test in arbitrary windows
-/

@[expose] public section
noncomputable section

open Filter OAI.NumberTheory.HeckeWeil.AR

namespace OAI.NumberTheory.ShaFiniteness
open Stage Stage.Obj Tower


namespace Tower
variable {H : Stage} {M : H.Motion} {T S : Tower M}

/-- A grading test along a map of towers. U,V are declared global
stop and pass reductions. -/
structure Challenge (f : T ⟶ₜ S) where
  X : T.Sub
  Y : S.Sub
  U : T.Sub
  V : S.Sub
  left : U ≤ X
  right : Y ≤ V
  stop : f.Carries U Y
  pass : f.Carries X V
  balance : X.rank + Y.rank = U.rank + V.rank

namespace Challenge

structure Endpt (f : T ⟶ₜ S) where
  src : T.Lat
  dst : S.Lat
  sends : f.Sends src dst

variable {f : T ⟶ₜ S} (C : Challenge f) (a b : Endpt f)

namespace Endpt

instance : Preorder (Endpt f) := .lift (fun a => (a.src,a.dst))

def down (t : ℝ) : Endpt f := ⟨_,_,a.sends.down t⟩

def map : a.src.window b.src ⟶ₒ a.dst.window b.dst :=
  f.win a.sends b.sends

theorem map_le {U V} (h : f.Carries U V) :
    (a.map b).map (U.cut a.src b.src) ≤ V.cut a.dst b.dst := by
  apply Obj.Hom.map_le.mpr
  intro _ hz
  obtain ⟨x,hx,rfl⟩ := Tower.Sub.mem_cut.mp hz
  rw [map, Hom.win_cls]
  exact Tower.Sub.mem_cut.mpr ⟨_,h hx,rfl⟩

theorem trim_map {a b a' b' : Endpt f} (h : a ≤ a') (k : b ≤ b') :
    (Lat.trim h.2 k.2).comp (a.map b) = (a'.map b').comp (Lat.trim h.1 k.1) := by
  apply Obj.Hom.ext
  intro z
  obtain ⟨x,rfl⟩ := a.src.cls_surj b.src z
  simp [map]

end Endpt

def stopCut :=
  C.X.cut a.src b.src ⊓ (a.map b).comap (C.Y.cut a.dst b.dst)

def passCut :=
  (a.map b).map (C.X.cut a.src b.src) ⊔ C.Y.cut a.dst b.dst

theorem le_stopCut : C.U.cut a.src b.src ≤ C.stopCut a b :=
  le_inf (Tower.Sub.cut_mono C.left ..)
    (((a.map b).gc _ _).mp (a.map_le b C.stop))

theorem passCut_le : C.passCut a b ≤ C.V.cut a.dst b.dst :=
  sup_le (a.map_le b C.pass) (Tower.Sub.cut_mono C.right ..)

def loss : ℝ :=
  len (C.V.cut a.dst b.dst) - len (C.passCut a b)

def excess : ℝ :=
  len (C.stopCut a b) - len (C.U.cut a.src b.src)

theorem loss_nonneg : 0 ≤ C.loss a b :=
  sub_nonneg.mpr (len_mono (C.passCut_le a b))

/-- Shortening on right can only decrease the loss, by projection. -/
theorem loss_le {b b' : Endpt f} (h : b ≤ b') :
    C.loss a b' ≤ C.loss a b := by
  have e : (Lat.trim (le_refl a.dst) h.2).map (C.passCut a b) = C.passCut a b' := by
    rw [passCut, passCut, Obj.Hom.map_sup, ← Obj.Hom.comp_map,
      Endpt.trim_map (le_refl a) h, Obj.Hom.comp_map]
    exact congrArg₂ (· ⊔ ·) (congrArg _ (C.X.rigid.cut_right h.1)) (C.Y.rigid.cut_right h.2)
  have e' : (Lat.trim (le_refl a.dst) h.2).map (C.V.cut a.dst b.dst) =
      C.V.cut a.dst b'.dst :=
    C.V.rigid.cut_right h.2
  rw [loss, loss, ← gap_of_ge (C.passCut_le _ _), ← gap_of_ge (C.passCut_le _ _),
    ← e, ← e']
  exact Obj.Hom.gap_map_le_map ..

/-- Shortening on left can only decrease the excess, by intersection. -/
theorem excess_le {a a' b : Endpt f} (k : b ≤ a) (h : a ≤ a') :
    C.excess a b ≤ C.excess a' b := by
  have e : (Lat.trim h.1 (le_refl b.src)).comap (C.stopCut a' b) = C.stopCut a b := by
    rw [stopCut, stopCut, Obj.Hom.comap_inf, ← Obj.Hom.comp_comap,
      ← Endpt.trim_map h (le_refl b), Obj.Hom.comp_comap]
    exact congrArg₂ (· ⊓ ·) (C.X.rigid.cut_left k.1 h.1)
      (congrArg _ (C.Y.rigid.cut_left k.2 h.2))
  have e' : (Lat.trim h.1 (le_refl b.src)).comap (C.U.cut a'.src b.src) =
      C.U.cut a.src b.src :=
    C.U.rigid.cut_left k.1 h.1
  rw [excess, excess, ← gap_of_ge (C.le_stopCut _ _), ← gap_of_ge (C.le_stopCut _ _),
    ← e, ← e']
  exact Obj.Hom.gap_comap_le_comap ..

def charge : ℝ :=
  C.X.idx a.src b.src + C.Y.idx a.dst b.dst -
    C.U.idx a.src b.src - C.V.idx a.dst b.dst

theorem charge_add (c) : C.charge a b + C.charge b c = C.charge a c := by
  unfold charge
  rw [← C.X.idx_add a.src b.src c.src, ← C.Y.idx_add a.dst b.dst c.dst,
    ← C.U.idx_add a.src b.src c.src, ← C.V.idx_add a.dst b.dst c.dst]
  ring

theorem charge_down (d) : C.charge a (a.down d) = 0 := by
  simp only [charge, Endpt.down, Tower.Sub.idx_down]
  rw [← add_mul, C.balance]
  ring

theorem excess_eq (m : M.unit = 1) {a b : Endpt f} (h : b ≤ a) :
    C.excess a b = C.loss a b + C.charge a b := by
  obtain ⟨h₁,h₂⟩ : b.src ≤ a.src ∧ b.dst ≤ a.dst := h
  simp only [excess, loss, stopCut, passCut, charge,
    Tower.Sub.idx_of_le _ h₁, Tower.Sub.idx_of_le _ h₂, m, div_one]
  linarith [(a.map b).len_grade (C.X.cut a.src b.src) (C.Y.cut a.dst b.dst)]

end Challenge
end Tower

end OAI.NumberTheory.ShaFiniteness
