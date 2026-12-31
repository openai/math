module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Balance
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Cuts.HeartGeneration
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.DG.DMap.DMapExact

/-!
# Housekeeping for inns
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

lemma heart_bound {C D : TriCat.{0}} {Q : Price C} {P : Price D}
    {F : C ⥤ D} (exact : TriCat.Exact F) {p m : ℝ}
    (b : ∀ v, Q.Ioc p (p+1) v → P.mass (F.obj v) ≤ m * Q.mass v) (v) :
    P.mass (F.obj v) ≤ m * Q.mass v := by
  refine Q.heart_induction (R := fun w => P.mass (F.obj w) ≤ m * Q.mass w)
    p (fun w => b w.val w.property) ?_ ?_ v
  · intro X Y s
    rw [P.mass_susp (s.map exact), Q.mass_susp s]
  · intro q A X B t a c
    rw [Q.mass_split t, mul_add]
    exact (P.mass_triangle (t.ext.map exact)).trans (add_le_add a c)

lemma Inn.Gives.of_heart
    {r : Schedule} {n} {Y : Inn} (tp : Y.TruePrice)
    {X : RatSlot} {F : X.Coef ⥤ Y.slot.Act}
    (exact : TriCat.Exact F) {p m : ℝ} (hm : 1 ≤ m)
    (b : ∀ v, X.Q.Ioc p (p+1) v → (Y.slot.P I).mass (F.obj v) ≤ m * X.Q.mass v)
    (h : ∀ v, X.Q.Ioc p (p+1) v →
      Y.stand r n (Y.enter.obj (F.obj v)) (m * X.Q.mass v)) :
    Y.Gives r n F := by
  refine ⟨m, hm, fun v => ⟨heart_bound exact b _, ?_⟩⟩
  intro z η e g f t


  rw [← mul_assoc]
  exact heart_bound (P := g.Q) (p := p)
    ((exact.comp (tp z).exact).comp g.G.exact)
    (fun w hw => by rw [mul_assoc]; exact h w hw e g f t) v

lemma Inn.Gives.of_home
    {r : Schedule} {n} {Y : Inn} (tp : Y.TruePrice)
    {X : RatSlot} {F : X.Coef ⥤ Y.slot.Act}
    (exact : TriCat.Exact F) {p m : ℝ} (hm : 1 ≤ m)
    (b : ∀ v, X.Q.Ioc p (p+1) v → (Y.slot.P I).mass (F.obj v) ≤ m * X.Q.mass v)
    (h : ∀ v, X.Q.Ioc p (p+1) v → ∃ w ∈ Y.home (r.G.label n),
      Nonempty (Y.enter.obj (F.obj v) ≅ w)) :
    Y.Gives r n F := by
  refine .of_heart tp exact hm b ?_
  intro v hv
  obtain ⟨w,u,⟨i⟩⟩ := h v hv
  refine Stand.expand_mono (Stand.expanded ⟨u,rfl⟩) i.symm ?_
  rw [← (Y.dial.price I).mass_iso i, (tp I).mass]
  exact b v hv


variable {X Y : Dial} {h : Set X.C.Obj} {j : Set Y.C.Obj}
  {φ : X.C ⟶ Y.C} {s : ℝ}

/-- Display brings homes to homes. -/
def Welcomes (φ : X.C ⟶ Y.C) (h : Set X.C.Obj) (j : Set Y.C.Obj) : Prop :=
  ∀ v ∈ h, ∃ w ∈ j, Nonempty (φ.obj v ≅ w)

lemma Welcomes.sends
    (p : Welcomes φ h j)
    (d : X.Shows Y φ s) : (Homes h).Sends (Homes j) φ s := by
  rintro v _ ⟨hv,rfl⟩
  obtain ⟨w,hw,⟨i⟩⟩ := p v hv
  exact ⟨w, ⟨i⟩, hw, by rw [← (d I).mass, (Y.price I).mass_iso i]⟩

lemma Inn.widen {r : Schedule} {X Y : Inn} {n k e h v}
    (track : OnTrack r.G (X.port r n) n k e h v)
    {φ : X.dial.C ⟶ Y.dial.C} (d : X.dial.Shows Y.dial φ 1)
    (welcome : Welcomes φ (X.home (r.G.label n)) (Y.home (r.G.label n)))
    {f : X.slot.Act ⥤ Y.slot.Act}
    (disp : ∀ w, (X.slot.P w).Display (Y.slot.P w) f)
    (agree : ∀ a, Nonempty (φ.obj (X.enter.obj a) ≅ Y.enter.obj (f.obj a))) :
    OnTrack r.G (Y.port r n) n k e h (f.obj v) :=
  Berth.widen track d (Stand.Sends.expand (welcome.sends d) d) disp agree

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
