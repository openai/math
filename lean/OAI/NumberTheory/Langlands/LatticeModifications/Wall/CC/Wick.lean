module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Lake

/-!
# Patching units near roots
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}


open _root_.CategoryTheory AG Space

variable {X : Space R.k}

namespace Wick

variable (t : Parameter (GD.discrete X))

structure Oil where
  r {A} (x : X A) (h : IsUnit (t.val x)) : A
  map {A B} (φ : A ⟶ B) (x : X A) (hx hy) : φ (r x hx) = r (X.map φ x) hy
  unit {A} (x : X A) hx : IsUnit (r x hx)

variable {t} (u : Oil t)

open QC.Line

lemma extend [RowsAPI R.k] (c : Charted X) (n : NormalP X) (d : Dense t.sec.zeroSetᶜ)
    (bounded : ∀ x, t.RootPoint x → ∃ a : t.Touch,
      a.center = x ∧ u.r _ (Parameter.unit a.A rfl a.hx) ∈ Set.range a.A.ι) :
    ∃ s : (QC.unit X).Sec, ∀ {A} (x : X A) hx, s.eval x = u.r x hx := by
  let f {A} (x : X A) hx := (Frame.one x).scale (u.unit x hx).unit
  have v {A} (x : X A) hx : (f x hx).vec = u.r x hx :=
    (Frame.vec_scale ..).trans (mul_one (u.r x hx))
  let L : VLine t :=
    { line := .one _
      frame := f
      map := by
        rintro A B x _ φ rfl hx hy
        erw [v,v]
        exact u.map ..
      act := by rintro A _ _ _ ⟨rfl,rfl⟩ _ _; rfl }
  have h {A} (x : X A) hx : (L.frame x hx).vec = u.r x hx := v x hx
  obtain ⟨r,g⟩ := t.rows_exact c n d
  have test i : 0 ≤ (r.row i).val L.div := by
    have root := (g _).mpr ⟨i,rfl⟩
    obtain ⟨a,e,w,p⟩ := bounded _ root
    rw [← Parameter.Touch.eval_of,root.eval_unique c n d rfl e,Parameter.Touch.eval_of]
    change 0 ≤ VLine.height _ _ a.hx L
    erw [VLine.height_eq _ a.hx L (Frame.one _) rfl,h,Frame.one_map]
    change 0 ≤ a.A.val (u.r _ (Parameter.unit a.A rfl a.hx))
    rw [← p]
    exact a.A.val_nonneg (by rw [p]; exact (u.unit ..).ne_zero)
  obtain ⟨s,hs⟩ := VDiv.effective_div.mp (r.detect _ test)
  exact ⟨s, fun x hx => (hs x hx).trans (h x hx)⟩

end Wick
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
