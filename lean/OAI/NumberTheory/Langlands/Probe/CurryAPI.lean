module

public import OAI.NumberTheory.Langlands.Probe.AxisSum.Sum
public import OAI.NumberTheory.Langlands.Probe.Relabel
public import OAI.NumberTheory.Langlands.Probe.Shape

/-!
# Splitting axes and the currying theorem (seam)
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open _root_.CategoryTheory DG CategoryTheory.Functor

variable {ι κ G : Type}
  [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  (d : ι → ℕ) (e : κ → ℕ)

namespace AxisSum


section

variable (y : κ → G)

lemma lineL_edge {x x' : ι → G} (m : Monom d x x') :
    (lineL d e y).map m.edge = (pair m (Monom.id e y)).edge :=
  QFree.map_gen (monoL d e y) _

lemma map_ksL (x : ι → G) (i) {h : G} (hh : 0 ≤ h) :
    (cpx.map (lineL d e y)).obj (ks d x i hh) =
      ks (Sum.elim d e) (Sum.elim x y) (.inl i) hh := by
  rw [ks, Cube.map_tot, lineL_cube]
  rfl

lemma admitsL : (spec G d).Admits (spec G (Sum.elim d e)) (lineL d e y) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨x,i,h,hh,rfl⟩
  exact ⟨_,_,_,_,map_ksL d e y x i hh⟩

/-- Embed left axes. -/
abbrev mapL : (shape G d).Hom (shape G (Sum.elim d e)) :=
  (admitsL d e y).map

lemma mapL_corner (x : ι → G) :
    (mapL d e y).obj (corner d x) =
      corner (Sum.elim d e) (Sum.elim x y) :=
  (admitsL d e y).map_corner (bundle _ _)

/-- Restrict probes to the left axes. -/
abbrev resL (T : DGCat) : Strict (cat G (Sum.elim d e) T) (cat G d T) :=
  (mapL d e y).pull T

lemma lines_resL {T : DGCat} (f : Diag (shape G (Sum.elim d e)) T) :
    lines ((resL d e y T).obj f) = lineL d e y ⋙ lines f :=
  (admitsL d e y).run_pull f

lemma panel_resL (T : DGCat) :
    panel G d T ⋙ (whiskeringLeft ..).obj (resL d e y T).h =
      lineL d e y ⋙ panel G (Sum.elim d e) T :=
  (admitsL d e y).screen_pull T

lemma eval_resL (T : DGCat) (x : ι → G) :
    (resL d e y T).h ⋙ eval G d T x =
      eval G (Sum.elim d e) T (Sum.elim x y) := by
  rw [resL, eval, eval, ← Strict.comp_h, Shape.Hom.vert_pull, mapL_corner]

end

section

variable (x : ι → G)

lemma lineR_edge {y y' : κ → G} (m : Monom e y y') :
    (lineR d e x).map m.edge = (pair (Monom.id d x) m).edge :=
  QFree.map_gen (monoR d e x) _

lemma map_ksR (y : κ → G) (i) {h : G} (hh : 0 ≤ h) :
    (cpx.map (lineR d e x)).obj (ks e y i hh) =
      ks (Sum.elim d e) (Sum.elim x y) (.inr i) hh := by
  rw [ks, Cube.map_tot, lineR_cube]
  rfl

lemma admitsR : (spec G e).Admits (spec G (Sum.elim d e)) (lineR d e x) := by
  apply KillSpec.admits_of_rel
  rintro _ ⟨y,i,h,hh,rfl⟩
  exact ⟨_,_,_,_,map_ksR d e x y i hh⟩

/-- Embed right axes. -/
abbrev mapR : (shape G e).Hom (shape G (Sum.elim d e)) :=
  (admitsR d e x).map

lemma mapR_corner (y : κ → G) :
    (mapR d e x).obj (corner e y) =
      corner (Sum.elim d e) (Sum.elim x y) :=
  (admitsR d e x).map_corner (bundle _ _)

/-- Restrict probes to the right axes. -/
abbrev resR (T : DGCat) : Strict (cat G (Sum.elim d e) T) (cat G e T) :=
  (mapR d e x).pull T

lemma lines_resR {T : DGCat} (f : Diag (shape G (Sum.elim d e)) T) :
    lines ((resR d e x T).obj f) = lineR d e x ⋙ lines f :=
  (admitsR d e x).run_pull f

lemma panel_resR (T : DGCat) :
    panel G e T ⋙ (whiskeringLeft ..).obj (resR d e x T).h =
      lineR d e x ⋙ panel G (Sum.elim d e) T :=
  (admitsR d e x).screen_pull T

lemma eval_resR (T : DGCat) (y : κ → G) :
    (resR d e x T).h ⋙ eval G e T y =
      eval G (Sum.elim d e) T (Sum.elim x y) := by
  rw [resR, eval, eval, ← Strict.comp_h, Shape.Hom.vert_pull, mapR_corner]

end

end AxisSum

open AxisSum

/-- A way of currying probes along a split of the axes.
The functor identifies right slices with explicit restrictions up to iso. -/
structure AxisCurry (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d : ι → ℕ) (e : κ → ℕ) (T : DGCat) where
  cur : Strict (cat G (Sum.elim d e) T) (cat G d (cat G e T))
  equiv : cur.h.IsEquivalence
  slice (x : ι → G) :
    Nonempty (cur.h ⋙ eval G d (cat G e T) x ≅ (resR d e x T).h)

variable {d e} {T : DGCat}

lemma AxisCurry.corner (c : AxisCurry G d e T) (x : ι → G) (y : κ → G) :
    Nonempty ((c.cur.h ⋙ eval G d (cat G e T) x) ⋙ eval G e T y ≅
      eval G (Sum.elim d e) T (Sum.elim x y)) := by
  rw [← eval_resR]
  exact (c.slice x).map (fun i => isoWhiskerRight i _)


universe u

/-- Currying theorem (seam). -/
class CurryAPI : Prop where
  nonempty {ι κ G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (d : ι → ℕ) (e : κ → ℕ) (T : DGCat.{u}) [Stable T] :
    Nonempty (AxisCurry G d e T)

variable (G d e)

/-- Chosen currying. -/
def axisCurry [CurryAPI.{u}] (T : DGCat.{u}) [Stable T] :
    AxisCurry G d e T :=
  Classical.choice (CurryAPI.nonempty d e T)

end OAI.NumberTheory.Langlands.Probe

namespace OAI.NumberTheory.Langlands.Probe

/-- Induct on a probe's finite set of axes, prepending a new axis. -/
lemma axes_induction (P : ∀ (ι : Type) [Fintype ι], (ι → ℕ) → Prop)
    (empty : P (Fin 0) 0)
    (cons : ∀ {ι : Type} [Fintype ι] {d : ι → ℕ}, P ι d → ∀ n : ℕ,
      P (Unit ⊕ ι) (Sum.elim (fun _ => n) d))
    (relabel : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {d : ι → ℕ} {e : κ → ℕ},
      Relabel d e → P κ e → P ι d)
    (ι : Type) [Fintype ι] (d : ι → ℕ) : P ι d := by
  generalize hc : Fintype.card ι = n
  induction n generalizing ι with
  | zero =>
    exact relabel ⟨(Fintype.equivFinOfCardEq hc).symm, fun k => Fin.elim0 k⟩ empty
  | succ n ih =>
    let r : Unit ⊕ Fin n ≃ ι := Fintype.equivOfCardEq (by simp [hc, add_comm])
    have h := cons (ih (Fin n) (d ∘ r ∘ Sum.inr) (Fintype.card_fin n)) (d (r (.inl ())))
    exact relabel ⟨r, by rintro (_|_) <;> rfl⟩ h

end OAI.NumberTheory.Langlands.Probe
