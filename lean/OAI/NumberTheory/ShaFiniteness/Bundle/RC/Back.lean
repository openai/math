module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Hot
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Short

/-!
# Relinking backward through a shrink
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open RC
open OAI.NumberTheory.RankCircuits NSA Growth HX OAI.NumberTheory.RankCircuits.Square
open OAI.NumberTheory.HeckeWeil.AR Stage Tower WC
set_option synthInstance.maxSize 4096

variable {G : Scale}
  {κ : HX.Sig G} {C : HX G κ}
  {κH : HX.Sig G} {H : HX G κH}
  {t : Roof G} {R : Curve C H t}
  {K : Type} [Field K] [NumberField K]
  {wt : FinPlace K → ℝ}

namespace RC.Heat.Link
variable [H.Rolls] {B : G.R} {D : Stage} {M : D.Motion}
variable {read : ∀ X : H.Obj, X.Sub → X.Sub → G.R}
  {P : Heat H B read M}
  {X Y : H.Obj} {y : Tower M}

theorem exists_back [D.Strict] (m : P.Link Y y) (f : X ⟶ₕ Y) (k : Brief f.range)
    (h : Bar B X) (rk : (P.loc X h).rank = y.rank) :
    ∃ l : P.Link X y, l.map m f = y.id := by
  obtain ⟨e,eq,-⟩ := ((P.root X h).onto_base m f k).iso rk
  let l : P.Link X y := ⟨h,e⟩
  refine ⟨l,?_⟩
  ext u
  obtain ⟨x,rfl⟩ := l.iso.bijective.2 u
  rw [l.map_iso]
  change (P.root X h).map m f x = e.hom x
  rw [eq]

def back [D.Strict] (m : P.Link Y y) (f : X ⟶ₕ Y) (k : Brief f.range)
    (h : Bar B X) (rk : (P.loc X h).rank = y.rank) : P.Link X y :=
  (exists_back m f k h rk).choose

theorem back_map [D.Strict] (m : P.Link Y y) (f : X ⟶ₕ Y) k h rk :
    (m.back f k h rk).map m f = y.id :=
  (exists_back m f k h rk).choose_spec

theorem base_of_map (l : P.Link X y) (m : P.Link Y y) (f : X ⟶ₕ Y)
    (k : Brief f.range) (h : l.map m f = y.id) :
    l.base = m.lat f.range := by
  have t := l.onto_base m f k
  rw [h] at t
  refine le_antisymm t.sends ?_
  intro _ hu
  obtain ⟨_,h,rfl⟩ := t.lift _ hu
  exact h

end RC.Heat.Link

namespace RCPortal

variable [H.Rolls] {V : Venue K R} {W : WC wt} {P : RCPortal V W}
variable {X : C.Obj} {X' X₀ : HPrime → H.Obj}
variable {a : R.Bundle X X'} {a₀ : R.Bundle X X₀}
variable {i : ∀ p, X₀ p ⟶ₕ X' p} {s : Scale}


variable [W.Sound] {A : W.Bundle}

theorem loc_rank [R.Sound] [R.IsFree] (P : RCPortal V W) (a : R.Bundle X X')
    (hf : Fits a) {obj : W.C.Obj} (c : P.cold.Link X obj) (v : FinPlace K) :
    ((P.hot v).loc _ (P.bar a hf v)).rank = obj.vol :=
  (P.coat (P.seed a hf c (fun w => (P.hot w).root _ (P.bar a hf w)))).bundle.rank_loc v

namespace Link

variable [C.Compact] [R.Graded] [R.IsFree]

def shrinkHot (l : P.Link a A) (h : ShortShrink a a₀ i) (v : FinPlace K) :
    (P.hot v).Link (X₀ (std v.1)) (A.loc v) :=
  (l.hot v).back (i (std v.1)) (h.brief v.1) (P.bar a₀ (l.fits.smaller P h) v)
    ((P.loc_rank a₀ (l.fits.smaller P h) l.cold v).trans (A.rank_loc v).symm)

theorem shrinkHot_map (l : P.Link a A) (h : ShortShrink a a₀ i) (v : FinPlace K) :
    (l.shrinkHot h v).map (l.hot v) (i (std v.1)) = (A.loc v).id :=
  RC.Heat.Link.back_map ..

end OAI.NumberTheory.ShaFiniteness.RCPortal.Link
