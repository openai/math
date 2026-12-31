module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Atoll
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.MuzzleYear
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-! Atoll inputs from twin. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {S : Theme I} [Serre.Available.{0}]
variable {x : Years K S} {U : UFrame I} {m : S.Records} {F G : Face}
variable {A B : x.Layouts} {T : Type} {l : Filter T} {H : Heart} {Z : Type}



open Tide Stereo
variable {t : Twin} {σ : Strait t}

omit [Serre.Available] in
theorem graft (g : t.Good) : t.fx.Graft t.fy t.face :=
  ⟨by rw [g.left,g.right]; simpa using g.ne,rfl⟩

omit [Serre.Available] in
theorem wide_add (g : t.Good) {q r} (u : σ.left.Wide q) (v : σ.right.Wide r) :
    σ.Wide (q+r) :=
  ⟨(graft g).white_add u.1 v.1,
    lt_of_lt_of_le u.2 (Rat.cast_le.mpr (le_add_of_nonneg_right (v.1.nonneg _))),
    lt_of_lt_of_le v.2 (Rat.cast_le.mpr (le_add_of_nonneg_left (u.1.nonneg _)))⟩

theorem coast {p : x.Buttons} {s : ℕ → ℕ} (u : x.Grown U p s F m) : Coast x U F m := by
  obtain ⟨_,a⟩ := u
  exact ⟨
    ⟨rfl, a.scenery.roles_disjoint,a.scenery.region_disjoint,rfl,Hedge.good _,a.scenery.final a.decks⟩,
    a.aboard.pad,a.nonempty,fun i => (a.lamp i).toGood⟩

abbrev sounding {p : x.Buttons} {s} {h : Perch x U t.fx t.fy m}
    {r : Recipe U (x.lamp m) Z}
    (u : h.ValidAt p s) (g : t.Good)
    (basin : Basin (m.station U t.face) (x.lamp m) {t.x} {t.y}) :
    Atoll x U m t.fx t.fy h.A h.B r σ.left.Wide σ.right.Wide where
  left := coast u.gx
  right := coast u.gy
  face := t.face
  fork := (graft g).fork m U
  muzzleL := by rw [g.left]; exact mute_l g ..
  muzzleR := by rw [g.right]; exact mute_r g ..
  basin := by rw [g.left,g.right]; exact basin
  sync := ⟨_,(graft g).sync m U⟩
  wide := σ.Wide
  add := wide_add g
  wl w := w.1
  wr w := w.1
