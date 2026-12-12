module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Anchor
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamCharts
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkBeacon

/-!
# A stage for measurements

Raw family and marking data over ℚ, packaged.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

/-- Geometry over ℚ to be used for measurement. -/
structure Stage where
  n : ℕ
  ι : Type
  [fintype : Fintype ι]
  C : NcfLine (Cube (Fin n)) ι ℚ
  r : ℕ
  beacon : C.Beacon r
  a : ℚ
  anchor : C.Anchors a

attribute [instance] Stage.fintype

namespace Stage

open Polynomial

variable (S : Stage)

abbrev base : L.Base := S.C.station S.anchor

abbrev Fortified (p : Nat.Primes) : Prop := S.C.Fortified p S.beacon

/-- Ordinary point. -/
abbrev On {k : Type} [CommRing k] [Algebra ℚ k] (x : k) : Prop :=
  IsUnit (S.C.d.eval₂ (algebraMap ℚ k) x)

theorem here : S.On S.a :=
  S.anchor.ordinary.isUnit

lemma on_complex (z : S.base.plane) : S.On (z : ℂ) :=
  Ne.isUnit (mt (S.C.line.mem_poles _ _).2 z.prop)

lemma On.map {S : Stage} {A B : Type} [CommRing A] [CommRing B]
    [Algebra ℚ A] [Algebra ℚ B] {x : A} (h : S.On x) (f : A →+* B) : S.On (f x) := by
  have := IsUnit.map f h
  rw [hom_eval₂, Subsingleton.elim (f.comp _) (algebraMap ℚ B)] at this
  exact this

lemma on_map_iff {K L : Type} [Field K] [Field L] [Algebra ℚ K] [Algebra ℚ L]
    (f : K →+* L) (x : K) : S.On (f x) ↔ S.On x := by
  refine ⟨fun h => ?_, fun h => h.map f⟩
  apply IsUnit.of_map f
  rw [hom_eval₂, Subsingleton.elim (f.comp _) (algebraMap ℚ L)]
  exact h

abbrev complexPt {K : Type} [Field K] [Algebra ℚ K] (s : K →+* ℂ)
    (x : K) (hx : S.On x) : S.base.plane :=
  ⟨s x, mt (S.C.line.mem_poles _ _).1 (hx.map s).ne_zero⟩

lemma on_point {K : Type} [Field K] [Algebra ℚ K]
    {s : K →+* ℂ} {x : K} {z : S.base.plane} (hx : s x = (z : ℂ)) : S.On x :=
  (S.on_map_iff s x).mp (hx.symm ▸ S.on_complex z)

end Stage

end OAI.NumberTheory.Transcendence.MumfordTate.M
