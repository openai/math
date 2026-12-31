module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Brace
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Assay

/-!
# Decode on a marker

Paper 4.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union
open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT
open Inspector LatticeModifications.Place Arith.Place
open scoped _root_.Topology Ac
attribute [local instance] Podium.minusQ
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I : Type}

namespace Foyer

open CategoryTheory.Langlands

variable (s : Foyer P I) (A : I → Tokens) (n : I → Marker)

/-- Claims compared on this marker in full issued currency / marker weight. -/
def Matches (p q : Plate s.lamps) : Prop :=
  Tendsto (fun i =>
    rdist (p i (A i)) (q i (A i)) / s.station.unit n i) s.U.f (𝓝 0)

abbrev letters (i : I) := wordAt (s.m i) (A i)

-- Use sections for vacancies and jobs to simplify transport between currency
-- and physical names of the word. The value at other words isn't tested!
abbrev Job (_ : Foyer P I) := I → ∀ w, P.out.Cuts S w

abbrev Fog (_ : Foyer P I) (d : ℝ) :=
  I → ∀ w, P.act.PassCut (Cloud.normalize d) (W.bg.wire S w)

abbrev opening (d : ℝ) := Claim s.wa s.m d

/-- Vanishing criterion at an aperture, on a marker. -/
def Decoded {d : ℝ} (v : s.Fog d) (q : s.opening d) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ i in s.U.f,
    Deciphers s.wa d _ (v i (s.letters A i))
      (((P.act.armor.eye (Cloud.normalize d)).eval.map
        (s.wa.plate.actor.bill (s.m i) (A i))).pull (q i (A i)))
      (s.station.unit n i) ε

abbrev mist (d : ℝ) (k : s.Job) : s.Fog d :=
  fun i w ↦ genRed _ (k i w)

/-- Payment on this marker at a given aperture. -/
structure Sees {d : ℝ} (p : 0 < d) (le : d ≤ s.H) (glow : s.Fog d → Prop)
    (k : s.Job) (Q : Plate s.lamps) : Prop where
  here : glow (s.mist d k)
  exists_decoded {v} : glow v → ∃ q, s.Decoded A n v q
  pins {v q} : glow v → s.Decoded A n v q →
    s.Matches A n (expand s.wa s.m p le q) Q

/-- Honesty criterion. -/
def Honest {d : ℝ} (p : 0 < d) (le : d ≤ s.H) (glow : s.Fog d → Prop)
    (Q : Plate s.lamps) : Prop :=
  ∃ v q, glow v ∧ s.Decoded A n v q ∧
    s.Matches A n (expand s.wa s.m p le q) Q

variable {s A n}
  {p q r : Plate s.lamps}

lemma marker_pos (s : Foyer P I) (n : I → Marker) (i : I) : 0 < s.station.unit n i :=
  Scale.unit_pos ..

lemma Matches.symm (h : s.Matches A n p q) : s.Matches A n q p := by
  refine h.congr fun i => ?_
  rw [rdist_comm]

lemma Matches.trans (h : s.Matches A n p q) (j : s.Matches A n q r) : s.Matches A n p r := by
  unfold Matches at *
  have h := h.add j
  rw [zero_add] at h
  apply squeeze_zero (fun i => div_nonneg (rdist_nonneg ..) (s.marker_pos n i).le) _ h
  intro i
  rw [← add_div]
  exact div_le_div_of_nonneg_right (rdist_triangle ..) (s.marker_pos n i).le

lemma Sees.honest_iff {d : ℝ} {pos : 0 < d} {le : d ≤ s.H} {glow} {k}
    (w : s.Sees A n pos le glow k q) :
    s.Honest A n pos le glow r ↔ s.Matches A n q r := by
  constructor
  · rintro ⟨_, _, gl, dec, hon⟩
    exact (w.pins gl dec).symm.trans hon
  · intro h
    obtain ⟨_, dec⟩ := w.exists_decoded w.here
    exact ⟨_, _, w.here, dec, (w.pins w.here dec).trans h⟩

end Foyer
end OAI.NumberTheory.Langlands.LatticeModifications.Union
