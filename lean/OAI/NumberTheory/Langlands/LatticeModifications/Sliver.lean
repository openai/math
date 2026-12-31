module

public import OAI.NumberTheory.Langlands.LatticeModifications.AerialOuter
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Watt
public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Screen

/-!
# A further limit, looking at a sliver of an image
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open Filter Crystal
open scoped Topology

universe u

variable {I : Type u} {U : UFrame I} {J : Type} {V : UFrame J}

/-- Relative sliver thicknesses and a vanishing width. -/
structure Sliver (V : UFrame J) where
  η : J → ℝ
  s : J → ℝ
  pos (j) : 0 < η j
  le (j) : η j ≤ s j
  zero : Tendsto s V.f (𝓝 0)

namespace Sliver

variable (e : Sliver V)

lemma slim : Tendsto e.η V.f (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds e.zero
    (fun j => (e.pos j).le) e.le

def viewport (v : Viewport U) : Viewport (V.prod U) where
  width ji := v.width ji.2 * e.η ji.1
  W ji := v.W ji.2
  width_pos _ := mul_pos (v.width_pos _) (e.pos _)
  W_pos _ := v.W_pos _
  wide t := by
    change ∀ᶠ j in V.f, ∀ᶠ i in U.f, v.width i * e.η j * t ≤ _
    refine .of_forall fun j => ?_
    simpa only [mul_assoc] using v.wide (e.η j * t)

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  (v : Viewport U) (X : Aerial C)

abbrev mix : Sound.Mix (Fuses.prod V U) (fun _ => X.sound v)
    ((X.outer V).sound (e.viewport v)) :=
  Sound.lensMix _ _ e.pos

variable [∀ i, Measured (C i)] [Serre.Available.{u}]

abbrev see (x : Sb (X.base v)) : Sb ((X.outer V).base (e.viewport v)) :=
  (e.mix v X).blend (X := fun _ => X.bus v) (fun _ => x)

lemma see_sub (x : ∀ i, Sb (X.bus v i)) :
    e.see v X (X.sub v x) = (X.outer V).sub _ (fun ji => x ji.2) :=
  (e.mix v X).blend_sub (X := fun _ => X.bus v) (fun _ => x)

def roll : Mor ((X.outer V).base (e.viewport v)) ((X.outer V).base (e.viewport v)) :=
  ((X.outer V).sound (e.viewport v)).map (fun ji => tau (v.width ji.2 * e.s ji.1) _)

/-- Thin screen. -/
abbrev Leaf (κ : Type) [Fintype κ] := Screen κ ((X.outer V).base (e.viewport v))

/-- Display between bounds, with marks lifted from the larger scale. -/
structure ShowsMarks {κ : Type} [Fintype κ] (r : e.Leaf v X κ)
    (lo hi : Sb (X.base v)) (marks : ℝ → Sb (X.base v)) : Prop where
  lower : e.see v X lo ≤ r.lo
  upper : r.hi ≤ e.see v X hi
  tight : (((X.outer V).shutter (e.viewport v)).op 1).push r.hi ≤ r.lo
  rolls : (e.roll v X).push r.hi ≤ e.see v X lo
  shows (b : ℝ) (hb : b ≤ r.B) :
    (r.lo ⊔ e.see v X (marks b)) ⊓ r.hi = r.mask (simplex 1 b)

end Sliver

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))]
  {X Y Z : Aerial C} {v : Viewport U}
  {κ : Type} [Fintype κ]

def Aerial.Watt.screen (a : X.Watt) (r : Screen κ (X.base v)) :
    Screen κ (a.target.base v) where
  u := r.u
  u_pos := r.u_pos
  B := r.B
  B_pos := r.B_pos
  mask s := a.play v (r.mask s)
  eGap hs ht := (a.play_eGap ..).trans (r.eGap hs ht)

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] {e : Sliver V}

/-- Universal powered splitting of screens. -/
def Sliver.Negatives (Q : Aperture κ) (T : Set Tolerance) (s : Aerial.Sends X Y Z)
    (x : e.Leaf v X κ) (y : e.Leaf v Y κ) (z : e.Leaf v Z κ) :=
  ∀ (a : (X.outer V).Watt) (b : (Y.outer V).Watt) (c : (Z.outer V).Watt)
    (f : a.gain.Feeds b.gain c.gain),
    let R := (((s.outer V).watt a b c f).split (e.viewport v)).ram
    Screen.Splits (a.screen x) (b.screen y) (c.screen z) R ∧
    ∀ t ∈ T, Screen.Single (a.screen x) (b.screen y) (c.screen z) R Q t

end OAI.NumberTheory.Langlands.LatticeModifications
