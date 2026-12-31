module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint

/-! # Backed plaques and glittering widths -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Topology.Langlands

open MGL FieldSetup Wall Plaque
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l}

open Worth _root_.MeasureTheory

/-- The marker coupons are economically supported at this width and price.
For now only actual site values matter. -/
def Mint.Backs (m : Mint s) (P : Province l) (x : S.clock.Pigment → ℝ) (u : ℝ) :=
  ∃ f : Set (Label S) → P.O.Fee,
    (∀ A, Solid l A →
      P.O.Live x (f A) ∧ ∀ z, f A (P.site s.q z) = u * m.toll A z) ∧
    ∀ A B, Solid l A → Solid l B → B ⊆ A →
      P.O.pay x (f A) = P.O.pay x (f B) + P.O.pay x (f (A \ B))

def Stamp (s : Spire l) (b : Bool) (P : Province l) (f : P.O.Fee) : s.Pair → ℝ :=
  fun z ↦ f (P.site s.q (if b then z.2 else z.1))

def Mint.stamp (m : Mint s) (u : ℝ) (A : Set (Label S)) : s.Pair → ℝ :=
  fun z ↦ u * m.toll A z.1

open Duty
variable {Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

structure Lustrous (P : Province l) (Ω : Mask S)
    (w : Bool → S.clock.Pigment → ℝ) (D : Duty s.Pair (Mask S) Λ) : Prop where
  fits : D.fits = fit s Ω
  pair : D.Pair Prod.fst Prod.snd
  pays (b) : ∃ r : ℝ, ∀ f, P.O.Live (w b) f →
    D.cost (Stamp s b P f) = r * P.O.pay (w b) f

variable {P : Province l} {Ω : Mask S} {w : Bool → S.clock.Pigment → ℝ}
  {D : Duty s.Pair (Mask S) Λ} (lust : Lustrous P Ω w D) {m : Mint s}
  {a u v : ℝ} {A : Set (Label S)}

include lust

lemma Lustrous.tiled (b) (back : m.Backs P (w b) u) (h : Solid l A) :
    D.Tiled (fun z ↦ if b then z.2 else z.1) m.depth m.addr u (Solid l) A := by
  let := l.action
  obtain ⟨r,hr⟩ := lust.pays b
  obtain ⟨f,hf,sum⟩ := back
  have bill B (hb : Solid l B) :
      D.paneCost (fun z ↦ if b then z.2 else z.1) m.depth m.addr u B =
      r * P.O.pay (w b) (f B) := by
    rw [← hr _ (hf B hb).1]
    unfold paneCost
    congr 1
    exact funext fun _ ↦ ((hf B hb).2 _).symm
  refine ⟨h, fun B hb le ↦ ?_⟩
  rw [bill A h, bill B hb, bill _ (mat_diff h hb), sum A B h hb le, mul_add]

omit lust in
/-- X and Y economic criteria. -/
def Glitter (m : Mint s) (P : Province l)
    (w : Bool → S.clock.Pigment → ℝ) (a u : ℝ) : Prop :=
  0 ≤ m.cap ∧ 0 ≤ u ∧ m.Backs P (w false) u ∧
    ∃ v θ, Speed s θ ∧ 0 ≤ v ∧ a ≤ (v-u)*θ ∧ m.Backs P (w true) v

variable [(l.roster Unit).Valid] [T2Space (Label S)] [BorelSpace (Label S)]

lemma Lustrous.glow {law : Pane.Law} (tight : D.Tight) (ap : 0 ≤ a)
     (g : Glitter m P w a u)
    (h : Solid l A) (c : Clear l A Ω)
    (elig : D.Eligible (m.stamp u A) (mass Ω) law)
    (ok : letI := l.action; l.geometry.OK) (k : IsCO (box l)) :
    D.Glow Ω a (mass Ω) law (m.stamp u A) := by
  let := l.action
  obtain ⟨nn,hu,hX,v,θ,vth,hv,le,hY⟩ := g
  have sh := m.shuttle vth nn ok lust.fits
  obtain ⟨B,hB,cov⟩ := exists_cover ok k h.1.compact Ω
  have wick := sh.wicket ok k (lust.tiled false hX h) c
    (μ := mass Ω) ⟨1, fun c hc ↦ by
      erw [one_mul, mass]
      exact (congrArg (fun j : Jordan l.geometry.ν ↦ l.geometry.ν.real j)
        (inf_eq_right.mpr hc)).le⟩ (lust.tiled true hY hB) cov
  exact wick.glow tight ap hu hv le lust.pair elig

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
