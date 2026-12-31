module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDepot
public import OAI.NumberTheory.Langlands.LatticeModifications.AerialOuter
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesInvoice

/-!
# Invoice settlement interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open Filter
open scoped Topology

universe u
variable {I : Type u} {J : Type} {U : UFrame I} {V : UFrame J}

namespace Depot

variable (P : Depot J)

def outer (I : Type u) : Depot (J × I) where
  racks ji := P.racks ji.1

variable {P}

def Table.outer (t : P.Table) (I : Type u) : (P.outer I).Table where
  cash := t.cash
  nonneg := t.nonneg
  fee ji := t.fee ji.1
  le ji := t.le ji.1

end Depot

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]

/-- Stage rectangles. D j r t h is pressure on rack r
at relative depth t, constant fee h. -/
abbrev Rectangles (P : Depot J) (v : Viewport U) (X : Aerial C) :=
  ∀ j, P.racks j → ℝ → ℝ → X.Pic v

variable {P : Depot J} {v : Viewport U} {X : Aerial C}
  (D : Rectangles P v X)

def receipts (T : P.Table) (j : J) (t h : ℝ) : X.Pic v :=
  Finset.univ.sup (fun r => D j r t (h + T.fee j r))

def Exposure (T : P.Table) (hi : X.Album V v) (H : ℝ) : Prop :=
  0 < H ∧
  ∃ᶠ t in 𝓝[>] (0 : ℝ),
    Tendsto (fun j => gap (receipts D T j t H) (hi.page j)) V.f (𝓝 0)

def Detects (T : P.Table) (hi dust : X.Album V v) (H q : ℝ) : Prop :=
  0 ≤ q ∧ ∀ p : ℝ, q < p →
  ∃ᶠ t in 𝓝[>] (0 : ℝ),
    Tendsto (fun j => gap (hi.page j) (dust.page j ⊔ receipts D T j t (H+t*p))) V.f (𝓝 0)

/-- Output rule for plain or spectator-powered flags.
`lift` is identity or amplification. -/
structure Settlement {Y : Aerial (fun ji : J × I => C ji.2)}
    (lift : (X.outer V).Pic (v.outer V) → Y.Pic (v.outer V))
    {d : ℕ} (x : JetFlag ((P.outer I).shutter (v.outer V) Y) d)
    (T : P.Table) (hi : X.Album V v) (H : ℝ) : Prop where
  H_pos : 0 < H
  pay (p) :
    Snapshot.push _ ((T.outer I).bill (v.outer V) Y) (x.cut p (H+T.cash))
      ≤ lift hi.cover
  recover {dust q} (h : Detects D T hi dust H q) {p} (hp : q ≤ p) :
    lift hi.cover ≤ Snapshot.push _ ((T.outer I).bill (v.outer V) Y) (x.cut p (H+T.cash))
      ⊔ lower H (lift hi.cover) ⊔ lift dust.cover

namespace Settlement

variable {D} {Y : Aerial (fun ji : J × I => C ji.2)}
  {lift : (X.outer V).Pic (v.outer V) → Y.Pic (v.outer V)}
  {d : ℕ} {x : JetFlag ((P.outer I).shutter (v.outer V) Y) d}
  {T : P.Table} {hi : X.Album V v} {H : ℝ}
  (s : Settlement D lift x T hi H)

def invoice (L : ℝ) {floor} (hf : lower H (lift hi.cover) ≤ floor) :
    Invoice x (Y.shutter (v.outer V)) L where
  cash := T.cash
  cash_nonneg := T.nonneg
  floor := floor
  bill := (T.outer I).bill (v.outer V) Y
  prices u t := Sound.push_lower (Y.sound (v.outer V)) ((T.outer I).check (v.outer V) Y) _ _
  load := by
    have he : lower H (x.cut L (T.cash+H)) = x.cut L T.cash :=
      (x.shaft L).lowers s.H_pos.le T.nonneg
    rw [← he, add_comm]
    exact (Sound.push_lower (Y.sound (v.outer V)) ((T.outer I).check (v.outer V) Y) _ _).le.trans
      ((lower_mono _ (s.pay L)).trans hf)

lemma invoice_top (L : ℝ) {floor} (hf : lower H (lift hi.cover) ≤ floor) :
    (s.invoice L hf).post (x.cup L H L) ≤ lift hi.cover ⊔ floor := by
  rw [Invoice.post_cup _ s.H_pos.le le_rfl]
  exact sup_le_sup (s.pay L) le_rfl

lemma invoice_cover (L : ℝ) {floor} (hf : lower H (lift hi.cover) ≤ floor)
    {dust q} (h : Detects D T hi dust H q) {p} (hp : q ≤ p) (hp' : p ≤ L) :
    lift hi.cover ≤ (s.invoice L hf).post (x.cup L H p) ⊔ lift dust.cover := by
  rw [Invoice.post_cup _ s.H_pos.le hp']
  exact (s.recover h hp).trans (sup_le_sup (sup_le_sup le_rfl hf) le_rfl)

end Settlement

end OAI.NumberTheory.Langlands.LatticeModifications
