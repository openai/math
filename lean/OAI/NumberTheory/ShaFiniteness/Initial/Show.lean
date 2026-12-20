module
public import OAI.NumberTheory.ShaFiniteness.Initial.Tiles
public import OAI.NumberTheory.ShaFiniteness.FS.Square
public import OAI.NumberTheory.ShaFiniteness.Tape.Theory

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR
open OAI.NumberTheory.RankCircuits.Square (Stamp)
variable {D : Script} (S : Square D)

abbrev hotEval (u : FinPlace D.K) (s : S.menu) (w : ℝ) :=
  (S.V w).hot ((S.slot s).can w) (S.ev s w) u

abbrev hotDigit (T : Tape S) (u : FinPlace D.K) (d w : ℝ) :=
  (S.V w).hot (S.V d) (T.digit u.1 d w) u

def scene (X : S.Sections) (s : S.menu) : (S.slot s).obj.Cut :=
  ⨆ w, (S.ev s w).map (X w)

structure Show : Prop where
  all (s : Stamp) : s ∈ S.menu

  /-- Detect a short digit on sufficiently short bars.
  Only needed for large w. -/
  shell (T : Tape S) [T.Valid] (u : FinPlace D.K)
      {l : List S.menu} {a t : ℝ} (ha : 0 < a)
      (hl : Stamp.Tiles t a (a * u.1.val) (l.map Subtype.val))
      {d : ℝ} (hd : 0 < d) (h : d < t * Real.log u.1.val) :
    ∃ r : ℝ, 0 < r ∧ ∀ w : ℝ, d ≤ w → ∀ x ∈ (S.V w).base u,
      (∀ s ∈ l, S.hotEval u s w x ∈ ((S.slot s).base u).down r) →
      S.hotDigit T u d w x ∈ ((S.V d).base u).down r
  /-- Calibrate branch pieces if they have the right lengths AND are stable. -/
  radial (X : S.Sections) (σ : D.Br) {r : ℝ}
      (hl : ∀ s, len ((S.slot s).branch σ (S.scene X s)) = s.val.width * r)
      (hs : ∀ s, (S.slot s).Stable ((S.slot s).branch σ (S.scene X s))) :
    ∀ s, (S.slot s).Cal ((S.slot s).branch σ (S.scene X s))
  /-- Slot-upper (loosened). For area with many short slots,
  take log-width δ → 0 and t ≪ δ. -/
  upper : ∃ C : ℝ, 0 < C ∧ ∀ (s : S.menu) (w : ℝ),
    ((S.slot s).can w).mass ≤ w * s.val.nu + C * s.val.t^2 / s.val.a

  /-- Vanishing on test slot s ⇒ gain on low slot t. -/
  lens (u : FinPlace D.K) (s t : S.menu)
      (ha : s.val.a ≤ u.1.val * t.val.a)
      (hb : u.1.val * t.val.b ≤ s.val.b)
      (ht : t.val.t ≤ s.val.t) {w : ℝ} (hw : 0 ≤ w) :
    ∀ x ∈ (S.V w).base u, S.hotEval u s w x = 0 →
      S.hotEval u t w x ∈ ((S.slot t).base u).down
        ((s.val.t - t.val.t) * Real.log u.1.val / (u.1.val * t.val.b))
  /-- Simultaneous critical evaluation injective. -/
  joint {n : ℕ} (s : Fin n → S.menu)
      (h : Pairwise (fun i j => (s i).val.Apart (s j).val))
      {w : ℝ} (hw : w = ∑ i, (s i).val.width) :
    ∀ x, (∀ i, S.ev (s i) w x = 0) → x = 0

/-- Criterion supplied to pass cheap cuts into the tie (used for meter). -/
def Frugal (T : Tape S) (X : T.Cut) : Prop :=
  T.Small X ∧ ∀ s : S.menu, len (S.scene (T.sat X) s) ≤ s.val.width * len X

end OAI.NumberTheory.ShaFiniteness.Square
