module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ProductDilution

/-!
# Residue separation and preparation — statements

*Arithmetic estimates* §K2. Explicit constants at fixed k. For preparation,
let r be a size parameter such that distances are to be read at scale
`s = √r`. The last two fields of `ResidueTerms.Claims` give a
uniform formula for constructing residues from a capped x:

1. At given tolerance ε, with width X ≤ D s² and cap T, set
   once and for all the tempering parameters `a,t,m`. Choose a
   depth J ≥ a. All tile temperatures (top in arena units) of the
   formula (in `Tray`) are the constants J, a+J and T+J−a.
   This also covers the cap interval [0,T] after depth shift.
2. With q a bound for numbers of cyclic summands, there is a
   threshold and positive displacement tolerance.
3. For any fixed k now: from the label sequence alone, choose the
   refitted charts (hence all permutation instructions). They may
   be chosen before x or even the arena.
4. Under threshold/tolerance conditions the formula produces a
   point within εs of the recentered residue padded with tiles.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms
open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped NNReal unitInterval

section

variable [Digit] {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]

/-- We can require small carries but stay with exactly
the same inclusion/projection. -/
def BoundedCarries {e : X ≃ Q × K} (g : GoodChart e) (N : ℕ) (f : X ≃ Q × K) : Prop :=
  (∃ h : GoodChart f, g.incl = h.incl ∧ g.proj = h.proj) ∧
  (carrySet f).ncard ≤ 2 ^ N

end

def Prepared (ε D : ℝ) (T : ℝ≥0) (a : ℝ≥0) (t : I) (m : ℕ) : Prop :=
  ∀ J : ℝ, a ≤ J →
  ∀ N : ℕ, ∃ r : ℝ, ∃ δ > (0:ℝ),
    ∀ [Digit] (A : Arena) (G : Glow A)
    {X Q K Y R : Type}
    [Alphabet X] [Alphabet Q] [Alphabet K] [Alphabet Y] [Alphabet R]
    [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K] [AddCommGroup Y] [AddCommGroup R]
    {e e' : X ≃ Q × K} {d d' : K ≃ Y × R} (he : GoodChart e) (hd : GoodChart d),
    BoundedCarries he N e' → BoundedCarries hd N d' →
    ∀ {x : A X}, Caps 0 T x →
    ∀ {s : ℝ}, r ≤ s → width X ≤ D * s^2 → displacement id x x ≤ δ*s →
    dist
      (G.process e' d' t a T J m (G.record (A.shift x J)))
      (G.record (A.shift (gradeQ d (gradeK e x)) J) ⊠ G.tile (Tray.slots (Q × R) m) J)
      ≤ ε*s

def Fee (U : ℝ) (N : ℕ) := 2 * U * √(N * Real.log 2)

/-- *Arithmetic estimates* 10.2–4 and Removing one factor. -/
class Claims : Prop where
  separation [Digit] {A : Arena} {X Q K : Type}
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      {T : ℝ} {x : A X} (hx : Caps 0 T x) {h : ℝ≥0} (hh : T ≤ h) :
      dist (raise h (run e x)) (A.shift (gradeQ e x) h ⊠ gradeK e x) ≤
        6 * displacement id x x
  insertRule [Digit] (A : Arena) : Tray.InsertRule A
  remove [Digit] {A : Arena} {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      [AddCommGroup X]
      (e : X ≃ Q × K)
      {T : ℝ} {x : A X} (hx : Caps 0 T x) (n : ℕ) :
      let q := A.shift (gradeQ e x) T
      let k := gradeK e x
      Tray.Dilutes q k (A.anchor K 0) n ∧ Tray.Dilutes k q (A.anchor Q T) n ∧
        dist q (A.anchor Q T) ≤ dist x (A.anchor X 0) ∧
        dist k (A.anchor K 0) ≤ dist x (A.anchor X 0) ∧
        dist x (A.anchor X 0) ≤ T * √(width X)
  many {D ε : ℝ} (he : 0 < ε) (T : ℝ) (ht : 0 ≤ T) :
      ∃ n : ℕ, ∀ w s : ℝ, 0 ≤ s → w ≤ D*s^2 → T * √w / √(n+1:ℝ) ≤ ε*s
  change_law [Digit] {A : Arena} (G : Glow A)
      {X Q K : Type} [Alphabet X] [Alphabet Q] [Alphabet K]
      [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (D : CyclicCoordinates Q) (N : ℕ) (hn : D.size ≤ N)
      {u : D.Ix → X} (hu : D.Rolls u e)
      {U J : ℝ} {x : A X} (hx : Caps (-J) (U-J) x)
      (hy : Caps (-J) (U-J) (run e x)) :
      dist (run e (G.record (A.shift x J))) (G.record (A.shift (run e x) J)) ≤ Fee U N
  small {ε : ℝ} (he : 0 < ε) (U : ℝ) (N : ℕ) :
      ∃ r : ℝ, ∀ s : ℝ, r ≤ s → Fee U N ≤ ε*s
  refit [Digit] {X Q K : Type} [AddCommGroup X] [AddCommGroup Q] [AddCommGroup K]
      {e : X ≃ Q × K} (he : GoodChart e)
      (D : CyclicCoordinates Q) (N : ℕ) (hn : D.size ≤ N) :
      ∃ f, BoundedCarries he N f
  prepare {ε : ℝ} (he : 0 < ε) (D : ℝ) (T : ℝ≥0) :
      ∃ a t m, T ≤ a ∧ Prepared ε D T a t m

end OAI.NumberTheory.Transcendence.PeriodBounds.ResidueTerms
