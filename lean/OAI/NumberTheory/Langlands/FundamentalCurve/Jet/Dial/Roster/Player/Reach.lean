module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Player.Brisk
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.InFocus
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.Seat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.WindowSize
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.CrossFrame

/-!
# Rank account by crossing on narrow bands

Combine colength bound on the crossing with intersection bound at the output.
Absorb excess by wide windows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B B' : Box L} {w : ℝ} {C : R.Bundle} {Y : C.Cut}

namespace Player

variable (h : r.Player C Y)
include h

local notation "S₀" => r.S B w
local notation "T" => C.tensor (r.S B w)
local notation "col" => AF.sub (tLeft C.gen)
local notation "J" => r.arrayJet B w C Y
variable {U : ∀ w, (r.S B w).Cut}

/-- Rank account; want at least `m * |S|`. -/
def account (_h : r.Player C Y) (x : (S₀).Cut) :=
  gap ⊤ (J ⊔ col x) + (C.rank - rk Y) * rk x

local notation "m" => (C.rank - rk Y)

omit h in
lemma m_nonneg : 0 ≤ m :=
  sub_nonneg.mpr ((rk_mono le_top).trans_eq (Sb.rk_top _))

lemma account_nonneg (x : (S₀).Cut) : 0 ≤ h.account x :=
  add_nonneg (gap_nonneg ..) (mul_nonneg m_nonneg (R.rank_nonneg _))

variable {ε : ℝ}

section

variable {p : Nat.Primes} {a b : ℝ}

lemma read_bill (ok : h.Clear B ε) (hp : p ∈ r.motion.retained) (ab : a ≤ b)
    {N} (n : r.Seated B w p a b N) :
    width a b * ((m - ε) * (S₀).rank) ≤
      gap ⊤ (P.sp p a b T J ⊔ (P.place p).rgt a b C S₀ N) + m * rk N := by
  have v := h.ready.valid.places
  have e := ok hp ab n
  rw [v.rk_top hp a b S₀,Sb.rk_top] at e
  set X := P.sp p a b T J
  set Z := (P.place p).rgt a b C S₀ N
  have tot : rk (⊤ : (T).Cut) = C.rank * (S₀).rank := by
    exact (Sb.rk_top _).trans (R.rank_tensor _ _)

  have f : rk (X ⊔ Z) + rk (X ⊓ Z) =
      width a b * (rk Y * (S₀).rank) + C.rank * rk N :=
    (rk_sup_add_rk_inf X Z).trans (by
      unfold X Z
      rw [v.rk_sp hp, h.jet_rank B w,Place.rk_rgt])
  rw [gap,top_inf_eq,v.rk_top hp a b T,tot]
  change rk Y * rk N - rk (X ⊓ Z) ≤ width a b * (S₀).rank * ε at e
  linarith only [e,f]

end

variable [LengthComplete R.G] [HaveTapeDepth]
variable (su : r.Stable B U) (vu : (r.S B w).Visible (U w))
include su vu

private lemma check_frame [Excess R] {c : ℝ}
    (ok : ∀ A : Box L, A.band.len = B.band.len → A.age ≤ c → h.Clear A ε) :
    CrossFrame r.motion.retained B c ((m - ε) * (S₀).rank) (h.account (U w)) := by
  intro η pos
  obtain ⟨M,sm⟩ := wide h.ready.valid.places (h.jet_rational B w) (vu.left C) pos
  refine ⟨M, ?_⟩
  intro p hp A d z δ cr len thin age big hz dep
  have wd : width 0 d = d := by simp [width,cr.le]
  specialize sm p hp 0 d (by rwa [wd])
  have eq : (r.S A w).rank = δ * (S₀).rank := by
    rw [h.ready.rank A w,h.ready.rank B w,Box.mass,Box.mass,age,len]
    ring
  have bill := h.read_bill (ok A len thin) hp cr.le (h.ready.seat hp cr (su.splits w))
  have live := (h.ready.sound B).live (U := U) (fun _ _ _ => su.rad) vu
  have t := bill.trans (add_le_add
    ((h.crossed_cost (w := w) hp cr hz dep live).trans (add_le_add le_rfl sm))
    (mul_le_mul_of_nonneg_left (h.crossed_bound hp cr hz dep live) m_nonneg))
  rw [wd,eq,mul_left_comm (m - ε) δ] at t
  exact t.trans_eq (by unfold account; ring)

lemma reach [Excess R] {c τ : ℝ} (pos : 0 < c)
    (ok : ∀ A : Box L, A.band.len = B.band.len → A.age ≤ c → h.Clear A ε)
    (small : B.band.len ≤ τ) :
    (m - ε) * (S₀).rank ≤ Real.exp τ * h.account (U w) :=
  (h.check_frame su vu ok).sharp (h.ready.sound B).infinite pos (h.account_nonneg _) small

end Player

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
