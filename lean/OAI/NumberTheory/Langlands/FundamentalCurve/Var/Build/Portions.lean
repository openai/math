module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.IssueCheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Frame.Debits
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Length

/-!
# Portion accounting
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]

open MatrixVolume

omit [Serre.Available] in
private lemma bounded {M : ModeAlg} {r} (h : Ripe M r) (i : Tick) (j : ℕ) (hj : j < i.n) :
    0 ≤ exitLength M.a (M.strip r) i.n j ∧ exitLength M.a (M.strip r) i.n j ≤ 1 := by
  have hp : Pos (M.strip r) := h.1
  have hl : PSD (1 - M.strip r) := h.2
  exact ⟨(exitLength_pos hp _ hj).le, (exitLength_mono M.a_pos.le hp hl hj).trans (by simp)⟩

namespace Stamp

variable {x : Stamp T} {u : Portion T.M}

lemma inside (h : (meter T).InRange x u) : Inside x.chip.layout (pass u) := by
  intro i j hj
  change j < spread x.chip.many i at hj
  change Covers x.chip.full _
  rcases u with r | ⟨a,b⟩
  · obtain ⟨m,rp⟩ := h
    change x.chip.many = true at m
    rw [m] at hj
    have l := bounded rp i j hj
    unfold chip
    rw [Chip.full, (x.many m).1]
    exact ⟨_,_,_,_,rfl,rfl,le_rfl,l⟩
  · obtain ⟨m,l⟩ := h
    rw [Chip.full, paid m]
    exact ⟨_,_,_,_,rfl,rfl,l⟩

lemma due (h : (meter T).InRange x u) :
    ∀ᶠ i in later, ∀ j < spread x.chip.many i,
      Frame.Due (x.chip.w i) (pass u i j) (u.size i.n j) := by
  rcases u with r | ⟨a,b⟩
  · obtain ⟨m,rp⟩ := h
    change x.chip.many = true at m
    rw [m]
    exact Eventually.of_forall fun i j hj ↦
      ⟨_,_,le_rfl,(bounded rp i j hj).1,.inl rfl,rfl,(sub_zero _).symm⟩
  · obtain ⟨m,l,o,_⟩ := h
    exact ((x.indiv m).2.1.eventually (eventually_ge_atTop b)).mono
      fun _ e _ _ ↦ ⟨_,_,l,o,.inr e,rfl,rfl⟩

lemma receipt (h : (meter T).InRange x u) :
    x.pin.board.Receipt ((meter T).check x u).map (fun i _ ↦ pass u i) := by
  rw [check_pass]
  exact x.pin.slot.receipt (inside h)

lemma split {r} (m : x.chip.many = true) (rp : Ripe T.M r) :
    len _ ((meter T).split x r).code = T.M.det r * x.chip.bonus := by
  rw [mul_comm]
  have hp : Pos (T.M.strip r) := rp.1
  exact x.pin.slot.length_check
    (receipt (u := .inl r) ⟨m,rp⟩)
    (Chip.yield_many m (fun i j hj ↦ (bounded rp i j hj).1) (fun i j hj ↦ (bounded rp i j hj).2)
      (fun i ↦ prod_exitLength hp T.M.a i.npos))

variable {a b : ℝ}

lemma window (h : (meter T).InRange x (.inr (a,b))) :
    len _ ((meter T).window x a b).code = b - a ∧ ((meter T).window x a b).map.Epic := by
  have r := receipt h
  refine ⟨?_, r.ep⟩
  obtain ⟨m,l,o,_⟩ := h
  obtain ⟨e,w,_⟩ := x.indiv m
  exact (x.pin.slot.length_check r (Chip.yield_single m w l o)).trans (by rw [e,one_mul])

lemma nested (h : (meter T).InRange x (.inr (a,b)))
    {s t} (l : a ≤ s) (m : s ≤ t) (r : t ≤ b) :
    ∃ f, ((meter T).window x a b).map ≫ₐ f = ((meter T).window x s t).map := by
  have g : (meter T).InRange x (.inr (s,t)) := by
    obtain ⟨p,i,_,k⟩ := h
    exact ⟨p,i.trans l,m,r.trans k⟩
  exact (receipt h).factor (receipt g) (Eventually.of_forall (x.pin.slot.bill_mono
    (fun _ _ _ ↦ ⟨_,_,_,_,rfl,rfl,l,m,r⟩)))

end Stamp
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
