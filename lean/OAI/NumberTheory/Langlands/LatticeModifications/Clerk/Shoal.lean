module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Splashes
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Loft
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Raft
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Apex

/-! Landing cost estimate. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

open Cube
variable {D : ℕ} {Y : Fin D → I → Tokens} {E G : Battery M}
variable (A : Vtx D → I → Tokens) (o : ∀ b, StepOp (Y b) E)

omit [Serre.Available] in
/-- Readout of tooth cost on last layer. -/
lemma peak (P R : Vtx D → Plate L) (i : I) (X : Vtx D → Tokens) :
    (L i).ν (tooth o P R i X D) =
      (L i).ν (((P ⊤).wr i (X ⊤) (E i)).defect
        ((R ⊤).wr i (X ⊤) (E i) ⊔
          Finset.univ.sup fun b => (o b).push (P (fore b)) i (X (fore b)) (X ⊤))) := by
  rw [tooth, apex_cost]
  have h (b : Fin D) :
      spoke L o i X _ _ (climax b).edge = (o b).spin L i (X (fore b)) (X ⊤) := by
    rw [spoke, index_climax]
  simp only [h]
  rfl

abbrev bridge (L : Lamps M) (r : PIT.Station I) (G : Battery M)
    (A : Vtx D → I → Tokens) (o : ∀ b, StepOp (Y b) E) (b : Fin D) :=
  haul L r G (o b) (A (fore b)) (A ⊤)

variable (good : ∀ i, (L i).Good) {m c} (sale : Sale r G m c)
include good sale

/-- Bound paid before boosting ⇒ fused ν estimate
for the landing obstruction. -/
lemma peak_price (P R : Vtx D → Plate L) {ε}
    (le : ∀ᶠ i in r.U.f,
      c * ((L i).ν (tooth o P R i (fun v => A v i) D) / r.unit m i) ≤ ε) :
    (room r L).ν ((heard r (rider G E (A ⊤)) (P ⊤)).defect
      (heard r (rider G E (A ⊤)) (R ⊤) ⊔
        Finset.univ.sup fun b => (bridge L r G A o b).push
          (heard r (rider G E (A (fore b))) (P (fore b))))) ≤ ENNReal.ofReal ε := by
  let a (b : Fin D) (i : I) := (o b).push (P (fore b)) i (A (fore b) i) (A ⊤ i)
  have g (b : Fin D) : (bridge L r G A o b).push
      (heard r (rider G E (A (fore b))) (P (fore b))) = loft r G (a b) :=
    (loft_push r G good ..).symm
  simp only [g]
  rw [← loft_net r G good, ← loft_heard r G good, ← loft_heard r G good,
      ← loft_sup r G good]
  apply sale.cost_le good
  filter_upwards [le] with i h
  rw [peak] at h
  exact h

omit good sale [Serre.Available] in
private lemma thin_cost {α : Type} {l : Filter α} (s : α → ENNReal) (m : α → ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in l, s t ≤ ENNReal.ofReal (ε * m t)) :
    Tendsto (fun t => s t / ENNReal.ofReal (m t)) l (𝓝 0) := by
  apply tendsto_order.2
  refine ⟨fun _ g => (not_lt_of_ge bot_le g).elim, ?_⟩
  intro b hb
  obtain ⟨e, he, eb⟩ := exists_between hb
  have nt := (lt_of_lt_of_le eb le_top).ne
  have ep := ENNReal.toReal_pos he.ne' nt
  filter_upwards [h _ ep] with t g
  refine lt_of_le_of_lt ?_ eb
  apply ENNReal.div_le_of_le_mul
  rw [ENNReal.ofReal_mul ep.le, ENNReal.ofReal_toReal nt] at g
  exact g

variable {A o}

open Worth

/-- Taking the Picker limit last, the negligible Splash cost
ensures actual landing. w is number of chips at cube base;
by levels, prices at predecessors and target are as required. -/
lemma Splashes.lands {T : Scope Ω} {k d j f w} (s : Splashes Q T k d j f w m A o)
    {n : ℕ} (chain : w + D = n + 1) :
    Lands Q T k d j (n • f) ((n + 1) • f) (bridge L r G A o) := by
  have pos (t) : 0 < mass Ω (T.mask k t) := T.cell_pos _
  apply thin_cost
  intro ε he
  have obs := ((show Tendsto _ _ _ from s).const_mul c)
  rw [mul_zero] at obs
  have ev := obs.eventually (ge_mem_nhds he)
  apply (show ∀ᶠ _ in T.R.U.f, _ from ev).mono
  intro t h
  let p := tax (D := D) Q T k d j f w t
  have est : ∀ᶠ i in r.U.f, c * ((L i).ν
      (tooth o (p false) (p true) i (fun v => A v i) D) / r.unit m i) ≤
      ε * mass Ω (T.mask k t) := by
    filter_upwards [h] with i g
    rw [← div_le_iff₀ (pos t), mul_div_assoc]
    exact g
  have pred (b : Fin D) : w + level (fore b) = n := by
    have := below_level b
    omega
  have e := peak_price A o good sale _ _ est
  simp only [p, tax, top_level, pred, chain] at e
  exact e

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
