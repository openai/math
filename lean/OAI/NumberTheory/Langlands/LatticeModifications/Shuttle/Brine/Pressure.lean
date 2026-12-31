module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine.Boiled
public import OAI.NumberTheory.Langlands.DG.ArrowDiag
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Steam continuity

Given arrow Ride. Loss at each object of source sea is
target price cost of the arrow there.
For probes of the source sea:
Loss at zero of the high cut of Y is small if losses at certain
finitely many nonnegative evaluations of Y are small.
Uniform in the ride if destination fare bounded.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine

open _root_.CategoryTheory DG Filter Topology Probe Stem

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
variable {I : Type} {U : UFrame I} [RoofLaw] [BUP.Law] [U.CI]
variable [PricingAPI] {b c : Bay U}

abbrev brim (r : b.Ride c arrow) (d : ι → ℕ) :=
  loopRide r.low (Probe.shape ℚ d)

abbrev port (r : b.Ride c arrow) (d : ι → ℕ) (i : arrow.Obj) :=
  brim r d ⋙ (vert (Probe.cat ℚ d c.sea) i).h

abbrev loss (r : b.Ride c arrow) (V : b.sea.Obj) :=
  c.price.cost (r.low.ob V).arr

variable {z : ι → ℂ} {X Y : Diag (Probe.shape ℚ d) b.sea}

omit [Fintype ι] [PricingAPI] in
lemma port_eq (r : b.Ride c arrow) (i : arrow.Obj) :
    port r d i = (trolley r i d).h :=
  loop_vert ..

omit [Fintype ι] [PricingAPI] in
lemma cost_point (r : b.Ride c arrow) (X : Diag (Probe.shape ℚ d) b.sea) (x) :
    loss r (X.ob (corner d x)) =
      c.price.mass ((Probe.tests ℚ d c.sea x).obj
        ((Probe.cat ℚ d c.sea).triCat.coneObj ((brim r d).obj X).arr)) := by
  let T := (brim r d).obj X
  let v := vert c.sea (corner d x)
  have tc : ((v.post arrow).obj T).arr = v.h.map T.arr :=
    v.post_arm T arrow.arrow_gen
  have tv : (v.post arrow).obj T = r.low.ob (X.ob (corner d x)) :=
    congrArg (fun F => CategoryTheory.Functor.obj F X) (loop_point r.low _ _)
  rw [loss, ← tv, tc]
  exact c.price.mass_iso ((eval_exact ℚ d c.sea x).coneObj T.arr).some

variable [FundingAPI] [ComparisonAPI] [LossAPI] [b.Coins]

-- Keep nested diagram-category defeq inexpensive.
set_option backward.isDefEq.lazyProjDelta false in
lemma pressure (c : Bay U) [c.Coins] (hz : z ∈ upper) {p : ℝ} {f : X ⟶ Y}
    (l : Leg (boiling b d z).toCuts p f) (K : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset (ι → ℚ)) (δ : ℝ), (∀ x ∈ s, 0 ≤ x) ∧ 0 < δ ∧
      ∀ (r : b.Ride c arrow), Fare r true K →
      (∀ x ∈ s, loss r (Y.ob (corner d x)) ≤ δ) →
        loss r (X.ob (corner d 0)) ≤ ε := by
  let P := boiling c d z
  let k := (gauge d).lift (gauge d) z z * max 0 K
  let g := gauge d
  have fund := funded d (seaPrice c) hz
  obtain ⟨e,e0,ee⟩ := fund.eval_mass hz 0
  obtain ⟨η,η0,h⟩ :=
    wear (complete d (seaPrice b) z).regular l P k (div_pos he e0)
  let s := g.tests z 1 1 1
  let R := g.recover z 1 1 1
  have Rp : 0 < R := g.recover_pos ..
  have pos : 0 < η / R := by positivity
  refine ⟨s, _, ?_, pos, ?_⟩
  · intro x hx i
    have a := (abs_lt.mp (fund.near 1 one_pos one_pos x hx i)).1
    rw [Pi.one_apply] at a
    exact_mod_cast (show (0 : ℝ) ≤ x i by linarith)
  intro r fcost small
  have cheap : P.cost ((brim r d).obj Y).arr ≤ η := by
    nth_rw 1 [show η = R * (η / R) by field_simp]
    exact fund.recover 1 one_pos one_pos _ pos.le
      fun x hx => (cost_point r Y x).symm.trans_le (small x hx)
  have racks (i) : Rack (boiling b d z) P (port r d i) :=
    by rw [port_eq]; exact trolleyRack r i hz
  have k' : ∀ Z, P.mass ((port r d true).obj Z) ≤ k * (boiling b d z).mass Z := by
    rw [port_eq]
    exact fare_bound hz fcost
  have cold := h (racks false) (racks true) k' ((brim r d).obj X).arr _
    (arrow.naturality ((brim r d).map f)) cheap
  rw [cost_point]
  exact (ee _).trans ((le_div_iff₀' e0).mp cold)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Brine
