module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Dress
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster

/-!
# Course prices on a round; end of Party proof
-/

public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

variable {g} [GeneralizedBooleanAlgebra M]
variable {τ : Type} [Finite τ] {dim : τ → ℕ} {p : Panel dim} {b : Budget}
  {W : Type} [AddCommGroup W] [Module ℝ W]
  {D : Course W (Box p b)} {Ω : M}
  {c : Collar W} {area n value error : ℝ} {r : Chain x ι}
  {m : BoothCuts y p} {gate : Gate (r.plain 0 r.base)}
  (h : Round g D Ω c area n value error r m gate)
  (P : Price y.cat)

section block

variable (D)

omit [Finite τ] [AddCommGroup W] [Module ℝ W] in
private theorem js_eq [Fintype (Box p b)] (u : UnitWeights D) :
    D.js = Finset.univ := Finset.eq_univ_of_forall fun j => (u j).1

private theorem block (u : UnitWeights D) (f : W → ℝ) (n : ℝ) :
    D.block n f = ∑ᶠ j, f (n • D.v j) := by
  let := Fintype.ofFinite (Box p b)
  simp only [Course.block,js_eq D u,fun j => (u j).2, one_mul,
    finsum_eq_sum_of_fintype]

private theorem block_mul (u : UnitWeights D) (q : Box p b → ℝ) (f : W → ℝ)
    (z n : ℝ) (eq : ∀ j, q j = z * f (n • D.v j)) :
    (∑ᶠ j, q j) = z * D.block n f := by
  let := Fintype.ofFinite (Box p b)
  simp only [block D u,eq,finsum_eq_sum_of_fintype, Finset.mul_sum]

variable {I : Type} [Finite I]

private theorem block_layer (u : UnitWeights D)
    (total : Box p b → ℝ) (term : I → Box p b → ℝ)
    {f : W → ℝ} {z count n : ℝ} (card : count = Nat.card I)
    (eq : ∀ j, total j = ∑ᶠ i, term i j)
    (each : ∀ i j, term i j = z * f (n • D.v j)) :
    (∑ᶠ j, total j) = z * count * D.block n f := by
  let := Fintype.ofFinite I
  apply block_mul D u
  intro j
  simp only [eq, each, card, finsum_eq_sum_of_fintype, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  ring

private theorem block_mul_le (u : UnitWeights D) (q : Box p b → ℝ) (f : W → ℝ)
    (z n : ℝ) (each : ∀ j, q j ≤ z * f (n • D.v j)) :
    (∑ᶠ j, q j) ≤ z * D.block n f := by
  let := Fintype.ofFinite (Box p b)
  simp only [block D u, finsum_eq_sum_of_fintype, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => each j

private theorem block_layer_le (u : UnitWeights D)
    (total : Box p b → ℝ) (term : I → Box p b → ℝ)
    {f : W → ℝ} {z count n : ℝ} (card : count = Nat.card I)
    (eq : ∀ j, total j = ∑ᶠ i, term i j)
    (each : ∀ i j, term i j ≤ z * f (n • D.v j)) :
    (∑ᶠ j, total j) ≤ z * count * D.block n f := by
  let := Fintype.ofFinite I
  apply block_mul_le D u
  intro j
  rw [eq, finsum_eq_sum_of_fintype]
  exact (Finset.sum_le_sum fun i _ => each i j).trans_eq (by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card, Nat.card_eq_fintype_card]
    ring)

end block

omit [GeneralizedBooleanAlgebra M] in
theorem spike {pos : ι → ℂ} {w : W} {z : ℝ}
    {i k : x.ix} {m : Mosaic y p} {f : Mor (x.wire i) (x.wire k)}
    (h : Spike g D Ω area n pos w z m f) (unit : UnitWeights D) :
    ∃ i' k' : x.batch.ix, ∃ step : Step ι i' k', ∃ booth : Booth y.batch,
      step.pos = pos ∧ step.weight = 1 ∧
      Ticket g.batch booth (D.T / n ^ g.m) ∧ Pays g.batch booth step ∧
      g.batch.d.mass booth.box k' Ω = area * D.ordinary n w ∧
      g.batch.d.mass booth.box i' Ω = area * D.paid n w z := by
  obtain ⟨P,tic⟩ := h.ticket
  refine ⟨_,_,simple pos f,m.booth b P,rfl,rfl,tic,pays_simple g pos m b P f h.step,
    block_mul D unit _ _ _ _ ?_, block_mul D unit _ _ _ _ ?_⟩
  · exact h.plain
  · exact h.paid

section low

include h

private theorem low (f : r.I 0 → ℝ) : (∑ᶠ i, f i) = f r.base := by
  have := h.low
  let : Unique (r.I 0) := ⟨⟨r.base⟩, fun _ => Subsingleton.elim ..⟩
  simp [finsum_eq_sum_of_fintype]
  exact congrArg f (Subsingleton.elim ..)

end low

local notation "t" => dress h P
local notation "tilesBox" => tiles m.mosaic b Panel.Label.box

private theorem lap (tic : Ticket g.batch (t).b (D.T / n ^ g.m))
    (calm : Calm g Ω) (good : y.batch.Good) (cover : x.batch.Covers)
    (unit : UnitWeights D) :
    Lap g.batch D c Ω t area n value where
  works := dressed h P tic calm good cover
  tax := rfl
  fee := rfl
  last := rfl
  whole := by
    apply (biproLen (biproData (fun j => y.wire (tilesBox j)))).trans
    rw [Course.whole, block D unit]
    exact finsum_congr h.whole
  core := by
    apply (facets_fans m.mosaic b m.core .box).rank.trans
    rw [Course.core, block D unit]
    exact finsum_congr h.exact_cost
  base :=
    block_mul D unit _ _ _ _ fun j =>
      (low h _).trans (h.base j)
  bill_base := by
    apply (payY g Ω calm tilesBox (facets_fans m.mosaic b m.cut .box)
      (pack (r.plain 0))).trans_le
    exact block_mul_le D unit _ _ _ _ fun j =>
      (payX g (r.plain 0) Ω calm _ _).trans_le ((low h _).trans_le (h.bill_base j))
  paid k hk := by
    exact block_layer D unit _
      (fun i j => g.d.mass (tilesBox j) (r.paid k i) Ω)
      (h.high k hk) (fun _ => rfl) (h.paid k)
  bill_high k hk := by
    apply (collideY g Ω calm tilesBox (facets_fans m.mosaic b m.cut .box)
      ((t).step k).f).trans_le
    exact block_layer_le D unit _
      (fun i j => collision g Ω (r.step k i) (tilesBox j) (m.cut (face j)))
      (h.high k hk)
      (fun _ => collideX g (r.paid k) Ω calm (r.plain (k+1)) (r.step k) _ _)
      (h.bill_high k)

include h in
theorem round_party [TensorMeasured S]
    {bank : Bank S} (good : g.batch.d.Good bank) (cover : x.batch.Covers)
    (unit : UnitWeights D) :
    ∃ run : TicketRun x.batch y.batch ι,
      Lap g.batch D c Ω run area n value ∧ gateKernel g.batch Ω run ≤ error := by
  obtain ⟨P,tic⟩ := h.ticket
  have calm : Calm g Ω := tendsto_cost good Ω
  exact ⟨dress h P, lap h P tic calm good.left cover unit,
    (loss_pack g Ω tilesBox (r.plain 0) r.base gate).le.trans h.loss⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
