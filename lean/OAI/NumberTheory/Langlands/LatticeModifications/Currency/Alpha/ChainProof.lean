module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha.Chains
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.WelcomeAPI
import OAI.NumberTheory.Langlands.LatticeModifications.AssemblyBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Lace
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Outgoing
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recognize
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Meter
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Graph
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Roster.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Warm.Ski
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Propagating discrepancies through tests

Here is the proof for `Chains`, an intermediate lemma. One way to show
that two readings of X observations agree is to show agreement on a generating
set: here we prove the **relations** one can use (alternating sums through
test chains; additivity through batches). We do not address the agreement
itself or generation. The assumptions are abstract.

Setup: a deal (Y,X) of halls, with masks for contact (think: sets of offsets
for two geometric observations to interact). The deal specifies kernels on
pairs of "wires". An X observation gives:

1. an Euler function on the X category (alternating lengths over shifts);
2. an object of the Y category to evaluate the Y charge on: a target
   offered at this mask. Here an offer carries maps whose observations
   satisfy an assembly property for those kernels. We can also go
   backwards (swap the deal).

**Claim** (`chainLaw` below). Pass to both halls of finite batches
and work with any fixed mask. Given a linear form on functions and a Y
charge, take (2) read by that charge minus (1) read by that form.
The difference is additive over batches and in the nullspace of all
alternating test sums (`Marches`). See `ChainLaw` for hypotheses.

* X reading respects tests (`euler_marches`): the Euler functions do.
  Coverage provides finite support in the shift direction and additivity
  over batches (`../../Exchange/Party/Meter`). A good booth provides a presentation with
  laced complexes of observations: at each test term k there's a long
  exact row in the shift direction, splitting that term between consecutive
  auxiliaries k and k+1. Take Euler sums by splitting through ranks
  (propagating finite support). Telescope over k.
* Y reading: we have **one** good Y booth with completeness. Thus we have
  a good positive grid there, satisfying Welcomes for subobject generation.
  In particular this enables graph lifting (`../../Exchange/Rink/Graph`). Hence any two
  offered targets for the same X observation are isomorphic (`offer_iso`).
  Also, we can form offers by direct sum (`sum_right` and BatchLifts),
  so this reading is additive too (`votes_total`).
* To check it respects an X test, transfer the test to the offered
  objects in Y. In more detail:
  - From X to cost statements on wire data (`square`, `sends`, `funds`,
    via `../../Exchange/Warm/Ski` and braid). Test edges between X wires compose to zero
    successively. Further, fix a Y observation; tensor with its wire.
    The arrows now preserve deal kernels. At each test term, whole-space
    mask cost is bounded by incoming + outgoing range costs (just outgoing
    in term zero). The reason: the swapped deal gives a positive X object,
    on which the test evaluates to an exact chain. This determines costs as
    lengths and ranks through assembly calculus.
  - Now reverse (`vote_test`). Pick a roster assigning offers in Y for all
    X observations. From test edges obtain maps between these objects by
    `../../Exchange/Rink/Roster/Transfer` (again graph lifting). They give an exact chain on each
    Y booth view: the costs that gave the inequalities now compute lengths
    and ranks here too, forcing exactness. Past the end of the test
    the views are zero by the same comparison (`overrun`, by equality
    of masses).
  - Split that chain by actual triangles on the Y side (`../../Pair/Grid/GridSplit`).
    Evaluate the charge and take alternating sum (`charge_cycle`).
-/

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha

open CategoryTheory.Langlands

open Pair
open scoped Ac

universe u

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x y : Hall.{u} S} {M : Type} [GeneralizedBooleanAlgebra M]
  {d : Deal y x M} {bank : Bank S}

/-! ## Euler sums: splitting a long exact row into ranks -/

section

open Function

variable {φ χ : ℤ → ℝ}

abbrev short (φ : ℤ → ℝ) : Prop := (support φ).Finite

def alt (φ : ℤ → ℝ) : ℝ := ∑ᶠ j, (-1 : ℝ) ^ j * φ j

lemma alt_shift (φ) : alt (fun j => φ (j + 1)) = -alt φ := by
  unfold alt
  rw [← finsum_neg_distrib]
  refine Eq.trans ?_ (finsum_comp_equiv (Equiv.addRight (1 : ℤ)))
  apply finsum_congr
  intro j
  change _ = -((-1 : ℝ) ^ (j + 1) * φ (j + 1))
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

lemma alt_add (h : short φ) (k : short χ) :
    alt (φ + χ) = alt φ + alt χ := by
  simp only [alt, Pi.add_apply, mul_add]
  exact finsum_add_distrib (h.subset (support_mul_subset_right ..))
    (k.subset (support_mul_subset_right ..))

lemma shorter (h : short φ) (lo : ∀ j, 0 ≤ χ j) (hi : ∀ j, χ j ≤ φ j) :
    short χ :=
  h.subset fun j hj e => hj (((hi j).trans_eq e).antisymm (lo j))

lemma row {z x z' : ℤ → ℝ} (hz : short z) (hx : short x)
    (f g h : ℤ → ℝ)
    (nf : ∀ j, 0 ≤ f j) (ng : ∀ j, 0 ≤ g j) (nh : ∀ j, 0 ≤ h j)
    (fg : f + g = x) (gh : g + h = z')
    (hf : h + (fun j => f (j + 1)) = (fun j => z (j + 1))) :
    short z' ∧ alt x = alt z + alt z' := by
  subst x z'
  have shift (φ) (s : short φ) : short (fun j => φ (j + 1)) :=
    s.preimage (Equiv.addRight (1 : ℤ)).injective.injOn
  have sf := shorter hx nf (fun j => le_add_of_nonneg_right (ng j))
  have sg := shorter hx ng (fun j => le_add_of_nonneg_left (nf j))
  have sh := shorter ((congrArg short hf).mpr (shift z hz)) nh
    (fun j => le_add_of_nonneg_right (nf _))
  refine ⟨(sg.union sh).subset (support_add ..), ?_⟩
  rw [alt_add sf sg, alt_add sg sh]
  have e := congrArg alt hf
  rw [alt_add sh (shift f sf), alt_shift, alt_shift] at e
  linarith

lemma alternating_sum {N : ℕ} (x z : ℕ → ℝ) (lo : z 0 = 0) (hi : z N = 0)
    (split : ∀ k, x k = z k + z (k + 1)) :
    ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * x k = 0 := by
  have e k : (-1 : ℝ) ^ k * x k =
      (-1 : ℝ) ^ k * z k - (-1 : ℝ) ^ (k + 1) * z (k + 1) := by
    rw [split, pow_succ]
    ring
  simp_rw [e]
  rw [Finset.sum_range_sub' (fun k => (-1 : ℝ) ^ k * z k), lo, hi,
    mul_zero, mul_zero, sub_self]

lemma parade {E : Ac.{0}} [Abel E] [Measured E] {X : ℕ → ℤ → E}
    {d : ∀ k, Mor (X k 0) (X (k + 1) 0)} {n : ℕ}
    (hl : Laced n X d) (hs : ∀ k, HasFiniteSupport (fun j => len E (X k j))) :
    ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k *
      (∑ᶠ j, (-1 : ℝ) ^ j * len E (X k j)) = 0 := by
  obtain ⟨L, lo, hi⟩ := hl
  let x k j := len E (X k j)
  let z k j := len E (L.Z k j)
  have left : z 0 = fun _ => 0 := funext fun j => (len E).isZero (lo j)
  have right : z (n + 1) = fun _ => 0 :=
    funext fun j => (len E).isZero (hi _ (by omega) j)
  have step k (s : short (z k)) :
      short (z (k + 1)) ∧ alt (x k) = alt (z k) + alt (z (k + 1)) :=
    row s (hs k) (fun j => (len E).rk (L.f k j)) (fun j => (len E).rk (L.g k j))
      (fun j => (len E).rk (L.h k j))
      (fun _ => (len E).rk_nonneg _) (fun _ => (len E).rk_nonneg _) (fun _ => (len E).rk_nonneg _)
      (funext fun j => (len E).rk_add (L.fg k j))
      (funext fun j => (len E).rk_add (L.gh k j))
      (funext fun j => (len E).rk_add (L.hf k j))
  have sz k : short (z k) := by
    induction k with
    | zero => rw [left]; exact hasFiniteSupport_zero
    | succ k ih => exact (step k ih).1
  exact alternating_sum (fun k => alt (x k)) (fun k => alt (z k))
    (by simp [left, alt]) (by simp [right, alt]) (fun k => (step k (sz k)).2)

end

/-! ## X: the Euler readings respect tests -/

section

open Function

lemma batch (h : x.batch.Covers) (b : Batch x) (A : x.cat) :
    b.atom.euler A = ∑ᶠ i, (x.atom (b.term i)).euler A := by
  cases b with
  | sum a => exact Exchange.Party.euler_pack h a A
  | unit i => exact (finsum_unique (fun _ : Unit => (x.atom i).euler A)).symm

def shifted {C : TriCat.{0}} (A : C) : Tower C :=
  ⟨C.shift A, C.susp_shift A⟩

lemma euler_alternates (h : x.Covers)
    {g : Booth x} (hg : g.Good) (t : g.shape.Test) :
    ∑ k ∈ Finset.range (g.shape.last t + 1),
      (-1 : ℝ) ^ k • (x.atom (g.idx (g.shape.atTerm t k))).euler = 0 := by
  obtain ⟨F, hF⟩ := hg.projects.exists_sound
  funext A
  let B := F.proj.obj A
  have eq i : (fun j => len x.coeff (obs (x.view (g.idx i)) A j)) =
      (fun j => len x.coeff (obs (F.screen.view i) B j)) :=
    funext fun j => (len x.coeff).iso (F.obsCompare i A j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Atom.euler, Pi.zero_apply]
  rw [← parade (hF.model.laced t (shifted B))]
  · refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) ?_
    exact finsum_congr fun j => congrArg (_ * ·) (congrFun (eq _) j)
  · intro k
    apply (congrArg HasFiniteSupport (eq _)).mp
    obtain ⟨s, hs⟩ := Exchange.Party.window_span h (g.idx (g.shape.atTerm t k)) A
    refine s.finite_toSet.subset fun j hj => ?_
    by_contra e
    exact hj ((len _).isZero (hs j e))

theorem euler_marches (h : x.batch.Covers) (f : (x.cat → ℝ) →ₗ[ℝ] ℝ) :
    ∃ β, Marches β ∧ ∀ b : Batch x, f b.atom.euler = total β b := by
  let β i := f (x.atom i).euler
  have eq (b : Batch x) : f b.atom.euler = total β b := by
    let := Fintype.ofFinite b.Ix
    have row : b.atom.euler = ∑ i, (x.atom (b.term i)).euler := by
      funext A
      rw [batch h, Finset.sum_apply, finsum_eq_sum_of_fintype]
    rw [row, map_sum, total, finsum_eq_sum_of_fintype]
  refine ⟨β, fun g hg t => ?_, eq⟩
  have e := congrArg f (euler_alternates h hg t)
  rw [map_sum, map_zero] at e
  simp_rw [← eq]
  simp only [map_smul, smul_eq_mul] at e
  exact e

theorem view_tail {g : Booth x} (hg : g.Good) (t : g.shape.Test)
    {k : ℕ} (hk : g.shape.last t < k) (A : x.cat.ac) :
    IsZeroA (x.view (g.idx (g.shape.atTerm t k)) A) := by
  obtain ⟨F, hF⟩ := hg.projects.exists_sound
  apply IsZeroA.of_iso _ ((F.compare _).app A)
  let B := F.proj.obj (x.cat.unpack A)
  obtain ⟨L, -, hz⟩ := hF.model.laced t (shifted B)
  change IsZeroA (F.screen.view _ (F.cat.pack B))
  rw [← F.cat.shift_zero B]
  exact (L.f_epic k 0 (hz _ (by omega) _)).cancel.mp
    (((hz k hk 0).eq_from _).trans ((hz k hk 0).eq_from _).symm)

end

/-! ## X: the cost of the outgoing range pays for exactness -/

section

open Exchange Rink Warm

variable (g : Booth x) (t : g.shape.Test)

abbrev spot (k) := g.idx (g.shape.atTerm t k)

variable {g} (hg : g.Good) (hd : d.Good bank)
include hg

lemma pass (k) :
    Bus.Edge (x.bus (spot g t k)) (x.bus (spot g t (k + 1))) (g.edge t k) (g.move t k) :=
  fun a => hg.edge a t k

lemma passes (Z) (pos : ∀ i, (x.atom i).Pos Z) :
    ExactChain (fun k => (g.move t k).app Z) :=
  hg.projects.good.tests (fun _ => pos _) t

theorem square (hx : x.Good) (k) : g.edge t k ≫ₐ g.edge t (k + 1) = 0 :=
  Warm.square (pass t hg) (passes t hg) hx k

include hd

theorem sends (i ω k) : (y.wire i ◁ₐ g.edge t k).Sends
    (d.ker i (spot g t k) ω) (d.ker i (spot g t (k + 1)) ω) :=
  send_sends _ _ (tBraid _ _).hom_epic (sends_of_bus hd.swap (pass t hg k) i ω)
    rfl rfl (tBraid_nat _ _)

theorem funds (i Ω) :
    Party.Funded Ω (fun k => d.ker i (spot g t k)) (fun _ => ⊤)
      (fun k => y.wire i ◁ₐ g.edge t k) := by
  refine send_funded (fun _ => (tBraid _ _).hom)
    (funded (pass t hg) (passes t hg) hd.swap i)
    (fun _ _ => rfl) (fun _ => ?_) (fun _ => tBraid_nat _ _)
  rw [Mor.push_top]
  exact Mor.epic_iff_range.mp (tBraid _ _).hom_epic

/-- After the last step of the test, the transferred value has zero views.
Both slots compute the same mass on the offer. -/
theorem overrun {k} (hk : g.shape.last t < k) {Ω}
    {s : d.OfferAt (spot g t k)} (hs : d.Offered Ω s) (i) :
    IsZeroA (y.view i s.tgt) := by
  obtain ⟨u, hu⟩ := hd.swap_lifts i Ω
  exact Measured.faithful _ ((hs.assembly i).attains.trans
    ((hu.assembly (spot g t k)).attains.symm.trans
      ((len x.coeff).isZero (view_tail hg t hk u.tgt))))

end

/-! ## Y: unicity, then alternating sum on a roster of offers -/

section

open Exchange Exchange.Rink

variable {b : Booth y} (hb : b.Good) (hw : (ice b).Welcomes)
  {Ω : M} {ψ : y.cat → ℝ}

lemma match_pair {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C]
    {V X Y : C} {K : M → Sb V} {μ : M → ℝ} {f : M → Mor V X} {g : M → Mor V Y}
    (hf : Assembly Ω K μ f) (hg : Assembly Ω K μ g) :
    ∃ e : IsoA X Y, ∀ ω, f ω ≫ₐ e.hom = g ω := by
  have h := hf.extend hg.toContrib
  have k := hg.extend hf.toContrib
  refine ⟨⟨Mor.extendFamily f g, Mor.extendFamily g f, hf.ext ?_, hg.ext ?_⟩, h⟩
  · intro ω
    rw [← Mor.seq_assoc, h, k, Mor.seq_aid]
  · intro ω
    rw [← Mor.seq_assoc, k, h, Mor.seq_aid]

include hb hw

/-- The contact target (at a fixed mask and fixed opposite observation)
is unique up to isomorphism: each view is uniquely generated by an assembly,
and graph lifting assembles the isomorphisms. -/
theorem offer_iso [LengthComplete y.coeff] {j} {u v : d.OfferAt j}
    (hu : d.Offered Ω u) (hv : d.Offered Ω v) :
    Nonempty (IsoA u.tgt v.tgt) := by
  have h : (ice b).Good := hb.projects.good
  have X : (ice b).Pos u.tgt := fun _ => hu.pos _
  have Y : (ice b).Pos v.tgt := fun _ => hv.pos _
  choose e he using fun l =>
    match_pair (hu.assembly (b.idx l)) (hv.assembly (b.idx l))
  refine (graph_lift h hw X Y u.arrow v.arrow (fun l => (e l).hom)
    (fun _ => hb.pos _) ?_ ?_).elim fun a ha =>
    ⟨(h.conservative (f := a) X Y fun l => ha l ▸ (e l).hom_isIso).iso⟩
  · intro l S hS
    exact (hu.assembly _).generates S fun ω => (Mor.range_seq_le ..).trans (hS ω)
  · intro l ω
    apply ((y.atom (b.idx l)).run _).hom_isIso.cancel_left.mp
    exact (Mor.seq_assoc _ _ _).symm.trans (he l ω)

omit hb hw in
lemma charge_cycle (h : (ice b).Good) (hc : IsCharge ψ)
    {A : ℕ → y.cat.ac} {δ : ∀ k, Mor (A k) (A (k + 1))}
    (hA : ∀ k, (ice b).Pos (A k)) (hp : (ice b).Pointwise δ)
    {N : ℕ} (hz : ∀ l, IsZeroA ((ice b).eval l (A N))) :
    ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * ψ (y.cat.unpack (A k)) = 0 := by
  obtain ⟨Z, i, p, lo, hZ, ht, -⟩ := h.split hA hp
  refine alternating_sum _ (fun k => ψ (y.cat.unpack (Z k))) ?_ ?_ (fun k => hc (ht k).ext)
  · exact hc.isZero (h.detect (hZ _) fun l => ((ice b).eval l).map_isZero lo)
  · refine hc.isZero (h.detect (hZ _) fun l => ?_)
    exact (h.short (ht N) (hZ _) (hZ _) l).monic.cancel.mp
      (((hz l).eq_to _).trans ((hz l).eq_to _).symm)

omit hb hw in
lemma exact_top {C : Ac.{0}} [Abel C] [Measured C]
    {A : ℕ → C} (δ : ∀ k, Mor (A k) (A (k + 1)))
    (hz : ∀ k, δ k ≫ₐ δ (k + 1) = 0)
    (h : Saturates (fun k => rk (⊤ : Sb (A k))) (fun k => rk ((δ k).push ⊤))) :
    ExactChain δ := by
  rw [← exactOn_iff (e := δ) (fun k => aid _) (fun k => (Mor.IsIso.aid _).monic)
    (fun k => by simp)]
  simp only [Mor.range_aid]
  exact h.exactOn hz fun _ => le_top

/-- Apply the charge to a chain of offered readings. -/
theorem vote_test (hd : d.Good bank) (hc : IsCharge ψ)
    (R : Roster d Ω) {g : Booth x} (hg : g.Good) (t : g.shape.Test) :
    ∑ k ∈ Finset.range (g.shape.last t + 1),
      (-1 : ℝ) ^ k * ψ (y.cat.unpack (R.tgt (g.idx (g.shape.atTerm t k)))) = 0 := by
  have := hd.left_complete
  choose δ hm using fun k =>
    R.transfer (g.edge t k) hb hw fun l ω => Mor.sends_iff_pull.mp (sends t hg hd _ ω k)
  refine charge_cycle (δ := δ) hb.projects.good hc (fun k => R.pos _ b) ?_
    (fun l => overrun t hg hd (Nat.lt_succ_self _) (R.offers _) (b.idx l))
  intro l
  refine exact_top _
    (fun k => (hm k l).complex (hm _ l) (square t hg hd.right k)) ?_
  refine Saturates.congr (funds t hg hd (b.idx l) Ω) (fun k => ?_) (fun k => ?_)
  · rw [R.cost, R.wake_top]
    rfl
  · rw [R.cost, ← (hm k l).push, R.wake_top]
    rfl

end

/-! ## Additivity under batching and conclusion -/

section

variable {Ω : M} {ψ : y.cat → ℝ}

open Exchange.Rink

-- Compare ../../../BiproSum; avoid extra imports here.
lemma charge_bipro {C : TriCat.{0}} {χ : C → ℝ} (hc : IsCharge χ)
    {I : Type} [Finite I] (T : I → C.ac) :
    χ (C.unpack (bipro T)) = ∑ᶠ i, χ (C.unpack (T i)) := by
  let P (I : Type) : Prop := ∀ [Finite I] (T : I → C.ac),
    χ (C.unpack (bipro T)) = ∑ᶠ i, χ (C.unpack (T i))
  refine Finite.induction_empty_option (P := P) ?_ ?_ ?_ I T
  · intro J I e ih _ T
    let : Finite J := Finite.of_equiv I e.symm
    rw [← hc.iso (bipro.reindex T e).untri, ih]
    let := Fintype.ofFinite I
    let := Fintype.ofFinite J
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
    exact e.sum_comp (fun i => χ (C.unpack (T i)))
  · intro _ T
    rw [← hc.iso (BiproData.empty T).iso.untri, finsum_of_isEmpty]
    exact hc.zero
  · intro I _ ih _ T
    rw [← hc.iso (BiproData.option T (biproData _)).iso.untri,
      finsum_eq_sum_of_fintype, Fintype.sum_option,
      ← finsum_eq_sum_of_fintype, ← ih]
    exact hc (C.biprod_tri _ _).ext

/-- Termwise sum construction extracted from this project's
`Pair.Deal.Lifts.batchR` (`../../Pair/BatchLifts`), recording also its exact target. -/
lemma sum_right (he : y.real.Exact) (shift : LinearShift y.cat)
    {I : Type} [Finite I] (g : I → x.ix) (u : ∀ i, d.OfferAt (g i))
    (hu : ∀ i, d.Offered Ω (u i)) :
    ∃ s : d.batchR.OfferAt (Batch.sum g), s.tgt = bipro (fun i => (u i).tgt) ∧
      d.batchR.Offered Ω s := by
  let W := fun j => x.wire (g j)
  let T := fun j => (u j).tgt
  let f (ω) : Mor (y.w (bipro W)) (bipro T) :=
    bipro.lift fun j => y.w.map (bipro.proj W j) ≫ₐ (u j).arrow ω
  refine ⟨⟨_, f⟩, rfl, fun i => Atom.Pos.at_bipro shift (fun j => (hu j).pos i), ?_⟩
  intro i
  let src := ((tLeft (y.wire i)).seq y.real).mapBipro (biproData W)
  let tgt := (y.view i).mapBipro (biproData T)
  have eq : (fun ω => y.real.sub (d.batchR.ker i (Batch.sum g) ω)) =
      (fun ω => meet fun j => (src.proj j).pull (y.real.sub (d.ker i (g j) ω))) := by
    funext ω
    change y.real.sub (meet _) = _
    rw [sub_meet he]
    refine congrArg (meet ·) (funext fun j => ?_)
    exact he.sub_pull _ _
  rw [eq]
  refine biproAssembly src tgt (fun j => (hu j).assembly i) ?_
  intro ω j
  unfold Atom.output
  change (((y.atom i).run (bipro W)).hom ≫ₐ (y.view i).map (f ω)) ≫ₐ
    (y.view i).map (bipro.proj T j) = _
  unfold f
  rw [Mor.seq_assoc, ← AF.map_seq, bipro.lift_proj, AF.map_seq, ← Mor.seq_assoc]
  exact (congrArg (· ≫ₐ (y.view i).map ((u j).arrow ω))
    ((y.atom i).compare.natural (bipro.proj W j)).symm).trans (Mor.seq_assoc _ _ _)

theorem votes_total (hd : d.Plays bank) (hc : IsCharge ψ)
    {w : Booth y.batch} (hw : w.Good) (h : (ice w).Welcomes) :
    ∃ α, Marches α ∧
      ∀ (b : Batch x) {v : d.batch.OfferAt b}, d.batch.Offered Ω v →
        ψ (y.cat.unpack v.tgt) = total α b := by
  have := hd.batch.left_complete
  choose u hu using fun i => hd.valid.lifts i Ω
  let α (i) := ψ (y.cat.unpack (u i).tgt)
  suffices H : ∀ (b : Batch x) {v : d.batch.OfferAt b}, d.batch.Offered Ω v →
      ψ (y.cat.unpack v.tgt) = total α b by
    refine ⟨α, fun g hg t => ?_, H⟩
    obtain ⟨R⟩ := Roster.exists_roster Ω hd.batch.left hd.batch.toProper hd.batch.lifts
    rw [← vote_test hw h hd.batch hc R hg t]
    refine Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (H _ (R.offers _)).symm
  intro b v hv
  have he := hd.left.good.scale.exact
  cases b with
  | unit i =>
    rw [total_unit]
    exact hc.iso (offer_iso hw h hv ((hu i).batch he)).some.untri
  | sum g =>
    obtain ⟨s, e, hs⟩ :=
      sum_right he hd.left.shift g _ fun i => hu (g i)
    have ha : ψ (y.cat.unpack v.tgt) = ψ (y.cat.unpack s.tgt) :=
      hc.iso (offer_iso hw h hv (hs.batchL he)).some.untri
    rw [ha, e, charge_bipro hc]
    rfl

lemma total_sub (α β : x.ix → ℝ) (b : Batch x) :
    total (α - β) b = total α b - total β b := by
  let := Fintype.ofFinite b.Ix
  simp only [total, finsum_eq_sum_of_fintype, Pi.sub_apply, Finset.sum_sub_distrib]

lemma Marches.sub {α β : x.ix → ℝ} (ha : Marches α) (hb : Marches β) :
    Marches (α - β) := by
  intro g hg t
  simp only [total_sub, mul_sub, Finset.sum_sub_distrib]
  rw [ha g hg t, hb g hg t, sub_self]

public theorem chainLaw [WelcomeAPI] : ChainLaw.{u} where
  discrepancy Ω f hd hy hc := by
    obtain ⟨w, hw, h⟩ := hy
    have := hd.batch.left_complete
    obtain ⟨α, ha, A⟩ := votes_total (Ω := Ω) hd hc hw (WelcomeAPI.welcomes hw.projects h)
    obtain ⟨β, hb, B⟩ := euler_marches hd.right.covers f
    exact ⟨α - β, ha.sub hb, fun b v hv => by rw [total_sub, B, A _ hv]⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Currency.Alpha
