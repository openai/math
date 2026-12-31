module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Contest
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Screen.Projects.Melt
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Skate
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Wake
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Graph
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink.Insert
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Finite trial bound

Finish the argument comparing score differences between paid
and earlier offers to the charge reading at the gate.
-/

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink

open Pair Finset
open scoped Ac

section
variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall S} {y : Hall S}
  {ι : Type} {g : Game x y M ι} {Ω : M} (R : Roster g.d Ω)
  [LengthComplete y.coeff]

/-!
## Koszul cycle on floes

Transfer trial arrows upstairs, pass to the ranges, and use exactness
to read off an alternating score identity.
-/

section

private theorem floe_zero {b : Booth y} {c : Cut b} {j : x.ix} (F : Floe R c j)
    (z : IsZeroA (x.wire j)) : mass b F.obj = 0 := by
  have a : IsZeroA (shot b (R.tgt j)) := by
    refine (R.asm b.box j).ext (fun _ => ?_)
    have zz := y.real.map_isZero ((tLeft (y.wire b.box)).map_isZero z)
    exact (zz.eq_from _).trans (zz.eq_from _).symm
  apply le_antisymm _ ((len _).nonneg _)
  exact ((len _).monic_le (F.mono.monic b.shape.box)).trans_eq ((len _).isZero a)

variable [Finite ι] {r : TicketRun x y ι} {value size : ℝ}

theorem cycle (h : Good g) (hw : Works g Ω r value size)
    {c : Cut r.b} (F : ∀ k, Floe R c (r.plain k)) (test : ∀ l, xTest g Ω r l (c l)) :
    ∑ k ∈ Finset.range r.last, (-1)^k * mark g (F (k+1)).obj = mark g (F 0).obj := by
  choose d hd using fun k =>
    R.transfer (r.edge k) hw.good hw.welcomes (fun l => hw.maps l k)
  let D (l : r.b.Label) k := ((ice r.b).eval l).map (d k)
  let U l k := R.wake (r.b.idx l) (r.plain k) (c.pad l _)
  have le (l k) : (D l k).push (U l k) ≤ U l (k+1) :=
    le_trans ((hd k l).push _).le (R.mono _ _ (pad_preserved _ _ _))
  choose e he using fun k =>
    (F (k+1)).lift hw.good (F k).mono.source ((F k).arrow ≫ₐ d k) (fun l => by
      rw [AF.map_seq, Mor.range_seq, (F k).image]
      exact le l k)

  refine mark_cycle h hw.toTicket (d := e) (fun k => (F k).mono.source) ?_ ?_
  · intro l
    refine (exactOn_iff (e := D l) (fun k => ((ice r.b).eval l).map (F k).arrow)
      (fun k => (F k).mono.monic l) (fun k => by
        dsimp only [D]
        rw [← AF.map_seq, ← AF.map_seq, he])).mp ?_
    simp only [Floe.image]
    refine Saturates.exactOn ?_ (fun k => (hd k l).complex (hd (k+1) l) (hw.complex k)) (le l)
    exact (test l).congr (fun k => R.cost ..) (fun k =>
      (R.cost ..).trans (congrArg rk ((hd k l).push _).symm))
  · exact floe_zero R _ (hw.ends _ (Nat.lt_succ_self _))

end

/-!
## Paid comparison response

An arrow with full kernel pullback induces a positive inclusion of offers.
We compare that inclusion with the floe via a homotopy meet (see `Pair.Screen.Projects.Melt`).
-/

section

section
variable {b : Booth y} {tax : ℝ} {s t : x.ix}

private theorem paid_transfer (tic : Ticket g b tax)
    (step : Step ι s t) (p : Pays g b step) :
    ∃ f : Mor (R.tgt s) (R.tgt t), (ice b).Mono f ∧
      ∀ l, (((ice b).eval l).map f).range =
        R.wake (b.idx l) t (y.wire (b.idx l) ◁ₐ step.f).range := by
  obtain ⟨f,hf⟩ := R.transfer step.f tic.good tic.welcomes (fun l a => (p.kernel l a).ge)
  exact ⟨f, ⟨R.pos _ _, R.pos _ _, fun l => (hf l).monic (p.kernel l)⟩,
    fun l => (hf l).range⟩

variable [Finite ι]

theorem paid_bound (h : Good g) (tic : Ticket g b tax)
    (step : Step ι s t) (p : Pays g b step) :
    |mark g (R.tgt s) - mark g (R.tgt t)| ≤ tax * (g.d.mass b.box t Ω - g.d.mass b.box s Ω) := by
  obtain ⟨f,hf,-⟩ := paid_transfer R tic step p
  rw [← (R.asm _ t).attains, ← (R.asm _ s).attains, abs_sub_comm]
  exact mark_mono h tic hf
end

variable [Finite ι] {r : TicketRun x y ι} {value size : ℝ}

theorem fee (h : Good g) (hw : Works g Ω r value size)
    {k : ℕ} (hk : k < r.last) (F : Floe R r.cut (r.plain (k+1))) :
    |mark g (R.tgt (r.paid k)) - mark g F.obj| ≤ r.tax * feeLeak g Ω r k := by
  obtain ⟨f,hf,e⟩ := paid_transfer R hw.toTicket _ (hw.step k hk)
  have d := hw.good.projects.mono_close hf F.mono h.charge hw.nonneg hw.bound
  erw [e r.b.shape.box, F.image r.b.shape.box, ← R.wake_sup, ← R.cost] at d
  rw [feeLeak, collision, ← (R.asm _ _).attains]
  change _ ≤ _ * (2 * _ - bill g Ω r.cut (r.plain (k+1)) r.b.shape.box - _)
  rw [← Floe.mass (g := g) F, sub_right_comm]
  exact d

end

/-!
## Reading at the gate

Through the gate, both a record and the uncut input can be sent
to their counterpart (respectively the floe and whole offer).
Use the kernel estimate from the literal gate kernel on both.
-/

private theorem ker_le {E : Ac} [Abel E] [Measured E] {Z X A Y : E}
    {i : Mor Z X} {a : Mor X Y} {s : Mor Z A} {m : Mor A Y}
    (hi : i.Monic) (eq : s ≫ₐ m = i ≫ₐ a) : rk s.ker ≤ rk a.ker := by
  have h : rk (i.push s.ker) = rk s.ker := (len _).sb_push_monic hi _
  rw [← h]
  refine rk_mono (Mor.push_le_iff.mpr ?_)
  rw [← Mor.ker_seq, ← eq]
  exact Mor.ker_le_seq ..

variable [Finite ι] [TensorMeasured S] {r : TicketRun x y ι} {value size : ℝ}

theorem gate (h : Good g) (hw : Works g Ω r value size)
    (F : Floe R r.cut (r.plain 0)) :
    |mark g F.obj - mark g (R.tgt (r.plain 0)) - size * value| ≤
      r.tax * gateLeak g Ω r := by
  let U := y.w r.gate.input
  let a : Mor U (R.tgt (r.plain 0)) :=
    visit r.gate.f hw.battery ≫ₐ R.arrow _ Ω
  let cmp := (y.atom r.b.box).run r.gate.input
  obtain ⟨Z,i,hi,val⟩ := hw.reads r.gate.input
  have wU : mass r.b U = len S (y.wire r.b.box ⊗ₒ r.gate.input) :=
    ((len _).iso cmp).symm.trans (h.hall.scale.len_eq _)
  have wZ : mass r.b Z = rk (r.core.pad r.b.shape.box r.gate.input) := by
    have eq : rk (cmp.inv.push ((shot r.b).map i).range) =
        rk (r.core.pad r.b.shape.box r.gate.input) :=
      (congrArg rk (hi.2 _)).trans (h.hall.scale.sb_eq _)
    exact ((len _).rk_monic (hi.1.monic _)).symm.trans
      (((len _).sb_push_monic cmp.inv_monic _).symm.trans eq)

  have ker : rk ((shot r.b).map a).ker ≤ gateKernel g Ω r :=
    (visit_kernel h.hall _ _ _ (R.ker _ _) r.gate.f hw.battery).le
  obtain ⟨s,hs⟩ := F.lift hw.good hi.1.source (i ≫ₐ a) (fun l =>
    le_trans (visit_image h.hall hi l _ r.gate.f hw.battery (hw.core l)) (by
      exact le_iSup (fun m => (R.β (r.b.idx l) _ m).push _) Ω))
  have ks : rk ((shot r.b).map s).ker ≤ gateKernel g Ω r :=
    (ker_le (hi.1.monic _) (m := (shot r.b).map F.arrow) (by
      rw [← AF.map_seq, ← AF.map_seq, hs])).trans ker

  have ea := mark_bound h hw.toTicket hi.1.target (R.pos _ _) a ker
  have es := mark_bound h hw.toTicket hi.1.source F.mono.source s ks
  change mark g Z - mark g U = _ at val
  rw [hw.input] at val
  rw [← val, sub_sub_sub_comm, gateLeak, ← (R.asm _ _).attains, ← wU, ← wZ,
      ← Floe.mass (g := g) F, mul_add]
  exact (abs_sub _ _).trans ((add_le_add es ea).trans_eq (add_comm ..))

end

/-! ## Combining -/

private theorem bridge {n : ℕ} {A B C cost : ℕ → ℝ} {v tax gate : ℝ}
    (a : ∑ k ∈ range n, (-1)^k * A (k+1) = A 0)
    (b : ∑ k ∈ range n, (-1)^k * B (k+1) = B 0)
    (c : ∀ k, k < n → |C k - A (k+1)| ≤ tax * cost k)
    (g : |A 0 - B 0 - v| ≤ tax * gate) :
    |(∑ k ∈ range n, (-1)^k * (C k - B (k+1))) - v| ≤
      tax * (gate + ∑ k ∈ range n, cost k) := by
  have sum : (∑ k ∈ range n, (-1)^k * (C k - B (k+1))) - v =
      (A 0 - B 0 - v) + ∑ k ∈ range n, (-1)^k * (C k - A (k+1)) := by
    simp only [mul_sub, sum_sub_distrib, a, b]
    ring
  rw [sum, mul_add, mul_sum]
  refine (abs_add_le _ _).trans (add_le_add g ((abs_sum_le_sum_abs _ _).trans ?_))
  refine sum_le_sum fun k hk => ?_
  simpa [abs_mul] using c k (mem_range.mp hk)

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M : Type} [GeneralizedBooleanAlgebra M]
  {x : Hall S} {y : Hall S}
  {ι : Type} {g : Game x y M ι} {Ω : M}
  [Finite ι] [TensorMeasured S] {r : TicketRun x y ι} {paired value size : ℝ}

public theorem trial (h : Good g) (hg : Gallery g Ω paired) (hs : Growth g Ω)
    (hw : Works g Ω r value size) :
    |r.fee ^ g.m * paired - factor g * (size * value)| ≤ |factor g| * loss g Ω r := by
  have := h.complete
  obtain ⟨R⟩ := Roster.exists_roster Ω h.hall h.proper h.lifts
  refine skate h hg hs hw (fun j => mark g (R.tgt j))
    (fun j => ⟨_,R.offers j,rfl⟩) (fun tic _ _ step hp => paid_bound R h tic step hp) ?_
  have exists_floe k : Nonempty (Floe R r.cut (r.plain k)) := by
    obtain ⟨Z,m,e⟩ := hw.cut (x.wire (r.plain k))
    exact R.floe hw.toTicket e (hw.y_cut k)
  let F k := (exists_floe k).some
  exact bridge (A := fun k => mark g (F k).obj)
    (B := fun k => mark g (R.tgt (r.plain k)))
    (C := fun k => mark g (R.tgt (r.paid k)))
    (cost := feeLeak g Ω r) (tax := r.tax) (gate := gateLeak g Ω r)
    (cycle R h hw F hw.x_cut)
    (cycle R h hw (fun k => R.bare r.b (r.plain k)) hw.x_bare)
    (fun k hk => fee R h hw hk (F _))
    (gate R h hw (F 0))

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Rink
