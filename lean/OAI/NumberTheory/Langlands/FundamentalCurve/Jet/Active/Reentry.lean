module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active.Pitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Mix.SpModel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars

/-!
# Local label displacement from a pitch criterion on matches
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G}


namespace Active

open MeasureTheory.Langlands

variable [Ambient R] [T2Space G] [SecondCountableTopology G]
variable {p : Nat.Primes} (h : Active l p) (e : P.Eval p)
include h

variable {A B : Box L} {w x y : ℝ} {a b c d : Profile G}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "S" A:arg => t.S A w
local notation:max "K" A:arg => P.reduce p x y (Bundle.obj (t.S A w))
local notation:max "sp" A:arg => P.sp p x y (t.S A w)
local notation:max "F" A:arg => l.spSlotK p A w x y

local notation:max "C" A:arg => l.spCell p A w x y
local notation:max "loc" A:arg => Place.isLocal_reduce (P.place p) x y (Bundle.obj (t.S A w))
local notation:max "r" A:arg => e.subrank (Place.isLocal_reduce (P.place p) x y
    (Bundle.obj (t.S A w)))

open _root_.MeasureTheory

variable {U V : Set G}


omit [T2Space G] [SecondCountableTopology G] [Ambient R] in
theorem mono (u : MeasurableSet U) (u' : MeasurableSet V) (sub : U ⊆ V) :
    C A U ≤ C A V := by
  have := h.good
  exact (s).sp_mono x y _ (h.label.cell_mono _ _ u u' sub)

omit [T2Space G] [SecondCountableTopology G] in
theorem flash (u : MeasurableSet U) :
    F A (A.bar u) = C A Uᶜ :=
  congrArg _ (h.label.slot_bar_self h.tape _ _ u)

variable [EvalRank]

omit [T2Space G] [SecondCountableTopology G] [Ambient R] in
theorem len (u : MeasurableSet U) :
    r A (C A U) = width x y * (S A).rank * (haarProb G).real U := by
  have := h.good
  rw [mul_assoc, ← h.label.rank A w u]
  exact e.len_sp s x y (S A) _

section

omit [Ambient R]
variable (A w x y)

theorem close (u : MeasurableSet U) {ε : ℝ} (pos : 0 < ε) :
    ∃ V, IsClosed V ∧ V ⊆ U ∧
      e.gap (C A U) (C A V) ≤ ε ∧ e.gap (C A Vᶜ) (C A Uᶜ) ≤ ε := by
  let μ := haarProb G
  let k := width x y * (S A).rank
  have hk : 0 ≤ k := by
    dsimp only [k]
    rw [h.tape.rankS]
    exact mul_nonneg (le_max_right ..) (mul_nonneg h.tape.mult_pos.le A.mass_pos.le)
  have pk : 0 < k + 1 := by positivity
  have pd : 0 < ε / (k + 1) := div_pos pos pk
  obtain ⟨V,sub,closed,q⟩ := u.exists_isClosed_lt_add (μ := μ)
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr pd).ne'
  have u' := closed.measurableSet
  have bound : k * (μ.real U - μ.real V) ≤ ε := by
    have i := ENNReal.toReal_mono (by finiteness) q.le
    rw [ENNReal.toReal_add (measure_ne_top μ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal pd.le] at i
    calc _
      _ ≤ (k+1) * (ε/(k+1)) :=
        (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.mpr i) hk).trans
          (mul_le_mul_of_nonneg_right (by linarith) pd.le)
      _ = _ := mul_div_cancel₀ _ pk.ne'
  refine ⟨V,closed,sub,?_,?_⟩
  · rw [← e.subrank_gap (loc A), Subrank.gap_of_ge _ (h.mono u' u sub),
      h.len e u,h.len e u',← mul_sub]
    exact bound
  · rw [← e.subrank_gap (loc A), Subrank.gap_of_ge _ (h.mono u.compl u'.compl (Set.compl_subset_compl.mpr sub)),
      h.len e u'.compl,h.len e u.compl,← mul_sub, measureReal_compl u',measureReal_compl u]
    simpa using bound
end

variable {g : P.Eval p → G}
variable (hm : ∀ e z z', Match l p e z z' → z⁻¹ * z' ∈ Subgroup.zpowers (pitch p (g e)))
include hm

omit [Ambient R] [T2Space G] [SecondCountableTopology G] [EvalRank] in
theorem blind {j : ℤ} (u : IsClosed U) (u' : IsClosed V)
    (band : B.band = A.band.shift (j * logPrime p))
    (disj : ∀ z ∈ U, z * g e ^ j ∉ V) :
    ∀ z ∈ tsupport (A.bar u.measurableSet), ∀ z' ∈ tsupport (B.bar u'.measurableSet),
      ¬Match l p e z z' := by
  intro z hz z' hz' hit
  obtain ⟨lo,n⟩ := Cadence.trace A _ hz
  obtain ⟨hi,n'⟩ := Cadence.trace B _ hz'
  rw [u.closure_eq] at n
  rw [u'.closure_eq,Cadence.label (h.tape.lt_logPrime p) band lo hi (hm _ _ _ hit)] at n'
  exact disj _ n n'

variable [SpCylAPI]

theorem away (u : MeasurableSet U) :
    e.gap (C A U ⊓ C A Uᶜ) ⊥ = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add ?_) (e.gap_nonneg (loc A) ..)
  intro ε pos
  obtain ⟨I,i,iU,ci,_⟩ := h.close e A w x y u (half_pos pos)
  obtain ⟨J,j,jU,cj,_⟩ := h.close e A w x y u.compl (half_pos pos)
  have q := h.unmatched e (identity (A := A) (x := x) (y := y) (w := w))
    (Box.bar_le_profile i.measurableSet.compl) le_rfl
    (Box.bar_le_profile j.measurableSet.compl) le_rfl (by
      rw [Cadence.sub_bar A i.measurableSet,Cadence.sub_bar A j.measurableSet]
      apply h.blind (j := 0) e hm i j (by simp [FBand.shift_zero])
      intro z inz inz'
      simpa using jU inz' (by simpa using iU inz))
  rw [Subrank.common,h.bot,h.flash,h.flash,compl_compl,compl_compl,
    Mor.aid_pull,Mor.aid_pull,bot_sup_eq, e.subrank_gap] at q
  apply (e.gap_triangle (loc A) _ (C A I ⊓ C A J) _).trans
  rw [q, add_zero, zero_add]
  refine (le_add_of_nonneg_left ((r A).gap_nonneg _ _)).trans
    (((r A).gap_sup_inf ..).trans ?_)
  exact (add_le_add ci cj).trans_eq (add_halves _)

local notation "f" => t.cross p A B w x y

theorem return_gap {k} (n : Cross p k A B x y) (u : MeasurableSet U) :
    e.gap ((f).push (C A ((· * g e ^ k) ⁻¹' U))) (C B U) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add ?_) (e.gap_nonneg (loc B) ..)
  intro ε pos
  obtain ⟨I,i,iU,ci,_⟩ := h.close e A w x y (u.preimage
    (continuous_id.mul_const (g e ^ k)).measurable) (half_pos pos)
  obtain ⟨J,j,jU,_,cj⟩ := h.close e B w x y u.compl (half_pos pos)
  rw [compl_compl] at cj
  have q := h.unmatched e (h.cross (w := w) n)
    (Box.bar_le_profile i.measurableSet.compl) le_rfl
    (c := 0) bot_le (Box.bar_le_profile j.measurableSet) (by
      rw [Cadence.sub_bar A i.measurableSet,tsub_zero]
      exact h.blind e hm i j n.1 (fun _ inz inz' => jU inz' (iU inz)))
  rw [Subrank.common,h.bot,h.top,h.flash,h.flash,compl_compl,
    Mor.pull_top,inf_top_eq,bot_sup_eq,e.subrank_gap,
    ← e.gap_gc (loc A) (loc B)] at q
  refine (e.gap_triangle (loc B) _ ((f).push (C A I)) _).trans ?_
  rw [zero_add,← add_halves ε]
  apply add_le_add ((e.gap_push (loc A) (loc B) ..).trans ci)
  apply (e.gap_triangle (loc B) _ (C B Jᶜ) _).trans
  rwa [q,zero_add]

theorem localAt : l.LocalAt p g where
  disjoint M t' x y _ _ u := by
    symm
    refine Mix.eq_local ((v).isLocal_reduce ..) bot_le (fun e => ?_)
    have q := h.away (A := M) (w := t') (x := x) (y := y) e hm u
    rw [Place.Eval.gap,inf_bot_eq,sub_eq_zero] at q
    exact q.symm
  cross {k M N} u _ _ _ e n hu := by
    have q := h.return_gap (w := u) e hm n hu
    rw [e.gap_eq ((v).isLocal_reduce ..),sub_eq_zero] at q
    exact q

end Active

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
