module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active.Reentry
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.ValidAt.Specialized
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Continuity of any local return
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

variable {g : P.Eval p → G} (rule : l.LocalAt p g)
include rule

local notation "f" => t.cross p A B w x y

omit [Ambient R] [T2Space G] [SecondCountableTopology G]

theorem mute (n : Cross p 1 A B x y) (u : MeasurableSet U)
    (u' : MeasurableSet V) (sub : ∀ z ∈ U, z * g e ∈ V) :
    e.gap ((f).push (C A U)) (C B V) = 0 := by
  refine le_antisymm ?_ (e.gap_nonneg (loc B) ..)
  apply (e.gap_mono (loc B)
    ((f).push_mono (h.mono u (u'.preimage (continuous_id.mul_const (g e)).measurable)
      sub)) le_rfl).trans
  rw [e.gap_eq (loc B), sub_nonpos]
  simpa using (rule.cross w e n u').le

variable [EvalRank]

theorem detect (n : Cross p 1 A B x y) (xy : x < y)
    (u : MeasurableSet U) (u' : MeasurableSet V) (sub : ∀ z ∈ Uᶜ, z * g e ∈ Vᶜ)
    (pos : 0 < (haarProb G).real V) :
    0 < e.gap ((f).push (C A U)) (C B Vᶜ) := by
  have valid : l.ValidAt p g := ⟨h.tape,h.label,h.mem,rule⟩
  have q := ((le_add_of_nonneg_right ((r B).gap_nonneg _ _))).trans
    ((r B).gap_sup_inf ((f).push (C A U)) (C B Vᶜ) ((f).push (C A Uᶜ)) (C B Vᶜ))
  rw [← Mor.push_sup,(valid.cell_compl _ _ _ _ u).sup_eq_top,Mor.push_top,(h.cross n).epic.range,
    sup_idem, e.subrank_gap _ ((f).push (C A Uᶜ)),
    h.mute e rule n u.compl u'.compl sub, add_zero] at q
  apply lt_of_lt_of_le _ q
  apply lt_of_lt_of_le _ ((r B).gap_mono (show C B V ≤ ⊤ from le_top) le_rfl)
  rw [Subrank.gap,(valid.cell_compl _ _ _ _ u').inf_eq_bot,e.subrank_bot,sub_zero,
    h.len e u',h.tape.rankS]
  exact mul_pos (mul_pos (lt_max_of_lt_left (sub_pos.mpr xy))
    (mul_pos h.tape.mult_pos B.mass_pos)) pos

theorem tends (n : Cross p 1 A B x y) (xy : x < y) {W : Set G} (hw : W ∈ 𝓝 (g e)) :
    g ⁻¹' W ∈ 𝓝 e := by
  let d (z : G × G) := g e * z.1⁻¹ * z.2
  have cd : Continuous d := (continuous_const.mul continuous_fst.inv).mul continuous_snd
  have nd : d ⁻¹' W ∈ 𝓝 (g e,g e) := (cd.tendsto _) (by simpa [d])
  rw [nhds_prod_eq] at nd
  obtain ⟨_,l₀,_,l₁,prod⟩ := mem_prod_iff.mp nd
  obtain ⟨V,⟨inside,op⟩,shrink⟩ := (nhds_basis_opens _).mem_iff.mp (inter_mem l₀ l₁)
  let U := (· * g e) ⁻¹' V
  have u' := op.measurableSet
  have u : MeasurableSet U := u'.preimage (continuous_id.mul_const (g e)).measurable
  have pos : 0 < (haarProb G).real V := ENNReal.toReal_pos (op.measure_pos _ ⟨_,inside⟩).ne'
    (measure_ne_top _ _)
  have nearby := (Place.Eval.continuous_gap (P.place p) _ _).tendsto e
    (lt_mem_nhds (h.detect (w := 0) e rule n xy u u' (fun _ hz => hz) pos))
  filter_upwards [nearby] with k hk
  change g k ∈ W
  by_contra bad
  exact (ne_of_gt hk) (h.mute k rule n u u'.compl fun z hz hz' => bad (by
    have := prod (a := (z * g e, z * g k)) ⟨(shrink hz).1,(shrink hz').2⟩
    simpa [d,mul_assoc] using this))

theorem continuous : Continuous g := by
  obtain ⟨_,_,_,_,_,_,_,c⟩ := Cadence.bands h.tape.pos p 1 one_pos
    (show logPrime p = 0 + _ by simp) univ_mem univ_mem
  have hd : 0 < 1 * logPrime p * min (Real.exp 0) (Real.exp (logPrime p)) := by
    have := logPrime_pos p
    positivity
  exact continuous_iff_continuousAt.mpr fun e _ => h.tends e rule
    (c _ hd.le le_rfl) (neg_neg_of_pos hd)

end Active

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
