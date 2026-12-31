module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Cadence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.PrimeBasic

/-!
# Extracting a pitch match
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


omit [SecondCountableTopology G]

variable [SpCylAPI]

omit [T2Space G] [Ambient R] in
theorem closed :
    IsClosed {w : ℝ × ℝ | ∃ k : G × G, Match l p e
      (Multiplicative.ofAdd w.1,k.1) (Multiplicative.ofAdd w.2,k.2)} := by
  have := h.good
  let E := (ℝ × ℝ) × (G × G)
  let X (w : E) : TimeGroup G := (Multiplicative.ofAdd w.1.1,w.2.1)
  let Y (w : E) : TimeGroup G := (Multiplicative.ofAdd w.1.2,w.2.2)
  have cx : Continuous X := continuous_fst.fst.prodMk continuous_snd.fst
  have cy : Continuous Y := continuous_fst.snd.prodMk continuous_snd.snd
  have k : IsClosed {w | Match l p e (X w) (Y w)} := by
    simp only [Match, Set.ofPred_forall]
    refine isClosed_iInter fun C => isClosed_iInter fun Z => isClosed_iInter fun test =>
      isClosed_eq ?_ continuous_const
    obtain ⟨_,q⟩ := test
    exact continuous_iff_continuousAt.mpr fun w => e.tendsto_tanDist_of_tendsto s C
      ((q.continuous.comp cx).tendsto w) ((q.continuous.comp cy).tendsto w)
  convert isClosedMap_fst_of_compactSpace _ k using 1
  ext
  simp [Set.mem_image,X,Y]
  rfl

variable [EvalRank]

theorem find {f : Mor (K A) (K B)} (link : Link l f) (xy : x < y) :
    ∃ z z', Match l p e z z' ∧ z.1.toAdd ∈ Cadence.Closed A ∧ z'.1.toAdd ∈ Cadence.Closed B := by
  by_contra! bad
  have q := h.unmatched e link (a := 0) bot_le le_rfl (c := 0) bot_le le_rfl (by
    rw [tsub_zero,tsub_zero]
    intro z hz z' hz' hm
    exact bad z z' hm (Cadence.trace A _ hz).1 (Cadence.trace B _ hz').1)

  have zb : (0 : Profile G) ≤ B.profile := bot_le
  rw [Subrank.common, h.top,h.bot,top_inf_eq,bot_sup_eq,
      Subrank.gap_of_ge _ (f.pull_mono (h.anti zb)),
      e.sub_epic _ ((v).isLocal_reduce ..) link.epic,
      h.sub e zb le_rfl,tsub_zero,Box.mass_profile] at q
  exact (mul_pos (show 0 < width x y from lt_max_of_lt_left (sub_pos.mpr xy))
    (mul_pos h.tape.mult_pos B.mass_pos)).ne' q

theorem find_times (j : ℤ) {u u' : ℝ} (eq : u' = u + j * logPrime p) :
    ∃ k : G × G, Match l p e (Multiplicative.ofAdd u,k.1) (Multiplicative.ofAdd u',k.2) := by
  apply (h.closed e).closure_subset (a := (u,u'))
  rw [mem_closure_iff_nhds]
  intro S' n
  rw [nhds_prod_eq] at n
  obtain ⟨_,m,_,m',sub⟩ := mem_prod_iff.mp n
  obtain ⟨A,B,lo,hi,_,_,_,cross⟩ := Cadence.bands h.tape.pos p j one_pos eq m m'
  have hd : 0 < 1 * logPrime p * min (Real.exp u) (Real.exp u') := by
    have := logPrime_pos p
    positivity
  obtain ⟨z,z',hm,az,bz⟩ := h.find e (h.cross (w := 0) (cross _ hd.le le_rfl)) (neg_neg_of_pos hd)
  exact ⟨(z.1.toAdd,z'.1.toAdd),sub ⟨lo az,hi bz⟩,(z.2,z'.2),hm⟩

theorem pitch_match : ∃ g z, Match l p e z (z * pitch p g) := by
  obtain ⟨⟨a,b⟩,hm⟩ := h.find_times e 1 (show logPrime p = 0 + _ by simp)
  exact ⟨a⁻¹ * b,(1,a), by simpa [pitch]⟩

end Active

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
