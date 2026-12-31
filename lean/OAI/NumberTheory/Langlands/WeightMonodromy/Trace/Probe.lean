module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Trace.RankRead
public import OAI.NumberTheory.Langlands.PNT.PNTDensity
import OAI.NumberTheory.Langlands.FRep.Uniqueness
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.Order
import OAI.NumberTheory.Langlands.FRep.TestJordan

/-!
# Gram probes: spanning and trace readout
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Trace

open _root_.Filter

noncomputable section

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]
variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime]
variable {X V : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {Y : FRep (QpBar p') (AbsGal F)} {ι' : AlgClosure ℚ →+* QpBar p'}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

variable {S : Set (FinPlace F)}

/-- Indices of probe family. -/
abbrev Query (S : Set (FinPlace F)) := S × Polynomial (AlgClosure ℚ)

namespace Expansion

variable (c : Expansion X)

/-- Test rank vector on constituents. -/
def probe (ι : AlgClosure ℚ →+* QpBar p) (t : Query S) (i : c.I) : ℚ :=
  c.test ι t.1 t.2 i

theorem probe_one (v : S) (i) :
    c.probe ι (v, 1) i = c.wt i := by
  simp [probe, test, FRep.testRank_one]

theorem bound_mem (hb : Bound X β) {v} (hx : X.BigGood v)
    (i : c.I) (t) (ht : t ∈ (c.U i).aFrobRoots v) : t ∈ Set.range ι :=
  hb.mem hx t (Multiset.mem_of_le ((c.embeds i).roots_le _) ht)

theorem gram (t u : Query S) :
    c.probe ι t ⬝ᵥ c.probe ι u =
      (c.chorus c.mult).gram ι t.1 u.1 t.2 u.2 := by
  rw [Chorus.gram, Nat.cast_sum]
  simp_rw [Nat.cast_mul]
  exact (c.sum_supp c.mult (fun i => c.probe ι t i * c.probe ι u i)
    (fun i hi => (c.mult_ne i hi).elim)).symm

open Submodule

private theorem span_of_dot {I T : Type} [Fintype I] {a : T → I → ℚ}
    (h : ∀ z, (∀ t, a t ⬝ᵥ z = 0) → z = 0) : span ℚ (Set.range a) = ⊤ := by
  classical
  rw [← dualAnnihilator_eq_bot_iff, eq_bot_iff]
  intro φ hφ
  let z i := φ (Pi.single i 1)
  have eval x : x ⬝ᵥ z = φ x := by
    conv_rhs => rw [← LinearMap.sum_single_apply _ x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold z
    rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [mem_dualAnnihilator] at hφ
  have hz := h z fun t => (eval _).trans (hφ (a t) (subset_span (Set.mem_range_self t)))
  rw [Submodule.mem_bot]
  exact LinearMap.ext fun x => by rw [← eval, hz, dotProduct_zero]; rfl

theorem probe_span [PNT.FrobeniusDensity] (hb : Bound X β)
    (hS : S ∈ degreeOne F) (hx : ∀ v ∈ S, X.BigGood v) :
    span ℚ (Set.range (c.probe (S := S) ι)) = ⊤ := by
  classical
  refine span_of_dot fun z hz => ?_
  have hz' : ∀ i, (z i : QpBar p) = 0 := by
    apply FRep.coeff_zero_of_aFrobTrace c.U
      (fun i => (c.traceOK i).isContinuous) c.simple c.pair
    filter_upwards [hS] with v hv
    obtain ⟨w, hw⟩ := (FRep.eventually_testRead_dot _ ι c.U (c.bound_mem hb (hx v hv)) z 0
      (fun f => (hz (⟨v, hv⟩, f)).symm)).exists
    rw [map_zero, map_zero] at hw
    exact hw.symm
  exact funext fun i => Rat.cast_eq_zero.mp (hz' i)

variable (d : Expansion Y)

theorem probe_dot (G : Gram) (hx : ∀ v ∈ S, X.BigGood v) (hy : ∀ v ∈ S, Y.BigGood v)
    (h : Match ι ι' E β (degreeOne F) X.char Y.char)
    (t u : Query S) :
    c.probe ι t ⬝ᵥ c.probe ι u = d.probe ι' t ⬝ᵥ d.probe ι' u := by
  rw [← c.char_mult, ← d.char_mult] at h
  rw [gram, gram]
  rw [G.eq (c.chorusOK _) (d.chorusOK _) h.matches_chorus
    (c.chorusGood _ (hx _ t.1.property)) (d.chorusGood _ (hy _ t.1.property))
    (c.chorusGood _ (hx _ u.1.property)) (d.chorusGood _ (hy _ u.1.property))]

theorem pair_virtual (hbx : Bound X β) (hby : Bound Y β)
    (v : S) (hx : X.BigGood v) (hy : Y.BigGood v)
    {i z} (h : ∀ f, c.probe ι (v, f) i = d.probe ι' (v, f) ⬝ᵥ z) :
    ∃ t, (c.U i).char v.val.aFrob = ι t ∧ (d.chorus z).char v.val.aFrob = ι' t := by
  classical
  obtain ⟨w, hw, hw'⟩ := ((FRep.eventually_testRead _ _ ι (c.bound_mem hbx hx i)).and
    (FRep.eventually_testRead_dot _ ι' d.U (d.bound_mem hby hy) z _ h)).exists
  rw [char_chorus]
  exact ⟨_, hw.symm, hw'.symm⟩

theorem pair_single (hbx : Bound X β) (v : S) (hx : X.BigGood v)
    {i j} (h : ∀ f, c.probe ι (v, f) i = d.probe ι' (v, f) j) :
    ∃ t, (c.U i).aFrobTrace v = ι t ∧ (d.U j).aFrobTrace v = ι' t :=
  FRep.pair_aFrobTrace_of_roots
    (FRep.sameJordan_of_testRank
      (c.U i) v.val.aFrob (d.U j) v.val.aFrob ι ι' (c.bound_mem hbx hx i)
      fun f => Nat.cast_injective (R := ℚ) (h f)).roots

end Expansion

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Trace
