module

public import OAI.NumberTheory.Langlands.FundamentalCurve.PressMark.Hear
import OAI.NumberTheory.Langlands.FundamentalCurve.Refrain.Chorus
import OAI.NumberTheory.Langlands.Splits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Subdividing invariant regular profiles using chorus -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.PressMark

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {W : WireClass R}
    {l : t.Label G} {s : Sample P G}

namespace Acoustic

open _root_.MeasureTheory TimeGroup
variable {T : HStage R W} {K : Subgroup (TimeGroup G)} {V : Set (TimeGroup G)}
    {act : TimeGroup G → Point T.H → Point T.H}
    (h : Acoustic T l s K V act) {a b c : Profile G} {w : ℝ}

open Refrain
variable [Finite K]

omit [CompactSpace G] in
private lemma chorus_eq (i : ∀ z ∈ K, a.right z = a) : chorus K a = a := by
  apply chorus_induction K a (· = a) i
  rintro _ rfl _ rfl; simp

include h

private lemma regular (ok : l.SlotOK w a) : l.Regular (chorus K a) :=
  chorus_induction K a l.Regular
    (fun z _ => ((h.base.theory h.lamp.widths).right ok z).regular)
    (fun _ r _ => r.sup h.base.label h.base.tape)

lemma divide (ab : Step l K w a b) (D : Profile G → Profile G → Prop)
    (refl : ∀ a, Step l K w a a → D a a)
    (trans : ∀ a b c, Step l K w a b → Step l K w b c → D a b → D b c → D a c)
    (small : ∀ z ∈ tsupport (b-a), ∃ U ∈ 𝓝 1, ∃ k : ℝ, 0 < k ∧
      ∀ c d, Step l K w c d →
        Jet.Skein (d-c) U k ((z * ·) '' (K : Set (TimeGroup G))) → D c d) :
    D a b := by
  have ea := chorus_eq ab.lo_inv
  have eb := chorus_eq ab.hi_inv
  have ma := (Profile.mass_le_mass ab.le).trans_lt ab.broad
  have ok : l.SlotOK w a := ⟨h.base.firm _ ab.lo, .inl ma⟩
  have step {c d} (i : l.SlotOK w c) (j : l.SlotOK w d) (cd : c ≤ d) (db : d ≤ b) :
      Step l K w (chorus K c) (chorus K d) :=
    ⟨chorus_mono K cd,h.regular i,h.regular j,
      fun _ => chorus_inv K c,fun _ => chorus_inv K d,
      (Profile.mass_le_mass ((chorus_mono K db).trans_eq eb)).trans_lt ab.broad⟩
  rw [← ea, ← eb]
  apply (h.base.slot_splits h.base.firm w).step ok ⟨h.base.firm _ ab.hi,.inl ab.broad⟩ ab.le
    (fun c => D (chorus K a) (chorus K c)) (refl _ (step ok ok le_rfl ab.le))
  intro z hz
  obtain ⟨U,hu,k,hk,q⟩ := small z hz
  refine ⟨_, (continuous_id'.mul continuous_const).continuousAt.preimage_mem_nhds
    (show U ∈ 𝓝 (z*z⁻¹) by simpa using hu),k,hk,?_⟩
  intro c d i j ac cd db supp low pc
  have p := step i j cd db
  exact trans _ _ _ (step ok i ac (cd.trans db)) p pc (q _ _ p (chorus_skein K ⟨supp,low⟩))

end Acoustic

end OAI.NumberTheory.Langlands.FundamentalCurve.PressMark
