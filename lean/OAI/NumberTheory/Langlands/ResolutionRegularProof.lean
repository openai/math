module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.DenseBundles
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTilt
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.IntervalBundle

/-!
# Regularity by propagation through intervals and continuity
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {R S : Arith} {m : Map R S}

theorem Map.strong_of_dense
    (h : ∀ X : R.G, Dense {L : Form X | m.StrongAt L.rep}) : m.Strong := by
  rw [strong_iff_strongAt]
  intro A J x
  have h' : ∀ L : Form A.gen, (m.form L).rep.tiltSup (J.refMap m.g.sub) x = L.rep.tiltSup J x := by
    let s := {L : Form A.gen | (m.form L).rep.tiltSup (J.refMap m.g.sub) x = L.rep.tiltSup J x}
    have hc : IsClosed s := by
      apply isClosed_eq
      · exact (Form.continuous_tiltSup (J.refMap m.g.sub) x).comp
          (m.uniformContinuous_form A.gen).continuous
      · exact Form.continuous_tiltSup J x
    intro L
    refine closure_minimal ?_ hc (h _ L)
    intro M hM
    exact ((m.bundle M.rep).tiltSup_form ..).trans (hM J x)
  specialize h' A.form
  rw [m.form_bundle, Bundle.tiltSup_form, Bundle.tiltSup_form] at h'
  exact h'

theorem isDense_of_dense
    (h : ∀ X : R.G, Dense {L : Form X | Dense {p | L.Rational p}}) : R.IsDense where
  dense A := by
    obtain ⟨M, hm, e⟩ := EMetric.mem_closure_iff.mp (h _ A.form) ⊤ (by simp)
    exact Dense.mono (fun p hp =>
      (A.rational_form _).mp ((Form.rational_iff_of_edist_lt e _).mpr hp)) hm

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

namespace OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Valid

open ArithmeticIntersections Arith

theorem good {C : Ac.{0}} [Tensor C] {S : WireSys C}
    {M : S.ArithModel} {H : M.Resolution} {close} (v : H.Valid close)
    (h : M.Regular) : H.Good close := by
  let := h.complete
  let := h.coherent
  refine ⟨v, v.realizes.coherent, v.realizes.trimmed,
    isDense_of_dense fun Y => (v.generates.dense Y).mono ?_,
    Map.strong_of_dense fun Y => (v.generates.dense Y).mono ?_⟩ <;>
    rintro L ⟨X,hL⟩ <;>
    obtain ⟨B,i,p,hi,hp⟩ := ((H.bundle X).interval_iff L.rep).mp (by rw [L.form_rep]; exact hL)
  · exact Bundle.dense_of_epic (A := L.rep) (B := B)
      (Bundle.dense_of_monic (v.realizes.dense h X) hi.monic) hp
  · have : H.realize.KeepsAt B := (v.realizes.keepsAt h X).satMono hi
    exact (this.epic hp).strongAt v.cutExact

end OAI.NumberTheory.Langlands.WireSys.ArithModel.Resolution.Valid
