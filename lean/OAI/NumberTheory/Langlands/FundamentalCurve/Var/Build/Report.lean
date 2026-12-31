module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Broadcast
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Beam


/-!
# Reports
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Filter Topology
open scoped Analysis.Langlands.Frobenius MatrixVolume.BlockNorm

variable {R : Arith}
open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}
variable {T : System t}
variable [Ready t] [Serre.Available.{0}]
variable {A B : Shape} {ι κ : Type}
variable (m n : Machine (palette T))

variable (f : A.pos ↪ m.A.pos) (E : World R clock)

abbrev cabin (i) := R.ofN ((ferry m E).rep i)

def response (p : Pulse T A) (i) : (cabin m E i).Cut :=
  (p.echo m f i).tensor ⊤

lemma core_response (p : Pulse T A) (i) :
    t.s.Core _ (response m f E p i) := by
  rw [response, Sb.tensor_top]
  exact Ready.valid.act.core_tRight (p.core_echo m f i) (R.neutral_ofN _)

def jobs (J : Folio (marks m E)) (i) : List (MaskJob (cabin m E i)) :=
  J.map fun j ↦ ⟨j.1.1,j.1.2,R.nGen.sub (j.2 i)⟩

namespace Bid

def reading (b : Bid T A) (J : Folio (marks m E)) (i) :=
  (T.d i).den (b.w i) (cabin m E i) (response m f E b.pulse i) (jobs m E J i)

lemma start (b : Bid T A) (i) :
    b.reading m f E [] i = liftSail (b.signal m f i) (gen E i) :=
  ((T.d i).screen_sail Ready.valid (b.chip.pos i).le (x := vesselSpace m i)
    (y := .leaf (R.ofN (E.rep i))) (fun _ ↦ R.neutral_ofN _) (fun _ ↦ R.neutral_ofN _)
    _ (b.pulse.core_echo m f i)).symm

namespace Win
variable {b : Bid T A} (w : b.Win)

abbrev report (J) :=
  (meter T).run (scene T) m (w.pin.plug f) (Folio.label J (target m E))

lemma recording (J : Folio (marks m E))
    (h : ∀ j ∈ J, 0 ≤ j.1.1 ∧ j.1.1 ≤ j.1.2 ∧ j.1.2 ≤ b.v) :
    Audit (w.path m E) (b.reading m f E J) ((tAssoc ..).hom.pull (w.report m f E J)) := by
  induction J with
  | nil =>
    change Audit _ _ ((tAssoc ..).hom.pull (sail ((scene T).link m (w.addon m f)) E))
    rw [sail_take, funext (b.start m f E)]
    exact (w.audit m f).liftSail _ _ E
  | cons j J ih =>
    change Audit _ _ ((tAssoc ..).hom.pull (w.report m f E J ⊓
      covers (target m E j.2) (w.check j.1.1 j.1.2)))
    rw [Mor.pull_inf, covers_take]
    rw [List.forall_mem_cons] at h
    exact w.audit_window m E h.1.1 h.1.2.1 h.1.2.2 (ih h.2) _

lemma report_limit (J : Folio (marks m E)) (h : J.Fits b.v) :
    Tendsto (fun i ↦ rk (b.reading m f E J i)) later (𝓝 (rk (w.report m f E J))) := by
  have t := (w.recording m f E J h.1).rank
  rwa [IsoA.pull_eq_push,ExactSize.monic (IsoA.inv_monic _)] at t

end Win
end Bid
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
