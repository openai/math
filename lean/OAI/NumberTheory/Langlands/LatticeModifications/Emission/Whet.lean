module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Muse
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.See
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.BareTriple
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.FeedAbacus
import OAI.NumberTheory.Langlands.LatticeModifications.TillLink

/-! # Sharpening from a snapshot -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open _root_.CategoryTheory DG PIT Lab Supply Probe
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma paints
    {σ ι : Type} [Fintype σ] {d : σ → ℕ} {L : Lab ι} {s : Stencil σ ι}
    {K : Ac.{0}} [Tensor K] {I D : Type} [AddCommGroup D]
    {x : Lot K I} {e : D → Prop} {A : Screen x e L}
    {H : Heart} {R : Roll (x.seeds e) (Line ℚ d) H.C} {r : ℝ} {c : Seal.Mode}
    (h : R.High)
    (f : (A.sec c).Feeds (A.gen c) s R r)
    {b} (bench : (A.sec c).P.Bench b) :
    A.Paints c s R r := by
  refine ⟨h, fun _ _ g => ?_⟩
  obtain ⟨j,z,u⟩ := f.feeds g
  exact ⟨j,z.shines bench,u⟩

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J : Type} {S : Theme I} {T : Theme J} {U : UFrame I} {V : UFrame J}
  {x : Years K S} {y : Years K T} {b : U.Branch V} {k : Shift x b y}
  {p : x.Buttons} {q : y.Buttons} {s : ℕ → ℕ}
  {F : Face} {m : S.Records} {n : T.Records} {r : ℝ}

variable [HallLaw] [DayLaw] [CanvasLaw] [CastLaw] [Test.RFLaw] [BareLaw]
variable [PricingAPI] [ComparisonAPI] [PrismLaw] [MintLaw] [GenerationAPI] [SealLaw]

public theorem Shift.Snapshot.sharp
    {σ : Type} [Fintype σ] {d : σ → ℕ}
    {t : Stencil σ F} (z : k.Snapshot F m n r d t)
    (h : k.Air p q s F m n r)
    (ok : (x.see U F m z.src).Fits)
    (covers : t.Covers F.cone)
    (enters : t.route.Enters (orthant σ) F.cone)
    (clear : Flash.Clear U (x.lot U F m).H)
    {c} (v : k.Bastion c F m n) : v.Sharp := by
  obtain ⟨sp⟩ := z.splice h
  have a := h.src.choose_spec.polished
  have b' := h.tgt.choose_spec.polished
  intro l e u u' f g shines W p w hw cut
  exact Projector.blade (A := x.screen U F m) (B := y.screen V F n) (m := c)
    (r := 1) (r' := 1/r) h.plugged sp ok covers
    (paints (z.left.high a.toStocked enters) (a.feeds c z.left) (h.src.bench c))
    (paints (z.right.high b'.toStocked enters) (b'.feeds c z.right) (h.tgt.bench c))
    h.src.ready (h.src_dense c).scene (h.emits c) v.carry clear l e f g shines p hw cut

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
