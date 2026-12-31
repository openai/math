module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
public import OAI.NumberTheory.Langlands.Probe.ComparisonAPI
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
public import OAI.NumberTheory.Langlands.Probe.CurryAPI
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Euler
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Rays
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.Probe.Pencil.PencilCompare
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.Regular

/-!
# Pricing tester representations via generating positive pencils
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
open DG Lab _root_.CategoryTheory Probe.Pencil Filter Topology

variable [Probe.PricingAPI] {ι σ : Type} {S : Test ι}
  {d : ℕ} {C : DGCat.{0}} [Stable C] [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι}
  {α : Probe.Pencil g S.T} {w : σ → ℂ} {z : ι → ℂ}
  (P : {p : Price C.triCat // p.Complete})

/-- A price compatible with all staged readings. -/
private structure Supported (z : ι → ℂ) (Q : Price (S.Rep C).triCat) : Prop where
  complete : Q.Complete
  charge (X) : Q.Z X = MvPolynomial.eval (-z) (S.euler P.val X)
  display {σ : Type} [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι}
    {α : Probe.Pencil g S.T} {w : σ → ℂ} :
    S.Staged α s → w ∈ Probe.upper → s.route w = z →
      Q.Display (Probe.price g P w) (α.pre C).h

variable [RoofLaw]

omit [Probe.PricingAPI] [Fintype σ] in
private theorem eyes_eq [Finite σ] (a : S.Pencil g s) : eyes a.arm C = a.evals C := by
  funext x
  rw [eyes, beam, a.arm_ob]

variable [Probe.ComparisonAPI]

private theorem quoted {Q} (h : Supported (S := S) P z Q) :
    S.QuotedAt P.val z Q := by
  intro σ _ s _ _ g a V v w hw e
  rw [← eyes_eq] at v
  exact (h.display a.staged hw e).unique (display P v.toView hw)

variable [Supply] [Probe.PencilAPI]

private theorem supported (r : S.Rich d) (hz : z ∈ S.cone.tube)
    (a : S.Staged α s) (hw : w ∈ Probe.upper) (e : s.route w = z) (p : Positive α) :
    Supported P z (p.price P w) := by
  have charge (X) : (p.price P w).Z X = MvPolynomial.eval (-z) (S.euler P.val X) := by
    rw [← (p.display P hw).charge, ← e]
    exact charge_of_represents P a hw (represents P r X)
  refine ⟨p.complete P w, charge, ?_⟩
  intro τ _ g' s' β w' b hw' e'
  refine ⟨(β.pre C).exact, fun X => ?_, ?_, ?_⟩
  · rw [charge, ← e']
    exact charge_of_represents P b hw' (represents P r X)
  · exact fun _ _ => p.send_high hw hw' (linked r a b hz e e')
  · exact fun _ _ => p.send_low hw hw' (linked r b a hz e' e)

omit [Probe.ComparisonAPI] in
include P in
private theorem feasible (r : S.Rich d) : S.Feasible C := by
  obtain ⟨σ,i,s,h,dir,g,⟨a⟩,w,-⟩ := cover r S.cone.base_mem
  exact ⟨(positive r a.staged h dir).price P w⟩

variable {h : S.Feasible C}

private theorem venue_eq (r : S.Rich d) (full : s.Full)
    (dir : ∀ i, S.cone.Pos (qr (s.dir i))) (a : S.Pencil g s) (hw : w ∈ Probe.upper) :
    (S.venue P.val h).P.price (s.route w) = (positive r a.staged full dir).price P w := by
  have := r.finite
  have p := positive r a.staged full dir
  have hz := (full.enters_of_dir fun i => (dir i).nn).maps hw
  have q : S.QuotedAt P.val (s.route w) ((S.venue P.val h).P.price (s.route w)) := by
    apply Classical.epsilon_spec
    exact ⟨_, quoted P (supported P r hz a.staged hw rfl p)⟩
  refine q full dir a ?_ w hw rfl
  rw [← eyes_eq]
  exact p.model P

private theorem venue_supported (r : S.Rich d) (hz : z ∈ S.cone.tube) :
    Supported P z ((S.venue P.val h).P.price z) := by
  obtain ⟨σ,i,s,f,dir,g,⟨a⟩,w,hw,rfl⟩ := cover r hz
  rw [venue_eq P r f dir a hw]
  exact supported P r hz a.staged hw rfl _

private theorem cont (r : S.Rich d) :
    ContinuousOn (S.venue P.val h).P.price S.cone.tube := by
  have := r.finite
  intro z hz
  obtain ⟨σ,i,s,f,dir,g,⟨a⟩,w,hw,rfl⟩ := cover r hz
  have p := positive r a.staged f dir
  have n : Probe.upper ∈ 𝓝 w := (orthant σ).open_tube.mem_nhds hw
  have c : ContinuousAt ((S.venue P.val h).P.price ∘ s.route) w := by
    apply ((p.model P).continuousOn.continuousAt n).congr
    filter_upwards [n] with x hx
    exact (venue_eq P r f dir a hx).symm
  apply ContinuousAt.continuousWithinAt
  exact (tendsto_map'_iff.mpr c).mono_left (f.open_route.nhds_le w)

public theorem piano : PianoLaw where
  read P _ r a hw hz := (venue_supported P r hz).display a hw rfl

public theorem tariff [Probe.CurryAPI.{0}] [Probe.VerticalAPI] : TariffLaw where
  priced {ι S d C} _ {p} r b := by
    have := piano
    let P := (⟨p,b⟩ : {p : Price C.triCat // p.Complete})
    have h := feasible P r
    have hs z := venue_supported (h := h) (z := z) P r
    exact ⟨h, bench r b (fun z hz => (hs z hz).complete.regular) (cont P r)
      (fun z hz => (hs z hz).charge), fun hz => (hs _ hz).complete, represents P r,
      fun hz => quoted P (hs _ hz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
