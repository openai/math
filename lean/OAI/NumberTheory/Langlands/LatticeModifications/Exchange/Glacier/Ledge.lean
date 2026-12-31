module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier.Pale
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Corridor
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier

open Emission Supply PIT Pair Illum Borealis DG Lab Euler MvPolynomial
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law]
  {f : Starlight} {U : UFrame I} {e : Spool f U}
  {F : Face} {m : f.records I} {c : Seal.Mode}
  {wide : Qty → Prop} {x : Bare e F m c wide}

variable {pose : Qty → ℚ → Prop} {t : XP.Narrow (f.years I)} {a : ℚ}
variable {u : Paid e F m c t a pose}
variable {M : Type} [GeneralizedBooleanAlgebra M] {G : Face}
variable {wm : Qty → Prop} {y : Bare e G m c wm}
variable {d : Deal y.hall x.hall M} {d' : Deal y.hall u.hall M}
variable {q : MvPolynomial (Option F) ℂ} {χ : x.hall.cat → ℂ}

/-- Intermediate landing quotes and readings, for arbitrary Y. -/
def Ledge (bank : Pair.Bank (f.A U))
    (d : Deal y.hall x.hall M) (d' : Deal y.hall u.hall M)
    (q : MvPolynomial (Option F) ℂ) (χ : x.hall.cat → ℂ) : Prop :=
  ∃ (b : Booth x.hall.batch) (K : ℝ) (h : Landing (f.A U)) (p : Port u.hall.batch h)
      (r : Port x.hall.batch h) (w : h.cat → ℝ),
    b.Good ∧ Deal.CQuotes bank b χ K ∧
    Overlap d'.swap.batch d.swap.batch b p r ∧ h.Bounded w ∧ cr χ = w ∘ r.obj ∧
    ∀ Z, eval 0 (diff q (u.O.venue.P.χ Z)) = (w (p.obj Z) : ℂ)

variable {bank : Pair.Bank (f.A U)}
omit [GeneralizedBooleanAlgebra M] in
lemma Ledge.lit (l : Ledge bank d d' q χ) : Deal.Lit bank x.hall χ :=
  let ⟨_,_,_,_,_,_,a,b,_⟩ := l
  ⟨_,a,_,b⟩

lemma Ledge.passage [ValueAPI.{1,1}] [PlotAPI.{1,1,1}]
    {g : Game u.hall y.hall M (Option F)}
    (l : Ledge bank d g.d g.symbol χ) (paid : g.d.Plays bank)
    (ok : d.Plays bank) (eg : g.χ = u.O.venue.P.χ)
    (right : ∃ b : Booth y.hall.batch, b.Good ∧ Deal.Quoted bank b g.ψ) :
    Passage bank g.batch d.swap.batch (cr χ) := by
  refine ⟨ok.swap.batch, ok.swap.accounts, right, paid.batch, paid.right.covers, ?_⟩
  obtain ⟨b,_,h,p,r,w,hb,hq,ho,hw,e,read⟩ := l
  refine ⟨b,h,p,r,w,hb,⟨_,hq.1⟩,?_,hw,e,fun Z => ?_⟩
  · change Overlap g.d.batch.swap _ _ _ _
    rwa [Deal.swap_batch]
  change eval 0 (diff g.symbol (g.χ Z)) = _
  rw [eg]
  exact read Z

open MeasureTheory

variable {H : Type} [TopologicalSpace H] [MeasurableSpace H] {μ : Measure H}
  [IsFiniteMeasureOnCompacts μ]
  {D : Deal y.hall x.hall (Jordan μ)} {D' : Deal y.hall u.hall (Jordan μ)}
  {κ : ℝ} {Ω : Jordan μ} {r : H → ℂ} {ψ : y.hall.cat → ℂ}

/-- Complex conclusion from two real corridors. -/
theorem Ledge.color [ValueAPI.{1,1}] [PlotAPI.{1,1,1}] [TrialAPI.{1,1}]
    (l : Ledge bank D D' q χ) (real : ∀ Z, (χ Z).im = 0)
    (ok : D.Plays bank) (paid : D'.Plays bank)
    (lit : Deal.Lit bank y.hall ψ)
    (hk : 0 ≤ κ) (hi : IntegrableOn r Ω μ)
    (walk : IsCharge ψ →
      ∀ φ ∈ ({Complex.reCLM, Complex.imCLM} : Set (ℂ →L[ℝ] ℝ)),
        IsCharge (φ ∘ ψ) →
        ∃ g : Game u.hall y.hall (Jordan μ) (Option F),
          g.d = D' ∧ g.ψ = φ ∘ ψ ∧ g.χ = u.O.venue.P.χ ∧ g.symbol = q ∧
          Corridor g.batch Ω κ (φ ∘ r)) :
    D.color bank Ω ψ χ = κ * ∫ h in Ω, r h ∂μ := by
  rw [← Deal.color_swap ok lit l.lit]
  obtain ⟨b,hb,K,q₀,q₁⟩ := lit
  have w : IsCharge ψ :=
    fun _ _ _ e => Complex.ext (q₀.range.1 e) (q₁.range.1 e)
  refine exchangeInk (x := u.hall.batch) (ι := Option F) ?_ ?_ (funext real) hk hi
  · obtain ⟨g,rfl,F,G,rfl,c⟩ := walk w Complex.reCLM (by simp) q₀.range.1
    refine ⟨g.batch,c,l.passage paid ok G ⟨b,hb,K,?_⟩,F⟩
    rw [F]
    exact q₀
  · obtain ⟨g,rfl,F,G,rfl,c⟩ := walk w Complex.imCLM (by simp) q₁.range.1
    refine ⟨g.batch,c,l.passage paid ok G ⟨b,hb,K,?_⟩,F⟩
    rw [F]
    exact q₁

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Glacier
