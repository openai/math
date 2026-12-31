module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.API
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Network
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Desk

/-!
# A mill for making certificates

Packaged setting for sensor pricing and the finite estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open EN MT

structure Mill where
  P : GField
  s : Finset (FinPlace P)
  D : Shop P s
  emb : ∀ b : FinPlace P, P →+* Cp b.p
  paid : D.Paid emb
  a : FinPlace P
  ha : a ∈ s
  Z : Zoom (D.W.loc a)
  base : Jets (D.W.loc a) a.p
  zoom : Jets Z.geo a.p
  law_base : Jets.Physical (makeOptic (D.input a ha)) base
  law_zoom : Jets.Physical (zoomOptic (D.input a ha) Z) zoom
  ι : Type
  [fintype : Fintype ι]
  card : Fintype.card ι ≤ 2
  v : ι → FinPlace P
  hv : ∀ i, v i ∈ s
  target (i) : Jets (D.W.loc (v i)) (v i).p
  law_target (i) : Jets.Physical (makeOptic (D.input (v i) (hv i))) (target i)
  w : ι → ℝ
  valid : (worldSpecs v w).Valid D.W.wt
  pos : 0 < ∑ i, w i
  R : ℝ
  anchor_le : ((a.p : ℕ) : ℝ) ≤ R
  target_le (i) : (((v i).p : ℕ) : ℝ) ≤ R
  δ : ℝ
  nonneg : 0 ≤ δ

attribute [instance] Mill.fintype

namespace Mill

variable (M : Mill)

abbrev ca := M.D.input M.a M.ha
abbrev ct (i) := M.D.input (M.v i) (M.hv i)
abbrev specs := worldSpecs M.v M.w

abbrev relay := worldRelay M.D.W M.a M.Z M.v M.w

def bank (i : Option M.ι) : Bank where
  geo := M.relay.geo i
  shade := match i with
    | none => (zoomBank (makeBank M.ca) M.Z).shade
    | some j => (makeBank (M.ct j)).shade

def net : Network M.ι where
  b := M.bank
  send := M.relay.transfer
  p := M.a.p
  c := M.relay.c
  R := M.R
  δ := M.δ

abbrev site (i : Option M.ι) : FinPlace M.P := i.elim M.a M.v

def desk (K : GField) (f : K →+* M.P) : Desk M.net.web K where
  s := worldChannels M.D M.emb M.a M.Z M.v M.w M.zoom M.target K f
  p i := (M.site i).p
  σ i := (M.emb (M.site i)).comp f

lemma ready (K : GField) (f : K →+* M.P)
    (hc : Slots.Uncolored K ((M.emb M.a).comp f)) :
    (M.desk K f).Ready where
  active i := by
    cases i with
    | none => exact M.law_zoom.active K _
    | some i => exact (M.law_target i).active K _
  zoomFits := M.law_zoom.fitsAll K _ rfl
  zoomPrime := rfl
  small
    | none => M.anchor_le
    | some i => M.target_le i
  zoomClear := hc

end Mill
end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
