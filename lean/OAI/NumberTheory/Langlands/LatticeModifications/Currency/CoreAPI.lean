module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Pocketlet.Shrink
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Ray
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Corridor
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.RiseAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Overlap
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cashing the explicitly represented pairing

An abstract technique for a two-coefficient reading of Exchange
(P4).

* Input two coefficient categories R → S. In the motivating case R is the
  horizontal component currency, S a possible larger economy. Three halls
  in S (already batched, for example): ordinary x and y, and paid u.
* A Ledger designates sparse testing lines in these halls with R-wires
  (also allowing active gauge changes and duplicating lines), and the
  two deals on them with kernels explicit there. Thus we can consider the
  pairing `ordinary.ink` using this currency; e.g. use accelerations
  and coefficient comparisons on R.
* Check the accounts (`LedgerAPI.accounts`), giving meaning to an `ink`
  reading via any suitable grid quotes.
* `cash` (real; `exchangeInk` complex): calculate its value under the
  ticket and corridor hypotheses. Use overlap of deals at S, including
  joint action on a pocket. Require quotes at R, but none at S.
  Use the plot argument at R to read via a linear form, then continue
  to a gallery at S. Thus finish by the exchange game at S.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

open Pair Exchange MeasureTheory MvPolynomial Euler
open scoped Ac

universe u₀ w

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  [Abel E] [Measured E] [Tensor R] [Abel R] [Measured R]
  {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {x y u : Venue.{u₀} d r} (t : Tax R S) (s : Pocketlet T r)
  {M : Type} [GeneralizedBooleanAlgebra M]

/-- Small-wire test layers, deals, and bank. `M` here denotes the mask algebra as in Hub. -/
structure Ledger (x y u : Venue.{u₀} d r) (M : Type) where
  X : Mint.{u₀, w} t (s.shrink x)
  Y : Mint.{u₀, w} t (s.shrink y)
  U : Mint.{u₀, w} t (s.shrink u)
  ordinary : Deal X.lodge.down Y.lodge.down M
  paid : Deal Y.lodge.down U.lodge.down M
  bank : Bank R

namespace Ledger

variable {t} {s} (l : Ledger.{u₀, w} t s x y u M)

/-- Small-wire credentials for realizing the given deals.
- Coverage (booth spanning hypotheses; each finite family jointly at one
  price). Not requiring every wire to have a gauge here.
- Kernel agreement through the gauge changes.
- Small-wire bank (to probe against). -/
structure Valid (Dx : Deal x.hall y.hall M) (Du : Deal y.hall u.hall M) : Prop where
  xcovers : l.X.lodge.down.Covers
  ycovers : l.Y.lodge.down.Covers
  ucovers : l.U.lodge.down.Covers
  closed : Bank.Closed l.bank
  ordinary : l.X.Swivels l.Y l.ordinary (s.deal Dx)
  paid : l.Y.Swivels l.U l.paid (s.deal Du)
  credit (i j a) : l.bank (l.ordinary.ker i j a) 0
  paid_credit (i j a) : l.bank (l.paid.ker i j a) 0

def LitX (χ : x.cat → ℝ) : Prop :=
  ∃ b : Booth l.X.lodge.down, b.Good ∧ Deal.Quoted l.bank b χ

def LitY (ψ : y.cat → ℝ) : Prop :=
  ∃ b : Booth l.Y.lodge.down, b.Good ∧ Deal.Quoted l.bank b ψ

/-- Large-world credentials (no reference to the ledger). -/
structure Backing (x y u : Venue.{u₀} d r)
    (Dx : Deal x.hall y.hall M) (Du : Deal y.hall u.hall M) : Prop where
  good : ∃ bank, Dx.Good bank ∧ Du.Good bank

variable {ι : Type} [Finite ι]

/-- Premises for a cash reading, besides corridor estimates.

Continuation asks for the U testing lines to contain enough anchors for
the gallery relations. The normal clause uses overlap via a common landing,
asking that both footprints be in the tests. Quotes in one booth of X and one
of Y (`LitX`, `LitY`) use the small bank. No quotes with large-world bank.
-/
structure Ticket (Dx : Deal x.hall y.hall M) (g : Game u.hall y.hall M ι)
    (χ : x.cat → ℝ) : Prop where
  backing : Backing x y u Dx g.d
  valid : l.Valid Dx g.d
  continues : Continues g.d (Set.range l.U.idx)
  left : l.LitX χ
  right : l.LitY g.ψ
  normal : ∃ (e : Booth x.hall) (h : Landing S) (p : Port u.hall h) (q : Port x.hall h)
      (z : h.cat → ℝ),
    Overlap g.d.swap Dx e p q ∧ Venue.Joint u x p q ∧
    (∀ i, p.idx i ∈ Set.range l.U.idx) ∧
    (∀ i, q.idx i ∈ Set.range l.X.idx) ∧ h.Bounded z ∧
    χ = z ∘ q.obj ∧ ∀ Z, eval 0 (diff g.symbol (g.χ Z)) = z (p.obj Z)

end Ledger

class LedgerAPI : Prop where
  accounts {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    [Abel E] [Measured E] [Tensor R] [Abel R] [Measured R] [TensorMeasured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {x y u : Venue.{u₀} d r} {t : Tax R S} {s : Pocketlet T r}
    {M : Type} [GeneralizedBooleanAlgebra M]
    {l : Ledger.{u₀, w} t s x y u M}
    {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M} :
    Ledger.Backing x y u Dx Du → l.Valid Dx Du →
    l.ordinary.Good l.bank ∧ l.ordinary.Accounts l.bank
  cash {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [TensorMeasured S]
    [Abel E] [Measured E] [Tensor R] [Abel R] [Measured R] [TensorMeasured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {x y u : Venue.{u₀} d r} {t : Tax R S} {s : Pocketlet T r}
    {H : Type} [TopologicalSpace H] [MeasurableSpace H] {μ : Measure H}
    [IsFiniteMeasureOnCompacts μ] {Ω : Jordan μ} {κ : ℝ}
    {ι : Type} [Finite ι]
    {l : Ledger.{u₀, w} t s x y u (Jordan μ)}
    {Dx : Deal x.hall y.hall (Jordan μ)} {g : Game u.hall y.hall (Jordan μ) ι}
    {χ : x.cat → ℝ} {f : H → ℝ} :
    l.Ticket Dx g χ → Corridor g Ω κ f → IntegrableOn f Ω μ →
    l.ordinary.bill l.bank Ω χ g.ψ = κ * ∫ z in Ω, f z ∂μ

section

variable [LedgerAPI.{u₀, w}] [TensorMeasured S] [TensorMeasured R]
  {t} {s} {H : Type} [TopologicalSpace H] [MeasurableSpace H] {μ : Measure H}
  [IsFiniteMeasureOnCompacts μ] {Ω : Jordan μ} {κ : ℝ}
  {ι : Type} [Finite ι]
  {l : Ledger.{u₀, w} t s x y u (Jordan μ)}
  {Dx : Deal x.hall y.hall (Jordan μ)}

theorem Ledger.exchangeInk {f : H → ℂ} {χ : x.cat → ℂ} {ψ : y.cat → ℂ}
    (re : ∃ g : Game u.hall y.hall (Jordan μ) ι,
      Corridor g Ω κ (cr f) ∧ l.Ticket Dx g (cr χ) ∧ g.ψ = cr ψ)
    (im : ∃ g : Game u.hall y.hall (Jordan μ) ι,
      Corridor g Ω κ (ci f) ∧ l.Ticket Dx g (cr χ) ∧ g.ψ = ci ψ)
    (real : ci χ = 0) (hi : IntegrableOn f Ω μ) :
    l.ordinary.ink l.bank Ω χ ψ = κ * (∫ z in Ω, f z ∂μ) := by
  apply Complex.ext
  · erw [Deal.ink, complex_re, real, map_zero, LinearMap.zero_apply, sub_zero]
    obtain ⟨g, c, p, e⟩ := re
    erw [← e, LedgerAPI.cash p c hi.re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact congrArg (κ * ·) (integral_re hi)
  · erw [Deal.ink, complex_im, real, map_zero, LinearMap.zero_apply, add_zero]
    obtain ⟨g, c, p, e⟩ := im
    erw [← e, LedgerAPI.cash p c hi.im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    exact congrArg (κ * ·) (integral_im hi)

end

/-! Proof by sparse plot and continuation -/

namespace Ledger

variable {t} {s}
variable {Dx : Deal x.hall y.hall M} {Du : Deal y.hall u.hall M}
  {l : Ledger.{u₀, w} t s x y u M}
  [TensorMeasured S] [TensorMeasured R]

/-- Descending goodness for a single deal. -/
theorem pair_good {X : Mint.{u₀, w} t x} {Y : Mint.{u₀, w} t y}
    {a : Deal X.lodge.down Y.lodge.down M} {bank : Bank R} {bs : Bank S}
    (sw : X.Swivels Y a Dx) (br : T.Bank r) (g : Dx.Good bs)
    (closed : Bank.Closed bank) (credit : ∀ i j b, bank (a.ker i j b) 0) :
    a.Good bank where
  toProper := (sw.pulse br).proper (X.up_good g.left) g.toProper
  lifts := (sw.pulse br).lifts (X.up_good g.left) g.lifts
  swap_lifts := (sw.swap.pulse br).lifts (Y.up_good g.right) g.swap_lifts
  credit := credit
  left := X.lodge.good (X.up_good g.left)
  right := Y.lodge.good (Y.up_good g.right)
  left_complete := g.left_complete
  right_complete := g.right_complete
  closed := closed

variable [PlotAPI.{w, w, w}] [ValueAPI.{w, w}]

private theorem accounts (b : Backing x y u Dx Du) (v : l.Valid Dx Du) :
    l.ordinary.Good l.bank ∧ l.ordinary.Accounts l.bank := by
  obtain ⟨_, gx, _⟩ := b.good
  have gd := pair_good v.ordinary s.bank (s.good gx) v.closed v.credit
  exact ⟨gd, Deal.accounts gd v.xcovers v.ycovers⟩

variable {ι : Type} {g : Game u.hall y.hall M ι} {χ : x.cat → ℝ}

private theorem add (h : l.Ticket Dx g χ) :
    Mask.Add (fun a => l.ordinary.bill l.bank a χ g.ψ) := by
  obtain ⟨_, acc⟩ := accounts h.backing h.valid
  obtain ⟨e, he, hχ⟩ := h.left
  obtain ⟨b, hb, hψ⟩ := h.right
  have eqn : (fun a => l.ordinary.bill l.bank a χ g.ψ) = l.ordinary.pair e b χ g.ψ :=
    funext fun _ => (acc.account _).eq he hb hχ hψ
  exact eqn.symm ▸ (acc.law e b he hb).additive hχ hψ

variable [RiseAPI.{w, w, w}]

/-- Plot on the smaller-world paid hall, using just the sparse labels.
Both the quoting argument and the overlap argument happen over the
smaller-world wires; no need to quote at the overlap booth, or even to
reconstruct it as a good booth.
Extend the gallery to the original larger-world labels using continuation. -/
private theorem gallery (h : l.Ticket Dx g χ) (hψ : IsCharge g.ψ) (ω : M) :
    Gallery g ω (l.ordinary.bill l.bank ω χ g.ψ) := by
  obtain ⟨gd, acc⟩ := accounts h.backing h.valid
  obtain ⟨_, gx, gu⟩ := h.backing.good
  have br := s.bank
  replace gx := s.good gx
  replace gu := s.good gu
  have pd := pair_good h.valid.paid br gu h.valid.closed h.valid.paid_credit
  obtain ⟨e, a, p, q, z, over, jt, uhit, xhit, bounds, rfl, profile⟩ := h.normal
  obtain ⟨bx, hbx, _, qx⟩ := h.left
  obtain ⟨by', hby, _, qy⟩ := h.right
  -- Pose both ports on the small-wire halls.
  choose ui hui using uhit
  choose xi hxi using xhit
  let pu : Picks l.U.lodge (s.port p) := ⟨ui, hui⟩
  let px : Picks l.X.lodge (s.port q) := ⟨xi, hxi⟩
  -- Overlap requires a booth to record indices only.
  let e' : Booth l.X.lodge.down := ⟨a.shape, xi, bx.price, fun _ _ => 0, fun _ _ => 0⟩
  have over' := (h.valid.paid.swap.pulse br).overlap (h.valid.ordinary.pulse br)
    gu.right (l.U.up_good gu.right) gx.left (l.X.up_good gx.left)
    (s.overlap over) (Venue.Joint.sync (s.joint jt) l.Y br) pu px e' (fun i => ⟨i, rfl⟩)
  -- Plot from the y quote.
  obtain ⟨f, plot⟩ := RiseAPI.exists_plot.{w,w,w} ω pd.swap h.valid.ucovers hby qy
  refine ⟨f, z ∘ p.obj, profile, ?_, fun {j v} hv => h.continues _ hψ ω f ?_ j v hv⟩
  · refine Eq.trans ?_ ((acc.account ω).eq hbx hby ⟨_, qx⟩ ⟨_, qy⟩).symm
    exact plot.cover (h := t.land a) (χ := z) h.valid.xcovers gd hbx over' bounds qx
  · intro i hi b hb
    obtain ⟨i, rfl⟩ := hi
    let u' : (s.deal g.d).OfferAt (l.U.idx i) := ⟨b.tgt, b.arrow⟩
    have hs : (s.deal g.d).Offered ω u' := ⟨hb.pos, hb.assembly⟩
    have down := (h.valid.paid.pulse br).offered (l.Y.up_good gu.left) (j := i) hs
    let w := spinOffer (j := i) (l.U.rotation (s.shrink y) br) u'
    exact plot.atom
      ((congrArg (fun d => Deal.Offered d ω w) (Deal.swap_swap l.paid)).mpr down)

end Ledger

theorem ledgerAPI [PlotAPI.{w, w, w}] [ValueAPI.{w, w}]
    [RiseAPI.{w, w, w}] [TrialAPI.{u₀, u₀}] :
    LedgerAPI.{u₀, w} where
  accounts := Ledger.accounts
  cash h c hi := by
    obtain ⟨_, _, gu⟩ := h.backing.good
    obtain ⟨_, _, _, q⟩ := h.right
    have hψ := q.range.1
    exact c.clears gu hψ (Ledger.add h) (Ledger.gallery h hψ) hi

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
