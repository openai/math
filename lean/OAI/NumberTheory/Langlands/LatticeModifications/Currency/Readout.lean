module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill

/-!
# Read at posed grids

See `GraftAPI` and `../Pair/HubScalar`.

We don't even need to assume a deal in order to *ask* for a
reading. Specify just the kernels and masses on these grids.
Pad masks and errors as in actual deals.

Reading consists of validity assertions and the assertion of an
actual value obtained via powering/refining. Use with `Quotes` on
both sides; then this latter assertion is non-vacuous (actual
programs, not just a uniqueness claim if some program happened
to work).

We carefully keep this meaningful independent of how insertion
was defined on the bases: this operation is extraneous to many
of the predicates (see e.g., the formula for a bracket), and in
the target argument a customer's measurements may have representatives
that are incompatible with a pre-selected insertion. This is
why `Reading` doesn't ask for goodness of the two ***stations***;
in particular we won't change a customer's assignments of wires
and kernels on the grounds there might have been such incompatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Filter Topology

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R] {I J : Type}

/-- Assignment of kernels and masses on the wires of two grids. -/
structure Imprint (X : I → R) (Y : J → R) (M : Type) where
  ker (i : I) (j : J) : M → Sb (X i ⊗ₒ Y j)
  mass : I → J → M → ℝ

variable {M : Type}

/-- The assignment from an actual deal. -/
abbrev imprint {u : Hall R} {v : Hall R}
    (g : Booth u) (h : Booth v) (d : Deal u v M) :
    Imprint g.station.wire h.station.wire M :=
  ⟨fun i j => d.ker (g.idx i) (h.idx j),
   fun i j => d.mass (g.idx i) (h.idx j)⟩

variable [GeneralizedBooleanAlgebra M] {Ω : M}

namespace Imprint

variable {X : I → R} {Y : J → R} (k : Imprint X Y M)

def mask (i : I) (j : J) (p : Finpartition Ω) : Sb (X i ⊗ₒ Y j ⊗ₒ reg R p.parts) :=
  meet fun a : p.parts => (X i ◁ₐ regProj (Y j) a).pull (k.ker i j a)

def error (p : Finpartition Ω) : ℝ :=
  ∑ᶠ i, ∑ᶠ j, (k.mass i j Ω - ∑ a ∈ p.parts, len R (k.ker i j a).quot)

def Fine (π : ℕ → Finpartition Ω) : Prop :=
  Antitone π ∧ Tendsto (fun n => k.error (π n)) atTop (𝓝 0)

end Imprint

variable {b c : Base R} {s t : Format}
    (x : Station b s) (y : Station c t)
    (k : Imprint x.wire y.wire M)

abbrev Imprint.pad (p : Finpartition Ω) : Pad x y :=
  ⟨_, fun i j => k.mask i j p⟩

abbrev Imprint.session (bank : Bank R) (π : ℕ → Finpartition Ω) : Session x y where
  pad n := k.pad x y (π n)
  bank := bank
  err n := k.error (π n)

/-- Probe pairing measured on one mask. -/
structure Reading (bank : Bank R) (Ω : M) (χ : b.cat → ℝ) (ψ : c.cat → ℝ)
    (r : ℝ) : Prop where
  closed : bank.Closed
  credit (i j ω) : bank (k.ker i j ω) 0
  smallX : Finite s.Label
  smallY : Finite t.Label
  refine (p : Finpartition Ω) : ∃ π, k.Fine π ∧ π 0 = p
  ok (p : Finpartition Ω) : (k.pad x y p).Ok bank (k.error p)
  copies {π : ℕ → Finpartition Ω} : k.Fine π → (k.session x y bank π).Copies
  copies' {π : ℕ → Finpartition Ω} : k.Fine π → (k.session x y bank π).swap.Copies
  valid {π : ℕ → Finpartition Ω} {p : Chord x} {q : Chord y} {K L : ℝ} :
    k.Fine π → p.Valid (k.session x y bank π) χ K →
    q.Valid (k.session x y bank π).swap ψ L →
    Tendsto (fun n => (k.pad x y (π n)).bracket K L p q) atTop (𝓝 r)

/-- Four actual measurements giving a complex pairing. -/
def ColorReading (bank : Bank R) (Ω : M) (χ : b.cat → ℂ) (ψ : c.cat → ℂ)
    (r : ℂ) : Prop :=
  ∃ rr ii ri ir : ℝ,
    Reading x y k bank Ω (cr χ) (cr ψ) rr ∧
    Reading x y k bank Ω (ci χ) (ci ψ) ii ∧
    Reading x y k bank Ω (cr χ) (ci ψ) ri ∧
    Reading x y k bank Ω (ci χ) (cr ψ) ir ∧
    r = ⟨rr - ii, ri + ir⟩

/-- Station-level quotation without exposing the scale. -/
def Quoted (x : Station b s) (bank : Bank R) (χ : b.cat → ℝ) : Prop :=
  ∃ K, Quotes bank x χ K

/-- Joint real and imaginary quotation; can use different scales. -/
def CQuoted (x : Station b s) (bank : Bank R) (χ : b.cat → ℂ) : Prop :=
  Quoted x bank (cr χ) ∧ Quoted x bank (ci χ)

lemma Quoted.zero {x : Station b s} {bank : Bank R} {χ : b.cat → ℝ}
    (h : Quoted x bank χ) : Quoted x bank 0 := by
  obtain ⟨_,_,_,_,a,b,-⟩ := h
  exact ⟨0, le_rfl, _, _, a, b, fun X => (zero_mul _).symm⟩

namespace Reading

variable {x y k} {bank : Bank R} {χ : b.cat → ℝ} {ψ : c.cat → ℝ} {r : ℝ}
  {K L : ℝ} {π : ℕ → Finpartition Ω}

/-- Variant of `Session.Good.chord` using just the credit. -/
private lemma sounds [Finite t.Label] (g : Session x y)
    (cr : ∀ n, (g.pad n).Credit g.bank (g.err n))
    (h : Quotes g.bank x χ K) :
    ∃ p : Chord x, p.Valid g χ K := by
  choose l le ok using cr
  let ask (nj : ℕ × t.Label) : Ask g.bank x.box := ⟨_, _, _, ok nj.1 nj.2⟩
  obtain ⟨p, a, b', c⟩ := h.chord (Set.range ask) (Set.countable_range _)
  have yes {p : Run x} (hp : p.Ready g.bank (Set.range ask)) (n) :
      (g.pad n).Tracks p (g.err n) :=
    fun j => (hp (ask (n,j)) ⟨_,rfl⟩).trans (by gcongr; exact le n j)
  exact ⟨p, yes a, yes b', h.1, c⟩

lemma nonempty (h : Reading x y k bank Ω χ ψ r) : ∃ π : ℕ → Finpartition Ω, k.Fine π := by
  classical
  obtain ⟨π,hπ,-⟩ := h.refine ⊤
  exact ⟨_,hπ⟩

lemma measured (h : Reading x y k bank Ω χ ψ r) (hf : k.Fine π)
    (qx : Quotes bank x χ K) (qy : Quotes bank y ψ L) :
    ∃ (p : Chord x) (q : Chord y),
      p.Valid (k.session x y bank π) χ K ∧
      q.Valid (k.session x y bank π).swap ψ L ∧
      Tendsto (fun n => (k.pad x y (π n)).bracket K L p q) atTop (𝓝 r) := by
  have := h.smallX
  have := h.smallY
  obtain ⟨p,hp⟩ := sounds (k.session x y bank π) (fun _ => (h.ok _).credit) qx
  obtain ⟨q,hq⟩ := sounds (k.session x y bank π).swap (fun _ => (h.ok _).swap_credit) qy
  exact ⟨_,_,hp,hq,h.valid hf hp hq⟩

theorem result (h : Reading x y k bank Ω χ ψ r) (hf : k.Fine π)
    (qx : Quoted x bank χ) (qy : Quoted y bank ψ) :
    (k.session x y bank π).Result χ ψ r := by
  obtain ⟨K,qx⟩ := qx
  obtain ⟨L,qy⟩ := qy
  exact ⟨_,_,h.measured hf qx qy⟩

theorem pair (h : Reading x y k bank Ω χ ψ r) (hf : k.Fine π)
    (qx : Quoted x bank χ) (qy : Quoted y bank ψ) :
    (k.session x y bank π).pair χ ψ = r := by
  have e : ∃ r', (k.session x y bank π).Result χ ψ r' := ⟨_,h.result hf qx qy⟩
  obtain ⟨_,_,p,q,hp,hq,ht⟩ := e.choose_spec
  rw [Session.pair, dite_eq_left e]
  exact tendsto_nhds_unique ht (h.valid hf hp hq)

theorem unique {bank' : Bank R} {r' : ℝ} (h : Reading x y k bank Ω χ ψ r)
    (qx : Quoted x bank χ) (qy : Quoted y bank ψ)
    (h' : Reading x y k bank' Ω χ ψ r') : r = r' := by
  obtain ⟨π,hπ⟩ := h.nonempty
  obtain ⟨_,_,p,q,hp,hq,ht⟩ := h.result hπ qx qy
  exact tendsto_nhds_unique ht (h'.valid hπ
    ⟨hp.plus,hp.minus,hp.nonneg,hp.price⟩ ⟨hq.plus,hq.minus,hq.nonneg,hq.price⟩)

theorem session_good (h : Reading x y k bank Ω χ ψ r) (hf : k.Fine π)
    (hx : x.Good) (hy : y.Good) : (k.session x y bank π).Good :=
  ⟨hx, hy, fun _ => h.ok _, hf.2, h.copies hf, h.copies' hf⟩

theorem mask_credit (h : Reading x y k bank Ω χ ψ r)
    (i j) (p : Finpartition Ω) : bank (k.mask i j p) 0 := by
  refine meet_induction _ (fun U => bank U 0) (h.closed.top ..) (fun _ _ => h.closed.inf) ?_
  exact fun a => h.closed.pull (aid _) (regProj _ a) (h.credit _ _ _)

theorem mask_swap_credit (h : Reading x y k bank Ω χ ψ r)
    (i j) (p : Finpartition Ω) : bank ((k.pad x y p).swap.masks j i) 0 := by
  change bank ((cross _ _ _).hom.pull (k.mask i j p)) 0
  simp only [Imprint.mask, pull_meet, ← Mor.seq_pull, cross_regProj]
  refine meet_induction _ (fun U => bank U 0) (h.closed.top ..) (fun _ _ => h.closed.inf) ?_
  intro a
  rw [Mor.seq_pull]
  exact h.closed.pull (aid _) (regProj _ a) (h.closed.swap (h.credit _ _ _))

end Reading

variable {x y k}

theorem ColorReading.unique {bank bank' : Bank R} {χ ψ} {r r' : ℂ}
    (h : ColorReading x y k bank Ω χ ψ r)
    (qx : CQuoted x bank χ) (qy : CQuoted y bank ψ)
    (h' : ColorReading x y k bank' Ω χ ψ r') : r = r' := by
  obtain ⟨_,_,_,_,a,b,c,d,rfl⟩ := h
  obtain ⟨_,_,_,_,a',b',c',d',rfl⟩ := h'
  rw [a.unique qx.1 qy.1 a', b.unique qx.2 qy.2 b', c.unique qx.1 qy.2 c',
    d.unique qx.2 qy.1 d']

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
