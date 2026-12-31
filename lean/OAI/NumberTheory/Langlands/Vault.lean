module
public import OAI.NumberTheory.Langlands.AFSq
public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Pool
public import OAI.NumberTheory.Langlands.LatticeModifications.Bulk
public import OAI.NumberTheory.Langlands.ULPlan.Fun

/-!
# The ambient vault: full extended lengths commute with Fubini

Before taking the finite-length part (atrium), split a single
bulk assembly over a bind into two layers of assembly. This accepts
*all* ambient annual objects and maps, regardless of boundedness.
It lets us check Fubini compatibility of arbitrarily presented
reader objects (subquotients in annual ambient space).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
variable (P : ULPlan U C) [Serre.Available.{0}]

private theorem sq_square_ae
    (X Y : P.cat) (q : ∀ i, Sq (X.rep i) (Y.rep i))
    (X' Y' : P.cat) (q' : ∀ i, Sq (X'.rep i) (Y'.rep i))
    (f : ∀ i, Mor (X.rep i) (X'.rep i)) (g : ∀ i, Mor (Y.rep i) (Y'.rep i))
    (h : ∀ᶠ i in U.f, (q i).Square (q' i) (f i) (g i)) :
    (P.sq X Y q).Square (P.sq X' Y' q') (P.map X X' f) (P.map Y Y' g) := by
  rw [Sq.square_iff, sq_rel, sq_rel, ← P.map_bip_map, ← sub_push]
  exact P.sub_mono_ae _ (h.mono fun _ => (Sq.square_iff ..).mp)

end OAI.NumberTheory.Langlands.ULPlan

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter
open scoped Ac ENNReal Topology

variable {I : Type} {J : I → Type} {U : UFrame I} {V : ∀ i, UFrame (J i)}

private theorem bind_tendsto {Z : Type*} [TopologicalSpace Z] {a : Sigma J → Z}
    {b : I → Z} {z : Z} (h : ∀ i, Tendsto (fun j => a ⟨i, j⟩) (V i).f (𝓝 (b i)))
    (k : Tendsto b U.f (𝓝 z)) :
    Tendsto a (U.bind V).f (𝓝 z) := by
  intro s hs
  obtain ⟨t, ts, ot, zt⟩ := mem_nhds_iff.mp hs
  change ∀ᶠ ij in (U.bind V).f, a ij ∈ s
  rw [U.eventually_bind]
  filter_upwards [k.eventually (ot.mem_nhds zt)] with i hi
  filter_upwards [(h i).eventually (ot.mem_nhds hi)] with j hj
  exact ts hj

namespace Bulk

variable {C : Sigma J → Ac.{0}} [∀ k, Abel (C k)] [∀ k, Measured (C k)]
variable (b : Bulk (U.bind V) C)

def pane (i : I) : Bulk (V i) (fun j => C ⟨i, j⟩) where
  factor j := b.factor ⟨i, j⟩
  nonneg j := b.nonneg ⟨i, j⟩

variable [Serre.Available.{0}]

/-- The full ambient two-layer assembly. -/
abbrev vault := U.huge (fun i => elen (b.pane i).plan.cat)

/-- Split off the inner layer, row by row. -/
def shear (i) : AF b.plan.Seq (b.pane i).plan.cat :=
  (b.pane i).plan.into (fun j => b.plan.eval ⟨i, j⟩) (fun _ => trivial)

theorem shear_pass : b.plan.Pass b.vault b.shear where
  ok _ := trivial
  exact := Eventually.of_forall fun i =>
    ULPlan.into_exact _ _ _ (Eventually.of_forall fun _ => b.plan.eval_exact _)
  mass X := by
    refine tendsto_nhds_unique ?_ (b.plan.tendsto_seqLength X)
    exact bind_tendsto (fun i => (b.pane i).plan.tendsto_elen (b.shear i X))
      (b.vault.tendsto_mass _)

/-- Two-stage reassembly. -/
def fubini : AF b.plan.cat b.vault.cat :=
  b.plan.send b.vault b.shear b.shear_pass

theorem fubini_exact : b.fubini.Exact :=
  b.plan.send_exact b.vault b.shear b.shear_pass

theorem fubini_elen (X : b.plan.cat) :
    elen b.vault.cat (b.fubini X) = elen b.plan.cat X :=
  b.plan.elen_send b.vault b.shear b.shear_pass X

theorem fubini_rep (X : b.plan.cat) (i j) :
    ((b.fubini X).rep i).rep j = X.rep ⟨i, j⟩ := rfl

theorem fubini_map (X Y : b.plan.cat) (f : ∀ k, Mor (X.rep k) (Y.rep k)) :
    b.fubini.map (b.plan.map X Y f) =
      b.vault.map (b.fubini X) (b.fubini Y) (fun i =>
        (b.pane i).plan.map _ _ (fun j => f ⟨i, j⟩)) := by
  exact b.plan.send_map _ _ b.shear_pass X Y f

theorem fubini_sub (X : b.plan.cat) (S : ∀ k, Sb (X.rep k)) :
    b.fubini.sub (b.plan.sub X S) =
      b.vault.sub (b.fubini X) (fun i =>
        (b.pane i).plan.sub _ (fun j => S ⟨i, j⟩)) := by
  refine (b.plan.send_sub _ _ b.shear_pass X S).trans ?_
  refine b.vault.sub_congr _ fun i => ?_
  unfold shear
  refine ((b.pane i).plan.into_sub _ _ _).trans ?_
  exact (b.pane i).plan.sub_congr _ fun j => b.plan.eval_rawSub X S _


open Coat

abbrev panes (i) := (b.pane i).plan.cat

def current : Pool.Current U b.panes (foyer b.plan.cat).cat where
  F := (foyer _).incl.seq b.fubini
  exact := (foyer _).incl_exact.seq b.fubini_exact
  length X := (b.fubini_elen X.1).trans (ENNReal.ofReal_toReal X.2).symm

def crop (i) (X : ∀ k, C k) : b.panes i :=
  (b.pane i).obj (fun j => X ⟨i, j⟩)

/-- Flat and row subquotient presentations with common annual ambient. -/
structure Patch (Y : (foyer b.plan.cat).cat) (y : ∀ i, (foyer (b.panes i)).cat) where
  X : ∀ k, C k
  flat : Sq (b.obj X) Y.1
  row i : Sq (b.crop i X) (y i).1
  low : ∃ s : ∀ k, Sb (X k), flat.lo = b.plan.sub _ s ∧
    ∀ᶠ i in U.f, (row i).lo = (b.pane i).plan.sub _ (fun j => s ⟨i, j⟩)
  high : ∃ s : ∀ k, Sb (X k), flat.hi = b.plan.sub _ s ∧
    ∀ᶠ i in U.f, (row i).hi = (b.pane i).plan.sub _ (fun j => s ⟨i, j⟩)

namespace Patch

variable {b} {Y Z : (foyer b.plan.cat).cat} {y z : ∀ i, (foyer (b.panes i)).cat}
  (p : b.Patch Y y) (q : b.Patch Z z)

def left := b.fubini_exact.sq p.flat

def right := b.vault.sq (b.fubini (b.obj p.X)) (Pool.obj U b.panes y) p.row

theorem lo : (IsoA.refl _).hom.push p.left.lo = p.right.lo := by
  obtain ⟨s, h, k⟩ := p.low
  refine (Mor.aid_push _).trans ?_
  erw [left, right, AF.Exact.sq_lo, ULPlan.sq_lo, h, fubini_sub]
  exact (b.vault.sub_congr_ae (b.fubini (b.obj p.X)) k).symm

theorem hi : (IsoA.refl _).hom.push p.left.hi = p.right.hi := by
  obtain ⟨s, h, k⟩ := p.high
  refine (Mor.aid_push _).trans ?_
  erw [left, right, AF.Exact.sq_hi, ULPlan.sq_hi, h, fubini_sub]
  exact (b.vault.sub_congr_ae (b.fubini (b.obj p.X)) k).symm

/-- The two subquotients agree inside the vault. -/
def iso := p.left.iso p.right (IsoA.refl _) p.lo p.hi

theorem square : p.left.Square p.right (aid _) p.iso.hom :=
  p.left.square_iso p.right (IsoA.refl _) p.lo p.hi

variable [∀ k, QLinear (C k)]

def clasp : Heart.Clasp (U := U) (H := fun i => atrium (b.panes i)) b.current.E Y y :=
  b.current.clasp p.iso

/-- Naturality given compatible ambient descriptions. -/
theorem clasp_rel {f : Mor Y Z} {g : ∀ i, Mor (y i) (z i)}
    (a : ∀ k, Mor (p.X k) (q.X k))
    (h : p.flat.Square q.flat (b.plan.map _ _ a) ((foyer _).incl.map f))
    (r : ∀ᶠ i in U.f, (p.row i).Square (q.row i)
      ((b.pane i).plan.map _ _ (fun j => a ⟨i, j⟩)) ((foyer _).incl.map (g i))) :
    p.clasp.Rel q.clasp f g := by
  apply b.current.clasp_rel
  have l := b.fubini_exact.square h
  rw [b.fubini_map] at l
  have k := (show p.left.Square q.left _ _ from l).seq q.square
  rw [Mor.seq_aid] at k
  refine k.unique ?_
  rw [← Mor.aid_seq (b.vault.map _ _ _)]
  refine p.square.seq ?_
  exact b.vault.sq_square_ae _ _ _ _ _ _ _ _ r

end Patch
end Bulk
end OAI.NumberTheory.Langlands.LatticeModifications
