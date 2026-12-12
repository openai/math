module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Small

/-!
# Presented points in a furnace

While one may loosen growth bounds to work in a bigger
metrically complete space, the papers ask also for stricter
spaces. We introduce syntax for the latter, building on
the PP calculus for the former.

Adapted from `Schanuel.Presentation.Representative`, `Schanuel.Presentation.Small` and `Schanuel.Presentation.Cell`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Filter Topology

variable {ι : Type}

/-- Eventually bounded above along the filter (`IsBoundedUnder`). -/
def Cap (U : Filter ι) {α : Type*} [LE α] (f : ι → α) : Prop :=
  ∃ K, ∀ᶠ i in U, f i ≤ K

namespace Cap

section
variable {U : Filter ι} {α : Type*} [Preorder α] {f g : ι → α}

lemma const (c : α) : Cap U (fun _ => c) := ⟨c, .of_forall fun _ => le_rfl⟩

lemma mono (h : Cap U f) (hle : ∀ᶠ i in U, g i ≤ f i) : Cap U g :=
  IsBoundedUnder.mono_le h hle

lemma of_le (h : Cap U f) (hle : ∀ i, g i ≤ f i) : Cap U g :=
  h.mono (.of_forall hle)

end

lemma mild {P : Pace ι} {f} (h : Cap P.U f) : P.Mild f := by
  obtain ⟨K,h⟩ := h
  exact (P.mild_const K).of_eventually_le h

end Cap

/-- Number of blocks grows at most polynomially in the inverse placement unit.
Specialization of polynomial growth as in PeriodRelations Pace.mild_log_of_poly and
PadicSchanuel.GrowthScale; stated directly in the ChargeScale parameters. -/
def ChargeScale.Polyn (b : ChargeScale ι) (f : ι → ℕ) : Prop :=
  ∃ k : ℕ, ∀ᶠ i in b.U, (f i : ℝ) ≤ (b.step i)⁻¹ ^ k

lemma ChargeScale.polyn_one (b : ChargeScale ι) : b.Polyn (fun _ => 1) := ⟨0, by simp⟩

/-- Normal-form PP presentation. The number of variables can be
absorbed by making a single tagged direct sum generator already
in row coordinates (equations + output). -/
structure Scroll (m : ValuedScale ι) (d : Bulk ι) (X : Frame ι) where
  pp : ∀ i, PP (X i)
  size : Cap m.U (fun i => (pp i).size / d i)
  rad : Cap m.U (fun i => (pp i).portLayout.rad / m.eps i)
  sites : Cap m.U (fun i => (pp i).portLayout.sites.card)
  field : ∀ i, InMat m.K (pp i).gen.mat

/-- Finite-resource predicate for "small": in addition to
the size budget, a budget on the number of Q-blocks. -/
inductive Carded : {X : Type} → Gen X → ℕ → ℝ → Prop
  | mono {X : Type} {g : Gen X} {n k : ℕ} {a b : ℝ}
      (s : Carded g n a) (h : n ≤ k) (l : a ≤ b) : Carded g k b
  | wire (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
      Carded (Gen.wire y X) 1 (Fintype.card X)
  | pulse {X : Type} [Fintype X] [Nonempty X] [DecidableEq X] (net : Tensor.Layout ℝ X) :
      Carded (Gen.pulse net) 1 (Fintype.card X)
  | void {X : Type} [IsEmpty X] (g : Gen X) : Carded g 1 0
  | push {X Y : Type} [Fintype X] {g : Gen X} {n a} (s : Carded g n a)
      (M : Matrix Y X ℂ) (h : Surj M) : Carded (g.push M h) n a
  | rows {X Y : Type} {g : Gen X} {n a} (s : Carded g n a)
      (f : Y → X) (h : Function.Injective f) : Carded (g.rows f h) n a
  | prod {X Y : Type} {g : Gen X} {k : Gen Y} {n l a b}
      (s : Carded g n a) (t : Carded k l b) :
      Carded (g.prod k) (n*l) (a*b)
  | sigma {I : Type} [Fintype I] [Nonempty I] {X : I → Type} {g : ∀ i, Gen (X i)}
      {n : ℕ} {a : I → ℝ} (s : ∀ i, Carded (g i) n (a i)) :
      Carded (Gen.sigma g) (Fintype.card I * n) (∑ i, a i)

namespace Scroll

variable {m : ValuedScale ι} {d : Bulk ι} {X : Frame ι}

@[ext] lemma ext {p q : Scroll m d X} (h : ∀ i, p.pp i = q.pp i) : p = q := by
  cases p; cases q; cases funext h; rfl

def Good (p : Scroll m d X) : Prop :=
  ∃ (n : ι → ℕ) (a : ι → ℝ), m.Polyn n ∧ Cap m.U (fun i => a i / d i) ∧
    ∀ i, Carded (p.pp i).gen (n i) (a i)

end Scroll

/-- Generator family. -/
structure BoundedGenerator (m : ValuedScale ι) (d : Bulk ι) (X : Frame ι) where
  gen : ∀ i, Gen (X i)
  dim : Cap m.U (fun i => X.dim i / d i)
  rad : Cap m.U (fun i => (gen i).portLayout.rad / m.eps i)
  sites : Cap m.U (fun i => (gen i).portLayout.sites.card)
  field : ∀ i, InMat m.K (gen i).mat

lemma cap_dim (U : Filter ι) (X : Reg ι) : Cap U (fun i => X.dim i / X.bulk i) := by
  simpa [div_self (X.dim_pos _).ne'] using (Cap.const (U := U) (1 : ℝ))

lemma atom_sites_card (y : ℝ) (X : Type) [Fintype X] [Nonempty X] :
    (PortLayout.atom y X).sites.card ≤ 2 := by
  have : (PortLayout.atom y X).sites ⊆ ({0, y} : Finset ℝ) := by
    intro z hz
    rcases ((PortLayout.mem_sites ..).mp hz) with rfl|hz
    · simp
    · have : z = y := Tensor.Layout.supp_atom _ _ hz
      simp [this]
  exact (Finset.card_le_card this).trans (by simpa using Finset.card_insert_le (0:ℝ) {y})

namespace BoundedGenerator
variable {m : ValuedScale ι} {d : Bulk ι} {X : Frame ι}

@[ext] lemma ext {p q : BoundedGenerator m d X} (h : ∀ i, p.gen i = q.gen i) : p = q := by
  cases p; cases q; cases funext h; rfl

@[implicit_reducible]
def scroll (g : BoundedGenerator m d X) : Scroll m d X where
  pp i := (g.gen i).pp
  size := by simpa only [PP.size_pp, Frame.dim] using g.dim
  rad := g.rad
  sites := g.sites
  field i := (g.field i).submatrix _ _

@[simp] lemma pp_scroll (g : BoundedGenerator m d X) (i) : g.scroll.pp i = (g.gen i).pp := rfl

lemma good_scroll (g : BoundedGenerator m d X) {n : ι → ℕ} {a : ι → ℝ}
    (hn : m.Polyn n) (ha : Cap m.U (fun i => a i / d i))
    (h : ∀ i, Carded (g.gen i) (n i) (a i)) : g.scroll.Good :=
  ⟨_, _, hn, ha, fun i => (h i).rows _ (Equiv.emptySum _ _).injective⟩

@[implicit_reducible]
def wire (m : ValuedScale ι) (X : Reg ι) (y : ι → ℝ)
    (h : Cap m.U (fun i => |y i| / m.eps i)) : BoundedGenerator m X.bulk X where
  gen i := Gen.wire (y i) (X i)
  dim := cap_dim ..
  rad := h.of_le fun _ => div_le_div_of_nonneg_right (PortLayout.rad_atom_le ..) (m.eps_pos _).le
  sites := (Cap.const 2).of_le fun _ => atom_sites_card ..
  field i := by rw [Gen.wire_mat]; exact .one

end BoundedGenerator

namespace Scroll

@[implicit_reducible]
def wire (m : ValuedScale ι) (X : Reg ι) (y : ι → ℝ)
    (h : Cap m.U (fun i => |y i| / m.eps i)) : Scroll m X.bulk X :=
  (BoundedGenerator.wire m X y h).scroll

@[implicit_reducible]
def origin (m : ValuedScale ι) (X : Reg ι) : Scroll m X.bulk X :=
  wire m X (fun _ => 0) (by simp; exact Cap.const _)

lemma good_wire (m : ValuedScale ι) (X : Reg ι) (y h) : (wire m X y h).Good :=
  (BoundedGenerator.wire m X y h).good_scroll m.polyn_one (cap_dim _ X) (fun _ => .wire ..)

lemma good_origin (m : ValuedScale ι) (X : Reg ι) : (origin m X).Good :=
  good_wire ..

@[simp] lemma pp_wire (m : ValuedScale ι) (X : Reg ι) (y h) (i) :
    (wire m X y h).pp i = .wire (y i) (X i) := rfl

@[simp] lemma pp_origin (m : ValuedScale ι) (X : Reg ι) (i) :
    (origin m X).pp i = .wire 0 (X i) := rfl

end Scroll
end OAI.NumberTheory.Transcendence.PeriodBounds
