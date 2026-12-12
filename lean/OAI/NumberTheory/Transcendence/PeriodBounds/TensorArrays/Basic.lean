/-
This file includes adaptations (modified code) of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Core` in this project; here
techniques for encoding/padding are used with the extra generality of
arbitrary tag data. And see Cloud.Sector (detect tags on support,
evaluate volumes); also including minor reused/adapted code as there.
Compare Template.Bin (one-site separator, binary case)
and Tensor.Flat.Semantics (heterogeneous direct sum).
See the project's credits; upstream
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Presentations

/-!
# Literal thermal PP syntax

For *Arithmetic estimates* B and *p-adic Schanuel* §7 and applications. This module develops the
**finite** (single-index, before taking the cloud limit) syntax.
The development extends and reuses the normal-form calculus of
OAI.NumberTheory.Transcendence.Schanuel.Presentation (and p version OAI.NumberTheory.Transcendence.PadicSchanuel.Cloud).

* `Stamp`: specification for tagging. This allows any local disjoint
  padding. To directly use price-level entropy identities, use tags
  everywhere (`AllAt`). But for recursive calculations, other choices
  can be particularly convenient.
* `Clay`: variables and their types.
* `Tablet`: PP equations+outputs (the stacked rows).
* `Tablet.pack`: encoded as normal-form PP, for given tag data.
  `Tablet.pp` is the standard choice (using `PortLayout.sigma`), which
  includes zero among the tag sites.

Colloquially "finite" here neither restricts scalars nor refers to
the cardinality of a value type. It means one stage of the limiting
construction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix
open scoped Classical

variable {X I : Type}

/-- Local injections of sectors with disjoint images.
We do not require tags at every site here. -/
structure Stamp (m : I → PortLayout) where
  portLayout : PortLayout
  ink : ∀ i, (m i).port → portLayout.port
  loc : ∀ i, (m i).net.Local portLayout.net (ink i)
  inj : Function.Injective (fun z : Σ i, (m i).port => ink z.1 z.2)

namespace Stamp

variable {m : I → PortLayout}

/-- Full tagging at this site set (which may include trivial legs). -/
structure AllAt (s : Stamp m) (w : Finset ℝ) : Prop where
  nonempty : w.Nonempty
  supp : s.portLayout.net.supp ⊆ w
  sep : ∀ y ∈ w, ∀ ⦃i j u v⦄, s.portLayout.net.rel y (s.ink i u) (s.ink j v) → i = j

lemma injective (s : Stamp m) (i : I) : Function.Injective (s.ink i) := by
  intro u v h
  simpa using s.inj (a₁ := ⟨i, u⟩) (a₂ := ⟨i, v⟩) h

lemma sector (s : Stamp m) {i j : I} {u v} (h : s.ink i u = s.ink j v) : i = j :=
  congrArg Sigma.fst (s.inj (a₁ := ⟨i, u⟩) (a₂ := ⟨j, v⟩) h)

variable {V : I → Type}

/-- Zero-pad the summands along the stamp. Each row has support
only in its own sector. -/
def mat (s : Stamp m) (a : ∀ i, Matrix (V i) (m i).port ℂ) :
    Matrix (Sigma V) s.portLayout.port ℂ :=
  of fun z => Function.extend (s.ink z.1) (a z.1 z.2) 0

lemma mat_ink (s : Stamp m) (a : ∀ i, Matrix (V i) (m i).port ℂ)
    (i : I) (x : V i) (p) :
    s.mat a ⟨i,x⟩ (s.ink i p) = a i x p :=
  (s.injective i).extend_apply (a i x) 0 p

lemma mat_zero (s : Stamp m) (a : ∀ i, Matrix (V i) (m i).port ℂ)
    (i : I) (x : V i) {p} (hp : p ∉ Set.range (s.ink i)) :
    s.mat a ⟨i,x⟩ p = 0 :=
  Function.extend_apply' (f := s.ink i) (a i x) 0 p hp

lemma mat_eval (s : Stamp m) (a : ∀ i, Matrix (V i) (m i).port ℂ)
    (v : s.portLayout.port → ℂ) (i : I) (x : V i) :
    (s.mat a *ᵥ v) ⟨i,x⟩ = (a i *ᵥ (v ∘ s.ink i)) x := by
  unfold mulVec dotProduct
  symm
  apply Fintype.sum_of_injective _ (s.injective i)
  · intro p hp
    exact mul_eq_zero_of_left (s.mat_zero a i x hp) _
  · intro p
    simp only [s.mat_ink, Function.comp_apply]

/-- Any port inputs can be filled together. -/
lemma fill (s : Stamp m) (v : ∀ i, (m i).port → ℂ) :
    ∃ b : s.portLayout.port → ℂ, ∀ i, b ∘ s.ink i = v i :=
  ⟨Function.extend _ (fun z : Σ i, (m i).port => v z.1 z.2) 0,
    fun i => funext fun p => s.inj.extend_apply (fun z => v z.1 z.2) 0 ⟨i,p⟩⟩

lemma mat_surj (s : Stamp m) (a : ∀ i, Matrix (V i) (m i).port ℂ)
    (h : ∀ i, Surj (a i)) : Surj (s.mat a) := by
  intro u
  choose v hv using fun i => h i (fun x => u ⟨i,x⟩)
  obtain ⟨b,hb⟩ := s.fill v
  refine ⟨b, ?_⟩
  ext ⟨i,x⟩
  rw [s.mat_eval, hb, hv]

section

variable (g : ∀ i, Gen (V i)) (s : Stamp (fun i => (g i).portLayout))

/-- Tag as a generator. -/
@[implicit_reducible]
def stack : Gen (Sigma V) where
  portLayout := s.portLayout
  mat := s.mat (fun i => (g i).mat)
  surj := s.mat_surj _ (fun i => (g i).surj)

lemma stack_ink (i : I) (x : V i) (p) :
    (s.stack g).mat ⟨i,x⟩ (s.ink i p) = (g i).mat x p := s.mat_ink (fun j => (g j).mat) i x p

lemma stack_zero (i : I) (x : V i) {p} (h : p ∉ Set.range (s.ink i)) :
    (s.stack g).mat ⟨i,x⟩ p = 0 := s.mat_zero (fun j => (g j).mat) i x h

lemma stack_eval (v : s.portLayout.port → ℂ) (i : I) (x : V i) :
    ((s.stack g).mat *ᵥ v) ⟨i,x⟩ = ((g i).mat *ᵥ (v ∘ s.ink i)) x :=
  s.mat_eval _ v i x

end

section

variable (m)

/-- Canonical Cloud stamp (nonempty family). -/
@[implicit_reducible]
def book [Fintype I] [Nonempty I] : Stamp m where
  portLayout := PortLayout.sigma m
  ink := PortLayout.tag m
  loc i := by intro y x x' h; exact (PortLayout.tag_rel ..).mpr h
  inj := PortLayout.tag_sigma_injective m

lemma book_allAt [Fintype I] [Nonempty I] :
    (book m).AllAt (PortLayout.tagSites m) where
  nonempty := ⟨0, PortLayout.zero_mem_tagSites _⟩
  supp := fun _ h => PortLayout.sites_sigma_subset _
    ((PortLayout.mem_sites ..).mpr (.inr h))
  sep _ hy _ _ _ _ := PortLayout.tag_sector _ hy

lemma book_stack [Fintype I] [Nonempty I] (g : ∀ i, Gen (V i)) :
    (book _).stack g = Gen.sigma g := rfl

def blank [IsEmpty I] : Stamp m where
  portLayout := PortLayout.atom 0 Unit
  ink i := isEmptyElim i
  loc i := isEmptyElim i
  inj := by rintro ⟨i,_⟩; exact (IsEmpty.false i).elim

/-- Standard choice, also covering the empty family. -/
def std [Fintype I] : Stamp m :=
  if _ : Nonempty I then book m
  else letI : IsEmpty I := not_nonempty_iff.mp ‹_›; blank m

lemma blank_allAt [IsEmpty I] {w : Finset ℝ} (hw : w.Nonempty) :
    (blank m).AllAt w where
  nonempty := hw
  supp := by rintro _ ⟨⟨⟩,⟨⟩,h⟩; exact (h (fun _ => rfl)).elim
  sep _ _ i := (IsEmpty.false i).elim

variable [Fintype I]

lemma std_book [Nonempty I] : std m = book m := dite_eq_left ‹_›

lemma std_blank [IsEmpty I] : std m = blank m := dite_eq_right (not_nonempty_iff.mpr ‹_›)

/-- Sites needed for all summands (including zero). -/
def sites : Finset ℝ := insert 0 (PortLayout.tagSites m)

lemma std_allAt : (std m).AllAt (sites m) := by
  rcases isEmpty_or_nonempty I with e|e
  · rw [std_blank]
    exact blank_allAt _ (Finset.insert_nonempty ..)
  · rw [std_book, sites, Finset.insert_eq_of_mem (PortLayout.zero_mem_tagSites m)]
    exact book_allAt m

end

lemma rel_ink (s : Stamp m) (i : I) (y u v) :
    s.portLayout.net.rel y (s.ink i u) (s.ink i v) ↔ (m i).net.rel y u v :=
  (s.loc i).rel_iff (s.injective i) y u v

lemma supp_ink (s : Stamp m) (i : I) : (m i).net.supp ⊆ s.portLayout.net.supp := by
  rintro y ⟨u,v,h⟩
  exact ⟨_, _, (s.rel_ink i y u v).not.mpr h⟩

lemma leg_sites (s : Stamp m) (i : I) : (m i).sites ⊆ s.portLayout.sites := by
  intro y hy
  rw [PortLayout.mem_sites] at hy ⊢
  exact hy.imp_right (fun h => s.supp_ink i h)

lemma sites_le [Fintype I] (s : Stamp m) : sites m ⊆ s.portLayout.sites := by
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl|hy
  · exact PortLayout.zero_mem_sites _
  obtain ⟨i,hi⟩ := (PortLayout.mem_tagSites ..).mp hy
  exact s.leg_sites i hi

lemma std_sites [Fintype I] (m : I → PortLayout) : (std m).portLayout.sites = sites m := by
  refine Finset.Subset.antisymm ?_ (std m).sites_le
  intro y hy
  rcases (PortLayout.mem_sites ..).mp hy with rfl|hy
  · exact Finset.mem_insert_self ..
  exact (std_allAt m).supp hy

lemma stack_inMat (K : Subfield ℂ) (g : ∀ i, Gen (V i))
    (s : Stamp (fun i => (g i).portLayout)) (h : ∀ i, InMat K (g i).mat) :
    InMat K (s.stack g).mat := by
  rintro ⟨i,x⟩ p
  by_cases hp : p ∈ Set.range (s.ink i)
  · obtain ⟨q,rfl⟩ := hp
    rw [s.stack_ink]
    exact h i x q
  · rw [s.stack_zero _ i x hp]
    exact K.zero_mem

end Stamp

namespace Stamp

/-- Full tag data exist for any allowed choice of sites.
Compare the standard choice using `PortLayout.sigma`; the same construction
works with any such sites, whether or not zero is among them. -/
theorem exists_allAt [Fintype I] (m : I → PortLayout) (w : Finset ℝ) (hw : w.Nonempty)
    (h : ∀ i, (m i).net.supp ⊆ w) :
    ∃ s : Stamp m, s.AllAt w := by
  rcases isEmpty_or_nonempty I with e|e
  · exact ⟨_, blank_allAt m hw⟩
  let n : PortLayout := {
    port := (∀ i, (m i).port) × (w → I)
    net := (Tensor.Layout.pi (fun i => (m i).net)).prod
      (Tensor.Layout.shared (fun y : w => (y : ℝ)) I) }
  let ink (i : I) (x : (m i).port) : n.port :=
    (Function.update (β := fun j => (m j).port)
      (fun _ => Classical.ofNonempty) i x, fun _ => i)
  have loc (i : I) : (m i).net.Local n.net (ink i) := by
    intro y u v r
    refine ⟨fun j => ?_, fun _ _ => rfl⟩
    by_cases e : j = i
    · subst j; simpa [ink]
    · simp [ink, e]
  obtain ⟨y,hy⟩ := hw
  have inj : Function.Injective (fun z : Σ i, (m i).port => ink z.1 z.2) := by
    rintro ⟨i,u⟩ ⟨j,v⟩ a
    have : i = j := congrArg (fun z : n.port => z.2 ⟨y,hy⟩) a
    subst j
    have : u = v := by simpa [ink] using congrArg (fun z : n.port => z.1 i) a
    cases this
    rfl
  refine ⟨⟨n,ink,loc,inj⟩, ⟨y,hy⟩, ?_, ?_⟩
  · intro z hz
    rcases Tensor.Layout.supp_prod _ _ hz with h'|h'
    · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp (Tensor.Layout.supp_pi _ h')
      exact h i hi
    · obtain ⟨t,ht⟩ := Set.mem_iUnion.mp (Tensor.Layout.supp_pi _ h')
      have : z = (t : ℝ) := Tensor.Layout.supp_atom _ _ ht
      exact this ▸ t.2
  · intro z hz i j u v a
    exact a.2 ⟨z,hz⟩ rfl

end Stamp

/-- Variable data: each variable ranges over an unrestricted column
in basis coordinates, carrying a generator as its type. -/
structure Clay where
  I : Type
  [index : Fintype I]
  V : I → Type
  [dim : ∀ i, Fintype (V i)]
  g : ∀ i, Gen (V i)

attribute [instance] Clay.index Clay.dim

/-- A Q variable. Standard coordinates; `net` gives the
product identification of coordinates with the joint wire basis.
Multiple wires at one site are bundled as a single site leg. -/
def Wire [Fintype X] (g : Gen X) : Prop :=
  ∃ (_ : Nonempty X) (net : Tensor.Layout ℝ X), g = Gen.pulse net

namespace Wire

variable [Fintype X]

lemma pulse [Nonempty X] [DecidableEq X] (net : Tensor.Layout ℝ X) : Wire (Gen.pulse net) :=
  ⟨inferInstance, net, by congr!⟩

lemma carded {g : Gen X} (h : Wire g) : Carded g 1 (Fintype.card X) := by
  rcases h with ⟨_,net,rfl⟩
  exact .pulse net

lemma inMat {g : Gen X} (h : Wire g) (K : Subfield ℂ) : InMat K g.mat := by
  rcases h with ⟨_,net,rfl⟩
  exact InMat.one

end Wire

namespace Clay

/-- Joint variable frame. -/
abbrev Var (c : Clay) := Sigma c.V

abbrev ms (c : Clay) (i : c.I) := (c.g i).portLayout
abbrev Ink (c : Clay) := Stamp c.ms

def number (c : Clay) := Fintype.card c.I
def size (c : Clay) : ℝ := Fintype.card c.Var

def Over (c : Clay) (K : Subfield ℂ) : Prop := ∀ i, InMat K (c.g i).mat

/-- Small: all variables Q. -/
def Thin (c : Clay) : Prop := ∀ i, Wire (c.g i)

abbrev std (c : Clay) := Stamp.std c.ms
abbrev stack (c : Clay) := c.std.stack c.g

/-- Sites in use, including zero. -/
abbrev sites (c : Clay) := Stamp.sites c.ms

lemma stack_sites (c : Clay) : c.stack.portLayout.sites = c.sites := Stamp.std_sites _

lemma Thin.over {c : Clay} (h : c.Thin) (K) : c.Over K := fun i => (h i).inMat K

lemma Thin.carded {c : Clay} (h : c.Thin) :
    Carded c.stack (max 1 c.number) c.size := by
  rcases isEmpty_or_nonempty c.I with e|e
  · simp only [number, Fintype.card_eq_zero, size, Nat.cast_zero]
    exact .void _
  · unfold Clay.stack Clay.std
    rw [Stamp.std_book, Stamp.book_stack]
    refine (Carded.sigma (fun i => (h i).carded)).mono ?_ ?_
    · simp [number]
    · simp [size, Var]

end Clay

/-- Presented lattice at the level of syntax.
The combined equation+output row matrix has full row rank. -/
structure Tablet (X : Type) where
  clay : Clay
  K : Type
  [fintype : Fintype K]
  rs : Matrix (K ⊕ X) clay.Var ℂ
  surj : Surj rs

attribute [instance] Tablet.fintype

namespace Tablet

variable (p : Tablet X)

def r := p.rs.submatrix Sum.inl id
def output := p.rs.submatrix Sum.inr id

lemma surj_r : Surj p.r := p.surj.rows Sum.inl_injective

/-- Variables solving the equations and giving the output. -/
def Sol (v : p.clay.Var → ℂ) (x : X → ℂ) : Prop := p.rs *ᵥ v = PP.pad p.K x

lemma exists_sol (x) : ∃ v, p.Sol v x := p.surj _

lemma sol_iff (v x) : p.Sol v x ↔ p.r *ᵥ v = 0 ∧ p.output *ᵥ v = x := by
  simp only [Sol, funext_iff]
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun i => h (.inr i)⟩
  · rintro ⟨a,b⟩ (i|i); exact a i; exact b i

lemma surj_stack {K Y : Type} [Fintype Y] {R : Matrix K Y ℂ} {S : Matrix X Y ℂ}
    (h : Surj R) (g : ∀ x, ∃ v, R *ᵥ v = 0 ∧ S *ᵥ v = x) :
    Surj (fromRows R S) := by
  intro w
  obtain ⟨v,hv⟩ := h (w ∘ Sum.inl)
  obtain ⟨u,a,b⟩ := g (w ∘ Sum.inr - S *ᵥ v)
  refine ⟨u + v, ?_⟩
  rw [fromRows_mulVec, mulVec_add, mulVec_add, a, b, sub_add_cancel, zero_add, hv]
  ext (i|i) <;> rfl

def Over (K : Subfield ℂ) : Prop := p.clay.Over K ∧ InMat K p.rs

@[implicit_reducible]
def pack (s : p.clay.Ink) : PP X where
  K := p.K
  gen := (s.stack p.clay.g).push p.rs p.surj

abbrev pp := p.pack p.clay.std

lemma pack_sol (s : p.clay.Ink) (v x) :
    (p.pack s).Sol v x ↔ p.Sol ((s.stack p.clay.g).mat *ᵥ v) x := by
  rw [Sol, mulVec_mulVec]
  rfl

lemma pack_size [Fintype X] (s : p.clay.Ink) : (p.pack s).size ≤ p.clay.size :=
  Nat.cast_le.mpr p.surj.card_le

lemma pack_cond (s : p.clay.Ink) :
    (p.pack s).cond = (s.stack p.clay.g).push p.r p.surj_r :=
  rfl

lemma Over.pack {p : Tablet X} {K} (h : p.Over K) (s : p.clay.Ink) :
    InMat K (p.pack s).gen.mat :=
  h.2.mul (s.stack_inMat K _ h.1)

end Tablet

/-! ## Families and complexity -/

variable {ι : Type}

/-- Stamp complexity admissibility. The modems use the corresponding
sites; site count includes zero and doesn't count any further sites used
solely by trivial legs. -/
structure FitsInk (m : ValuedScale ι) (c : ι → Clay) (s : ∀ i, (c i).Ink) : Prop where
  rad : Cap m.U (fun i => (s i).portLayout.rad / m.eps i)
  sites : Cap m.U (fun i => (s i).portLayout.sites.card)

/-- Admissibility of variable data at a positive dimension scale. -/
structure FitsClay (m : ValuedScale ι) (d : Bulk ι) (c : ι → Clay) : Prop where
  std : FitsInk m c (fun i => (c i).std)
  size : Cap m.U (fun i => (c i).size / d i)
  number : m.Polyn (fun i => max 1 (c i).number)
  field : ∀ i, (c i).Over m.K

/-- Admissibility of presentations. -/
structure Tray (m : ValuedScale ι) (d : Bulk ι) (X : Frame ι) (p : ∀ i, Tablet (X i)) : Prop where
  clay : FitsClay m d (fun i => (p i).clay)
  field : ∀ i, InMat m.K (p i).rs

namespace Tray

variable {m : ValuedScale ι} {d : Bulk ι} {W : Frame ι} {p : ∀ i, Tablet (W i)}

lemma over (t : Tray m d W p) (i) : (p i).Over m.K := ⟨t.clay.field i, t.field i⟩

@[implicit_reducible]
def pack (t : Tray m d W p) {s} (h : FitsInk m (fun i => (p i).clay) s) :
    Scroll m d W where
  pp i := (p i).pack (s i)
  size := t.clay.size.of_le
    (fun i => div_le_div_of_nonneg_right ((p i).pack_size _) (d.pos i).le)
  rad := h.rad
  sites := h.sites
  field i := (t.over i).pack _

/-- Encode with standard tags. -/
@[implicit_reducible]
def scroll (t : Tray m d W p) := t.pack t.clay.std

lemma good (t : Tray m d W p) (h : ∀ i, (p i).clay.Thin) : t.scroll.Good :=
  ⟨_, _, t.clay.number, t.clay.size, fun i => (h i).carded.push _ (p i).surj⟩

end Tray

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
