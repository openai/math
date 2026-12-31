module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.AbelBipro
public import OAI.NumberTheory.Langlands.Length.LengthBipro

/-!
# Piling cuts onto a biproduct

* `pile`: direct sum cut, on any model of the biproduct.
* `block` (defined with board receipts) as a special case.
* `Piled`: block characterization by compatibility with inclusions and projections.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet

open scoped Ac

variable {N : Ac.{0}} [Tensor N]
variable {C : Ac} [Abel C] [Measured C]
variable {G : Palet N C} {ι κ : Type}

section Leads
variable {X Y Z : N} {A : G.Cut X} {B : G.Cut Y} {C₁ : G.Cut Z}

theorem leads_aid : G.Leads A (aid X) A := (G.moves_aid _).leads

theorem leads_zero : G.Leads A (0 : Mor X Y) B := by simp [Leads, map]

theorem leads_apply {f : Mor X Y} :
    G.Leads A f B ↔ ∀ x ∈ A, G.ev.map f x ∈ B :=
  G.map_le f

theorem Leads.add {f g : Mor X Y} (h : G.Leads A f B) (k : G.Leads A g B) :
    G.Leads A (f + g) B := by
  rw [leads_apply, AF.map_add]
  intro x hx
  simpa using B.add_mem (leads_apply.mp h x hx) (leads_apply.mp k x hx)

theorem Leads.neg {f : Mor X Y} (h : G.Leads A f B) : G.Leads A (-f) B := by
  rw [leads_apply, AF.map_neg]
  intro x hx
  simpa using B.neg_mem (leads_apply.mp h x hx)

theorem leads_sum {f : ι → Mor X Y} (h : ∀ i, G.Leads A (f i) B)
    (s : Finset ι) : G.Leads A (∑ i ∈ s, f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show G.Leads A 0 B from leads_zero)
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h _).add ih

end Leads

variable {X : ι → N} {Y : κ → N}

variable (G)

/-- Pile cuts onto a biproduct. -/
def pile [Finite ι] (P : BiproData X) (a : ∀ i, G.Cut (X i)) :
    G.Cut P.obj :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup fun i => G.map (P.incl i) (a i)

/-- Criterion for a cut to be a direct sum. -/
structure Piled (P : BiproData X) (a : ∀ i, G.Cut (X i)) (A : G.Cut P.obj) : Prop where
  incl (i) : G.Leads (a i) (P.incl i) A
  proj (i) : G.Leads A (P.proj i) (a i)

variable [Finite ι] [Finite κ]

theorem pile_le {P : BiproData X} {a : ∀ i, G.Cut (X i)} {A : G.Cut P.obj} :
    G.pile P a ≤ A ↔ ∀ i, G.Leads (a i) (P.incl i) A := by
  let := Fintype.ofFinite ι
  simp [pile, Finset.sup_le_iff, Leads]

theorem piled (P : BiproData X) (a : ∀ i, G.Cut (X i)) :
    G.Piled P a (G.pile P a) := by
  refine ⟨G.pile_le.mp le_rfl, fun i => (G.map_le _).mpr <| G.pile_le.mpr fun j => ?_⟩
  rw [Leads, ← map_le, ← map_seq]
  by_cases h : j = i
  · subst i; rw [P.diag]; exact leads_aid
  · rw [P.off h]; exact leads_zero

theorem block_piled (a : ∀ i, G.Cut (X i)) :
    G.Piled (biproData X) a (G.block a) :=
  G.piled _ a

namespace Piled

variable {G}
variable {P : BiproData X} {a : ∀ i, G.Cut (X i)} {A : G.Cut P.obj}
variable {Q : BiproData Y} {b : ∀ i, G.Cut (Y i)} {B : G.Cut Q.obj}

theorem src (h : G.Piled P a A) {Z : N} {D : G.Cut Z} {f : Mor P.obj Z} :
    G.Leads A f D ↔ ∀ i, G.Leads (a i) (P.incl i ≫ₐ f) D := by
  refine ⟨fun k i => (h.incl i).seq k, fun k => ?_⟩
  let := Fintype.ofFinite ι
  rw [← Mor.aid_seq f, ← P.total, Mor.sum_seq]
  apply leads_sum; intro i
  rw [Mor.seq_assoc]; exact (h.proj i).seq (k i)

theorem tgt (h : G.Piled P a A) {Z : N} {D : G.Cut Z} {f : Mor Z P.obj} :
    G.Leads D f A ↔ ∀ i, G.Leads D (f ≫ₐ P.proj i) (a i) := by
  refine ⟨fun k i => k.seq (h.proj i), fun k => ?_⟩
  let := Fintype.ofFinite ι
  rw [← Mor.seq_aid f, ← P.total, Mor.seq_sum]
  apply leads_sum; intro i
  rw [← Mor.seq_assoc]; exact (k i).seq (h.incl i)

theorem rectangle (h : G.Piled P a A) (k : G.Piled Q b B)
    (f : Mor P.obj Q.obj) :
    G.Leads A f B ↔ ∀ j i, G.Leads (a i) (P.incl i ≫ₐ f ≫ₐ Q.proj j) (b j) :=
  k.tgt.trans (forall_congr' fun _ => h.src)

theorem unique (h : G.Piled P a A) {A' : G.Cut P.obj} (k : G.Piled P a A') :
    A = A' := by
  apply le_antisymm
  · rw [← G.map_aid A, ← Leads, h.src]
    simpa using k.incl
  · rw [← G.map_aid A', ← Leads, k.src]
    simpa using h.incl

theorem value (h : G.Piled P a A) :
    A = G.pile P a :=
  h.unique (G.piled ..)

/-- Naturality criterion for an arrow of aggregates to move aggregate
cuts by the given moves on terms. It suffices to compare inclusions.
-/
theorem natural {X' : ι → N} {P' : BiproData X'} {a' : ∀ i, G.Cut (X' i)}
    {A' : G.Cut P'.obj}
    (h : G.Piled P a A) (h' : G.Piled P' a' A')
    {e : ∀ i, Mor (X i) (X' i)} (he : ∀ i, G.Moves (a i) (e i) (a' i))
    {f : Mor P.obj P'.obj} (hf : f.IsIso)
    (sq : ∀ i, P.incl i ≫ₐ f = e i ≫ₐ P'.incl i) : G.Moves A f A' := by
  refine ⟨hf, le_antisymm (h.src.mpr (fun i => ?_)) ?_⟩
  · rw [sq]; exact (he i).leads.seq (h'.incl i)
  · rw [h'.value, pile_le]
    intro i
    rw [Leads, ← (he i).eq, ← map_seq, ← sq, map_seq]
    exact G.map_mono f (h.incl i)

theorem toBlock (h : G.Piled P a A) :
    G.Moves A P.iso.hom (G.block a) := by
  apply h.natural (G.block_piled _) (fun i => G.moves_aid _) P.iso.hom_isIso
  intro i
  rw [Mor.aid_seq]
  exact P.incl_iso_hom i

theorem cost (h : G.Piled P a A) (k : G.Piled Q b B) (f : Mor P.obj Q.obj) :
    G.cost A f B = G.charge a (fun j i => P.incl i ≫ₐ f ≫ₐ Q.proj j) b := by
  apply h.toBlock.cost k.toBlock
  apply P.ext_out; intro i
  apply bipro.ext_in; intro j
  simp only [Mor.seq_assoc, Q.iso_hom_proj]
  rw [← Mor.seq_assoc (P.incl i) P.iso.hom, P.incl_iso_hom, ← bipro.entry, bipro.entry_matrix]

theorem wr (h : G.Piled P a A) (E : N) :
    G.Piled ((tRight E).mapBipro P) (fun i => G.wr (a i) E) (G.wr A E) :=
  ⟨fun i => (h.incl i).wr _, fun i => (h.proj i).wr _⟩

end Piled

theorem charge_wr (a : ∀ i, G.Cut (X i)) (f : ∀ j i, Mor (X i) (Y j))
    (b : ∀ j, G.Cut (Y j)) (E : N) :
    G.charge (fun i => G.wr (a i) E) (fun j i => f j i ▷ₐ E)
        (fun j => G.wr (b j) E) = G.charge a f b * G.rank E := by
  conv_rhs => rw [charge]
  erw [← G.cost_wr, ((G.block_piled a).wr E).cost ((G.block_piled b).wr E)]
  congr 1
  funext j i
  change _ = (bipro.incl X i) ▷ₐ E ≫ₐ _ ≫ₐ (bipro.proj Y j) ▷ₐ E
  rw [← wr_seq, ← wr_seq, ← bipro.entry, bipro.entry_matrix]

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {C : Ac} [Abel C] [Measured C]
variable {ι : Type} {X : ι → N} (G : Palet N C)

theorem prod_block [Finite ι] (a : ∀ i, G.Cut (X i)) :
    (G.ev.biproIso X).hom.push (G.block a) = Sb.prodPi a := by
  apply le_antisymm
  · rw [Sb.le_prodPi_iff]; intro i
    rw [← Mor.seq_push, AF.biproIso_hom_proj]
    exact (G.block_piled a).proj i
  · rw [Sb.prodPi_le_iff]; intro i
    rw [← AF.incl_biproIso_hom, ← Mor.push_le_iff, Mor.seq_push]
    exact Mor.push_mono _ ((G.block_piled a).incl i)

variable [Fintype ι]

theorem block_size (a : ∀ i, G.Cut (X i)) :
    G.size (G.block a) = ∑ i, G.size (a i) := by
  rw [size, ← (len C).sb_push_monic (G.ev.biproIso X).hom_monic, G.prod_block, Length.sb_prodPi]
  rfl

theorem Piled.size {G : Palet N C} {P : BiproData X} {a : ∀ i, G.Cut (X i)}
    {A : G.Cut P.obj} (h : G.Piled P a A) :
    G.size A = ∑ i, G.size (a i) :=
  h.toBlock.size.symm.trans (G.block_size a)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet

variable {N : Ac.{0}} [Tensor N] {C : Ac} [Abel C] [Measured C]
variable {ι : Type} [Finite ι] {X : ι → N} {G : Palet N C}
variable {P : BiproData X} {a b : ∀ i, G.Cut (X i)} {A B : G.Cut P.obj}

namespace Piled

omit [Finite ι] in
theorem map_proj (h : G.Piled P a A) (i : ι) :
    G.map (P.proj i) A = a i := by
  apply le_antisymm (h.proj i)
  have k := G.map_mono (P.proj i) (h.incl i)
  rwa [← map_seq, P.diag, map_aid] at k

theorem le (h : G.Piled P a A) (k : G.Piled P b B) :
    A ≤ B ↔ ∀ i, a i ≤ b i := by
  refine ⟨fun e i => ?_, fun e => ?_⟩
  · rw [← h.map_proj, ← k.map_proj]
    exact G.map_mono _ e
  · rw [h.value, pile_le]
    exact fun i => (k.incl i).mono (e i) le_rfl

omit [Finite ι] in
theorem sup (h : G.Piled P a A) (k : G.Piled P b B) :
    G.Piled P (fun i => a i ⊔ b i) (A ⊔ B) where
  incl i := by rw [Leads, map_sup]; exact sup_le_sup (h.incl i) (k.incl i)
  proj i := by rw [Leads, map_sup]; exact sup_le_sup (h.proj i) (k.proj i)

omit [Finite ι] in
theorem inf (h : G.Piled P a A) (k : G.Piled P b B) :
    G.Piled P (fun i => a i ⊓ b i) (A ⊓ B) where
  incl i := le_inf ((h.incl i).mono inf_le_left le_rfl) ((k.incl i).mono inf_le_right le_rfl)
  proj i := le_inf ((h.proj i).mono inf_le_left le_rfl) ((k.proj i).mono inf_le_right le_rfl)

end Piled

variable (G)

theorem block_le :
    G.block a ≤ G.block b ↔ ∀ i, a i ≤ b i :=
  (G.block_piled a).le (G.block_piled b)

theorem block_sup (a b : ∀ i, G.Cut (X i)) :
    G.block (fun i => a i ⊔ b i) = G.block a ⊔ G.block b :=
  ((G.block_piled a).sup (G.block_piled b)).value.symm

theorem block_inf (a b : ∀ i, G.Cut (X i)) :
    G.block (fun i => a i ⊓ b i) = G.block a ⊓ G.block b :=
  ((G.block_piled a).inf (G.block_piled b)).value.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Palet
