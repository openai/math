module

public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Masks
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Rack.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.KilnCross
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Staircase tests

* Stair: generalized input rail with intermediate stripes indexed by
  subsets U of axes.
* Shutter: output band with intermediate cuts for propagating each choice.
* Strike: corner motion for one choice.
* Exam: a binary rack supports the needed tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Strings

open CategoryTheory.Langlands

open Kiln Dust
open scoped Ac

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
variable [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {X Y Z D E : N} {α : Type}
variable (G : Gadget N C)

structure Stair (α : Type) (X : N) extends Band G X where
  stripe : Finset α → G.c.Cut X
  lower (U) : base ≤ stripe U
  upper (U) : stripe U ≤ cut
  blank : stripe ∅ = base

structure Shutter (α : Type) (Z : N) extends Screen G Z where
  win : Finset α → ℕ → G.c.Cut Z
  always (U k) : off ≤ win U k

variable {G}

def Stair.rail (s : Stair G α X) (J : Finset α) : Rail G X where
  toBand := s.toBand
  atK n := if n = 0 then s.base else s.stripe J
  lower n := by split; exact le_rfl; exact s.lower _
  upper n := by split; exact s.le; exact s.upper _
  zero := ite_eq_left rfl

lemma Stair.last (s : Stair G α X) (J : Finset α) :
    (s.rail J).atK J.card = s.stripe J := by
  simp only [rail]
  split
  · rw [Finset.card_eq_zero.mp ‹J.card = 0›, s.blank]
  · rfl

def Stair.fromCut (s : Stair G α X) (U : Finset α) (k : ℕ) :=
  if k = 0 then s.cut else s.stripe U

variable [DecidableEq α]

structure Strike (s : Stair G α X) (b : Shutter G α Z) (J : Finset α) (j : α) (k : ℕ)
    (f : Mor (X ⊗ₒ E) (Z ⊗ₒ E)) (e : ℝ) : Prop
    extends Plays s.toBand b.toScreen f e where
  falls {U} : U ⊆ J → j ∈ U →
    G.Finds (G.c.wr (s.fromCut U k) E) f (G.c.wr (b.win U k) E)
      (G.c.wr (s.stripe (U.erase j)) E) e
  detects {U} : U ⊆ J → j ∈ U →
    G.Finds (G.c.wr (s.fromCut U k) E) f (G.c.wr b.off E) (G.c.wr s.base E) e
  later {U} : U ⊆ J → j ∈ U → ∀ a < k,
    G.Hits (G.c.wr (s.stripe U) E) f (G.c.wr (b.win U a) E) e

variable {J : Finset α}

lemma Strike.cross {s : Stair G α X} {b : Shutter G α Z} {j k e}
    {f : Mor (X ⊗ₒ E) (Z ⊗ₒ E)} {g : Mor (X ⊗ₒ D) (Z ⊗ₒ D)}
    (t : Strike s b J j k f e) (h : G.c.Same f g) : Strike s b J j k g e :=
  ⟨t.toPlays.cross h, fun a v => (t.falls a v).cross h,
    fun a v => (t.detects a v).cross h,
    fun a v k l => (t.later a v k l).cross h⟩

def key {n : ℕ} : Option (Fin n) → ℕ
  | none => 0
  | some i => i.val + 1

lemma key_injective (n) : Function.Injective (@key n) := by
  rintro (_|i) (_|j) <;> simp [key, Fin.ext_iff]

lemma key_le {n} (i : Option (Fin n)) : key i ≤ n := by
  cases i
  · exact Nat.zero_le n
  · exact Fin.isLt _

def Silent (m : Mor E E) (f : Mor (X ⊗ₒ E) (Y ⊗ₒ E)) : Prop :=
  X ◁ₐ m ≫ₐ f = f ≫ₐ Y ◁ₐ m

variable {V W : Pair J → N}

structure Quiet (R : Rack J E X V W) (m : Mor E E) (i : Pair J) : Prop where
  lo : Silent m (R.lo i)
  hi : Silent m (R.hi i)
  side : Silent m (R.side i)

/-- Evidence at one edge. -/
structure Audition (s : Stair G α X) (R : Rack J E X V W)
    (i : Pair J) (b : Shutter G α (W i)) (r : ℕ+) (e : ℝ) where
  m : Masks r E
  f : Option (Fin r) → Mor (X ⊗ₒ E) (W i ⊗ₒ E)
  lo : R.lo i = f none
  hi : R.hi i = ∑ k, X ◁ₐ m.mask k ≫ₐ f (some k)
  strike k : Strike s b J i.j (key k) (f k) e
  quiet k (i' : Pair J) : i'.j ≠ i.j → Quiet R (m.mask k) i'

structure Exam (s : Stair G α X) (R : Rack J E X V W)
    (a : ∀ i, Band G (V i)) (b : ∀ i, Shutter G α (W i)) (M : ℕ) (e : ℝ) : Prop where
  pair i : ∃ r : ℕ+, (r : ℕ) ≤ M ∧ Nonempty (Audition s R i (b i) r e)
  side i : Kiln.Side (a i) (b i).toScreen (R.side i) e

/-! ### Accounting -/

variable {A : G.c.Cut X} {B : G.c.Cut Y} {e d : ℝ}

lemma hits_sum {ι : Type} {f : ι → Mor X Y} {t : Finset ι}
    (h : ∀ i ∈ t, G.Hits A (f i) B e) :
    G.Hits A (∑ i ∈ t, f i) B (t.card * e) := by
  refine (G.c.cost_sum_le ..).trans ((Finset.sum_le_sum h).trans ?_)
  simp

private lemma hits_recover_sum {ι : Type} [Fintype ι] {f : ι → Mor X Y} {i}
    (t : G.Hits A (∑ k, f k) B e) (h : ∀ k, k ≠ i → G.Hits A (f k) B d) :
    G.Hits A (f i) B (e + ((Fintype.card ι : ℝ)-1) * d) := by
  classical
  have u := hits_sum (t := Finset.univ.erase i) (fun _ m => h _ (Finset.mem_erase.mp m).1)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub,
    Nat.cast_one] at u
  · rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at t
    simpa using t.sub u
  · exact Fintype.card_pos_iff.mpr ⟨i⟩

lemma hits_recover {n : ℕ} {f : Option (Fin n) → Mor X Y} {i}
    (t : G.Hits A (f none - ∑ k, f (some k)) B e)
    (h : ∀ k, k ≠ i → G.Hits A (f k) B d) :
    G.Hits A (f i) B (e + n * d) := by
  let g : Option (Fin n) → Mor X Y
    | none => f none
    | some k => -f (some k)
  have t' : G.Hits A (∑ k, g k) B e := by
    rw [Fintype.sum_option]
    simpa only [g, Finset.sum_neg_distrib, ← sub_eq_add_neg] using t
  have h' (k) (a : k ≠ i) : G.Hits A (g k) B d := by
    cases k
    · exact h _ a
    · exact (h _ a).neg
  have w := hits_recover_sum t' h'
  rw [Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    at w
  cases i
  · exact w
  · simpa only [g, neg_neg] using w.neg

lemma hits_mask {p : Mor X (Y ⊗ₒ E)} (h : G.Hits A p (G.c.wr B E) e) (m : Mor E E) :
    G.Hits A (p ≫ₐ Y ◁ₐ m) (G.c.wr B E) e :=
  (h.seq (Gadget.hits_zero_of_leads (G.c.post _ _))).up (add_zero e).le

lemma hits_detect {r} {m : Masks r E} {p : Mor X (Y ⊗ₒ E)}
    (h : ∀ k, G.Hits A (p ≫ₐ Y ◁ₐ m.mask k) (G.c.wr B E) e) :
    G.Hits A p (G.c.wr B E) ((r : ℕ) * e) := by
  obtain ⟨a,t⟩ := m.detect
  have w := hits_sum (t := Finset.univ) (fun k _ => hits_mask (h k) (a k))
  simpa only [Mor.seq_assoc, ← wl_seq, ← Mor.seq_sum, ← tMap_sum, t, tMap_aid,
    Mor.seq_aid, Finset.card_univ, Fintype.card_fin] using w

end OAI.NumberTheory.Langlands.LatticeModifications.Strings
