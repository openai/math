module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Thin

/-!
# Decisions on a pair of reels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open MeasureTheory.Langlands

open _root_.MeasureTheory Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    (M : ThinMesh G)


abbrev Bits (n : ℕ) := Fin (M.N n)

def tile (n : ℕ) (i j : Bits M n) := M.cell n i ×ˢ M.cell n j

def tileAt (n : ℕ) (x : G × G) := tile M n (M.index n x.1) (M.index n x.2)

/-- Decided by tiles at level n. -/
def Resolved (n : ℕ) (A : Set (G × G)) := ∀ ⦃x⦄, x ∈ A → tileAt M n x ⊆ A

/-- Inner approximation by tiles. -/
def lit (n : ℕ) (A : Set (G × G)) := {x | tileAt M n x ⊆ A}

/-- Undecided part. -/
def dark (n : ℕ) (A : Set (G × G)) := (lit M n A)ᶜ ∩ (lit M n Aᶜ)ᶜ

lemma tileAt_eq {n i j} {x} (h : x ∈ tile M n i j) : tileAt M n x = tile M n i j := by
  rw [tileAt,(M.index_eq ..).mpr h.1,(M.index_eq ..).mpr h.2]

lemma tileAt_mem (n x) : x ∈ tileAt M n x := ⟨M.mem_index .., M.mem_index ..⟩

lemma tileAt_symm {n x y} (h : y ∈ tileAt M n x) : x ∈ tileAt M n y := by
  rw [tileAt_eq _ h]
  exact tileAt_mem ..

lemma tileAt_step (n x) : tileAt M (n+1) x ⊆ tileAt M n x := by
  obtain ⟨i,h⟩ := M.refine n (M.index (n+1) x.1)
  obtain ⟨j,k⟩ := M.refine n (M.index (n+1) x.2)
  have a : x ∈ tile M n i j := ⟨h (M.mem_index ..),k (M.mem_index ..)⟩
  rw [tileAt_eq _ a]
  exact Set.prod_mono h k

namespace Resolved
variable {M} {n : ℕ} {A B : Set (G × G)} (h : Resolved M n A)
include h

lemma step : Resolved M (n+1) A := fun _ m => (tileAt_step ..).trans (h m)

lemma compl : Resolved M n Aᶜ :=
  fun _ m _ i b => m (h b (tileAt_symm M i))

lemma inter (b : Resolved M n B) : Resolved M n (A ∩ B) :=
  fun _ m => subset_inter (h m.1) (b m.2)

lemma diff (b : Resolved M n B) : Resolved M n (A \ B) := h.inter b.compl

lemma full {i j} {x} (g : x ∈ tile M n i j) (a : x ∈ A) : tile M n i j ⊆ A := by
  rw [← tileAt_eq _ g]; exact h a

end Resolved

variable (n : ℕ) (A : Set (G × G))

lemma lit_resolved : Resolved M n (lit M n A) := by
  intro x a y h
  change tileAt M n y ⊆ _
  rw [tileAt_eq _ h]
  exact a

lemma lit_sub : lit M n A ⊆ A :=
  fun x h => (show tileAt M n x ⊆ A from h) (tileAt_mem ..)

lemma lit_step : lit M n A ⊆ lit M (n+1) A :=
  fun _ h => (tileAt_step ..).trans h

lemma dark_resolved : Resolved M n (dark M n A) :=
  (lit_resolved ..).compl.inter (lit_resolved ..).compl

lemma remainder : A \ lit M n A ⊆ dark M n A :=
  fun _ h => ⟨h.2, fun a => lit_sub _ _ _ a h.1⟩

lemma dark_change {x} (h : x ∈ dark M n A) :
    ∃ y ∈ tileAt M n x, ¬(x ∈ A ↔ y ∈ A) := by
  by_contra! e
  by_cases a : x ∈ A
  · exact h.1 (fun _ b => (e _ b).mp a)
  · exact h.2 (fun _ b => mt (e _ b).mpr a)

/-- Relative synchronized reading. -/
def ratio {T : Type} [Group T] (p : T × T) := p.1 * p.2⁻¹

lemma measurable_ratio {T : Type} [Group T] [MeasurableSpace T]
    [MeasurableMul₂ T] [MeasurableInv T] : Measurable (ratio (T := T)) :=
  measurable_fst.mul measurable_snd.inv

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
