module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Length.H
import Mathlib.Tactic.Linarith

/-!
# Slab sizes
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gadget

open CategoryTheory.Langlands
open scoped Ac

variable {N : Ac} [Tensor N] {X Y Z : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable (G : Gadget N C)
variable {h s t : ℝ}

lemma slim_top (h) (X : N) : G.Slim h (⊤ : G.c.Cut X) := le_top

lemma floor_zero (X : N) : G.floor 0 X = ⊤ := Depths.D_zero _

lemma floor_full (X : N) : G.floor G.W X = ⊥ := G.killed X

lemma floor_anti (le : s ≤ t) (X : N) : G.floor t X ≤ G.floor s X :=
  Depths.D_anti le _

lemma leads_floor (h) (f : Mor X Y) : G.c.Leads (G.floor h X) f (G.floor h Y) :=
  Depths.push_D_le _ _

lemma thin_mono (h : ℝ) : Monotone (G.thin (X := X) h) :=
  fun _ _ le => sub_le_sub (G.c.size_mono le) le_rfl

lemma thin_full (A : G.c.Cut X) : G.thin G.W A = G.c.size A := by
  rw [thin, floor_full, G.c.size_bot, sub_zero]

lemma size_floor (h₀ : 0 ≤ h) (h₁ : h ≤ G.W) (X : N) :
    G.c.size (G.floor h X) = G.W * G.rank X - h * G.rank X := by
  change (len C).sb (Depths.D _ (G.ev X)) = _
  rw [Length.sb_D, G.len_ev, G.h, min_eq_left h₁, max_eq_left h₀]

lemma thin_top (h₀ : 0 ≤ h) (h₁ : h ≤ G.W) (X : N) :
    G.thin h (⊤ : G.c.Cut X) = h * G.rank X := by
  rw [thin, G.c.size_top, G.size_floor h₀ h₁, sub_sub_cancel]

lemma thin_le (h₀ : 0 ≤ h) (h₁ : h ≤ G.W) (A : G.c.Cut X) :
    G.thin h A ≤ h * G.rank X := by
  rw [← G.thin_top h₀ h₁]; exact G.thin_mono h le_top

lemma thin_nonneg {A : G.c.Cut X} (ha : G.Slim h A) :
    0 ≤ G.thin h A := sub_nonneg.mpr (G.c.size_mono ha)

lemma back_zero (A : G.c.Cut X) : G.back 0 A = A := by simp [back]

lemma le_back (s : ℝ) (A : G.c.Cut X) : A ≤ G.back s A := by
  intro x hx
  obtain ⟨y, rfl⟩ := Sb.mem_iff.mp hx
  change tau s (G.c.ev X) (A.incl y) ∈ A
  rw [← tau_nat_apply]
  exact A.incl_mem _

lemma back_mono (s : ℝ) : Monotone (G.back (X := X) s) :=
  (tau s _).pull_mono

lemma back_add (hs : 0 ≤ s) (ht : 0 ≤ t) (A : G.c.Cut X) :
    G.back (s + t) A = G.back t (G.back s A) := by
  unfold back; rw [add_comm, tau_add ht hs, Mor.seq_pull]

lemma back_mono_time (hs : 0 ≤ s) (le : s ≤ t) (A : G.c.Cut X) :
    G.back s A ≤ G.back t A := by
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le le
  rw [back_add _ hs ht]
  exact G.le_back ..

lemma back_full (A : G.c.Cut X) : G.back G.W A = ⊤ := by
  rw [back, killed_iff_tau.mp (show Depths.Killed G.W (G.c.ev X) from G.killed X)]
  simp

lemma size_back (hs : 0 ≤ s) (h₁ : s ≤ G.W) (A : G.c.Cut X) :
    G.c.size (G.back s A) = G.c.size (A ⊓ G.floor s X) + s * G.rank X := by
  unfold Palet.size back floor
  rw [Length.sb_pull, tau_range, tau_ker, Length.sb_K]
  change _ + (len C).h (G.ev X) s = _
  rw [G.h, min_eq_left h₁, max_eq_left hs]

lemma leads_back {A : G.c.Cut X} {B : G.c.Cut Y} {f : Mor X Y}
    (h : G.c.Leads A f B) (s) :
    G.c.Leads (G.back s A) f (G.back s B) := by
  rw [Palet.Leads, Palet.map_le] at *
  unfold back Palet.comap
  rw [← Mor.seq_pull, ← tau_nat, Mor.seq_pull]
  exact (tau s _).pull_mono h

lemma slab_slim (h s) (A : G.c.Cut X) : G.Slim h (G.slab h s A) := le_sup_right

lemma slab_mono (h s) : Monotone (G.slab (X := X) h s) :=
  fun _ _ le => sup_le_sup (G.back_mono s le) le_rfl

lemma slab_mono_time (h) (hs : 0 ≤ s) (le : s ≤ t) (A : G.c.Cut X) :
    G.slab h s A ≤ G.slab h t A :=
  sup_le_sup (G.back_mono_time hs le A) le_rfl

lemma slab_top (h s) (X : N) : G.slab h s (⊤ : G.c.Cut X) = ⊤ :=
  top_unique ((G.le_back s ⊤).trans le_sup_left)

lemma leads_slab {A : G.c.Cut X} {B : G.c.Cut Y} {f : Mor X Y}
    (hab : G.c.Leads A f B) (h s) :
    G.c.Leads (G.slab h s A) f (G.slab h s B) := by
  rw [Palet.Leads, slab, G.c.map_sup]
  exact sup_le_sup (G.leads_back hab s) (G.leads_floor h f)

lemma thin_slab (h₀ : 0 ≤ h) (h₁ : h ≤ G.W) (hs : 0 ≤ s) (A : G.c.Cut X) :
    G.thin h (G.slab h s A) =
      G.c.size (G.back s A) - G.c.size (G.back (s + h) A) + h * G.rank X := by
  rw [thin, slab, back_add _ hs h₀, G.size_back h₀ h₁]
  linarith only [G.c.modular (G.back s A) (G.floor h X)]

lemma slab_bot (hs : 0 ≤ s) (hh : 0 ≤ h) (le : s + h ≤ G.W) (X : N) :
    G.slab h s (⊥ : G.c.Cut X) = G.floor h X := by
  apply Eq.symm
  refine G.c.size_eq (G.slab_slim ..) ?_
  symm
  apply sub_eq_zero.mp
  rw [← thin, G.thin_slab hh (by linarith) hs,
    G.size_back hs (by linarith), G.size_back (add_nonneg hs hh) le]
  simp only [bot_inf_eq, G.c.size_bot, zero_add]
  linarith

end OAI.NumberTheory.Langlands.LatticeModifications.Gadget
