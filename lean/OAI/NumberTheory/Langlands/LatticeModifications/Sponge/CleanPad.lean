module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Deficit
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Batten
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Spectator padding

Deficit after adding an arbitrary spectator is bounded by the original
deficit times spectator mass, via disjoint-support symmetry and
asymptotic replication. Thus the scalar bound also controls passive
rectangles on the padded wire.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge

open CategoryTheory.Langlands

/-!
## Left padding in a lamp
-/

section
open PIT
open scoped Ac

variable {B : Bench} {X Y Z D E : B.N}

/-- Left pad of a cut. -/
def ahead (p : Lamp B) (K : p.Cut X) (E : B.N) : p.Cut (E ⊗ₒ X) :=
  (p.eval.map (tBraid E X).inv).push (p.wr K E)

variable {p : Lamp B} (h : p.Bright)
include h

lemma ahead_range (v : Mor (p.eval Z) (p.eval X)) (E : B.N) :
    ahead p v.range E = (p.eye.active.wl E v).range := by
  erw [ahead, h.wr_range, Active.wl,
      (p.eval.iso (tBraid E Z)).hom_epic.range_seq, Mor.range_seq]

lemma ahead_goes {f : Mor (p.eval D) (p.eval E)} {v : Mor (p.eval X) (p.eval X)}
    (c : p.eye.active.Commute f v) :
    (p.eye.active.wr f X).push (ahead p v.range D) ≤ ahead p v.range E := by
  rw [ahead_range h, ahead_range h, ← Mor.range_seq, ← c, Mor.range_seq]
  exact Mor.push_le_range _ _

lemma ahead_wr (K : p.Cut X) (f : Mor D E) :
    (p.eval.map (f ▷ₐ X)).push (ahead p K D) ≤ ahead p K E := by
  obtain ⟨v,rfl⟩ := h.rich.range K
  rw [← p.eye.active.wr_passive]
  exact ahead_goes h (.passive_left ..)

/-- For same-rank ancillas, choose a fresh active mover. -/
lemma ahead_move (K : p.Cut X) (e : B.rank D = B.rank E) :
    ∃ f : IsoA (p.eval D) (p.eval E),
      (p.eye.active.wr f.hom X).push (ahead p K D) ≤ ahead p K E := by
  obtain ⟨v,rfl⟩ := h.rich.range K
  obtain ⟨t,ht,hv⟩ := B.s.exists_tiny v
  obtain ⟨f,hf⟩ := B.iso_bank (B.S.bank_top.sdiff ht) e
  have d : Disjoint (⊤ \ t) t := by simp [disjoint_iff]
  have c := hf.commute hv d
  refine ⟨p.eye.view.iso f, ahead_goes h ?_⟩
  change p.eye.active.Commute (p.eye.map f.hom) (p.eye.map v)
  unfold Active.Commute
  rw [← p.eye.map_wr, ← p.eye.map_wl, ← p.eye.map_wl, ← p.eye.map_seq,
      ← p.eye.map_seq, c]

lemma ahead_unit (K : p.Cut X) :
    (p.eval.map (tLUnit X).hom).push (ahead p K (tUnit _)) = K := by
  rw [ahead, ← Mor.seq_push, ← AF.map_seq, ← tBraid_tRUnit,
      ← Mor.seq_assoc, IsoA.inv_hom, Mor.aid_seq]
  exact h.wr_unit _

end

/-!
## Additivity of optimized deficit in a padding parameter

This does not require that a maximizing subobject split as the
direct sum of two such. The upper bound comes from intersection
and projection.
-/

section
open scoped Ac

variable {N C : Ac} [Abel C]
variable (F G : AF N C) (X Y : N)

private lemma sumL : ShortExactA
    (F.map (bip.inl : Mor X (bip X Y))) (F.map bip.snd) :=
  .of_split (by rw [← AF.map_seq]; simp)
    (F.map bip.inr) (by rw [← AF.map_seq]; simp)
    (F.map bip.fst) (by rw [← AF.map_seq]; simp)
    (F.map_bip_total X Y)

private lemma sumR : ShortExactA
    (F.map (bip.inr : Mor Y (bip X Y))) (F.map bip.fst) :=
  .of_split (by rw [← AF.map_seq]; simp)
    (F.map bip.inl) (by rw [← AF.map_seq]; simp)
    (F.map bip.snd) (by rw [← AF.map_seq]; simp)
    ((add_comm ..).trans (F.map_bip_total X Y))

private lemma sum_disj :
    (F.map (bip.inl : Mor X (bip X Y))).range ⊓ (F.map bip.inr).range = ⊥ := by
  rw [(sumL F X Y).exact.range, ← Mor.push_pull, ← Mor.ker_seq, ← AF.map_seq]
  simp

variable [Measured C]

theorem deficit_sum
    (w : ∀ T, Sb (F T) → Sb (G T)) (K : ∀ T, Sb (G T))
    (ws : ∀ T U V, w T (U ⊔ V) = w T U ⊔ w T V)
    (wp : ∀ {T Z} (f : Mor T Z) U, w Z ((F.map f).push U) = (G.map f).push (w T U))
    (kp : ∀ {T Z} (f : Mor T Z), (G.map f).push (K T) ≤ K Z)
    (s : ℝ) :
    deficit (w (bip X Y)) (K (bip X Y)) s =
      deficit (w X) (K X) s + deficit (w Y) (K Y) s := by
  apply le_antisymm
  · refine deficit_le_extension _ (sumL F X Y).monic (sumL F X Y).exact.range
      (sumL G X Y).monic (sumL G X Y).exact.range
      ?_ (fun U => (wp _ U).le) ?_ (kp _)
    · intro U
      rw [← Mor.push_le_iff, ← wp, Mor.push_pull, ← sup_eq_right, ← ws]
      exact congrArg _ (sup_eq_right.mpr inf_le_left)
    · refine le_trans ?_ (kp (T := bip X Y) bip.fst)
      have j := (G.map bip.inl).push_pull (K (bip X Y))
      have l := (G.map bip.fst).push_mono (le_trans j.le inf_le_left)
      rw [← Mor.seq_push, ← AF.map_seq] at l
      simpa using l
  · exact deficit_le_joint _ (sumL F X Y).monic (sumR F X Y).monic
      (sum_disj F X Y) (G.map bip.inl) (G.map bip.inr) (ws _)
      (fun U => (wp _ U).le) (fun U => (wp _ U).le) (kp _) (kp _)

end

/-!
## Annual loss and padding bound

Optimize over subobjects **in the lamp**; the ancillary variable E
is passive. On it the optimized deficit is nonnegative, additive, and
depends only on rank. The last point uses an active isomorphism
chosen fresh relative to a representative of the kernel, so that the
whiskered copies of the kernel are compatible.
-/

section
open PIT
open scoped Ac

variable {B : Bench} {X Y Z D E : B.N}

variable (p : Lamp B)

def loss (K : p.Cut (X ⊗ₒ Y)) (s : ℝ) : ℝ :=
  deficit (fun U => p.wr U Y) K s

/-- Pad E on the left of X. -/
def wideBatten (X Y E : B.N) : p.Cut (E ⊗ₒ X) → p.Cut (E ⊗ₒ (X ⊗ₒ Y)) :=
  batten p (tAssoc E X Y).hom

def wideLoss (K : p.Cut (X ⊗ₒ Y)) (s : ℝ) (E : B.N) : ℝ :=
  deficit (wideBatten p X Y E) (ahead p K E) s

variable {p} (h : p.Bright)
include h

lemma wideBatten_push (f : Mor (p.eval D) (p.eval E)) (U : p.Cut (D ⊗ₒ X)) :
    wideBatten p X Y E ((p.eye.active.wr f X).push U) =
      (p.eye.active.wr f (X ⊗ₒ Y)).push (wideBatten p X Y D U) := by
  apply batten_push h
  exact (p.eye.active.wr_assoc f X Y).symm

variable (K : p.Cut (X ⊗ₒ Y)) (s : ℝ)

lemma loss_nonneg : 0 ≤ loss p K s :=
  deficit_nonneg _ _ _ (h.wr_bot ..)

lemma wideLoss_nonneg (E : B.N) : 0 ≤ wideLoss p K s E := by
  apply deficit_nonneg
  rw [wideBatten, batten, h.wr_bot, Mor.push_bot]

lemma wideLoss_same (e : B.rank D = B.rank E) :
    wideLoss p K s D ≤ wideLoss p K s E := by
  obtain ⟨f,c⟩ := ahead_move h K e
  exact deficit_le_monic s (p.eye.active.wrIso f X).hom_monic _
    (fun U => (wideBatten_push h f.hom U).le) c

lemma wideLoss_bip (D E : B.N) :
    wideLoss p K s (bip D E) = wideLoss p K s D + wideLoss p K s E := by
  refine deficit_sum ((tRight X).seq p.eval) ((tRight (X ⊗ₒ Y)).seq p.eval)
    D E (wideBatten p X Y) (ahead p K) ?_ ?_ (fun f => ahead_wr h K f) _
  · intro T U V
    simp only [wideBatten, batten, h.wr_sup, Mor.push_sup]
  · intro T Z f U
    change wideBatten p X Y Z ((p.eval.map (f ▷ₐ X)).push U) =
      (p.eval.map (f ▷ₐ _)).push _
    rw [← p.eye.active.wr_passive, ← p.eye.active.wr_passive]
    exact wideBatten_push h _ _

lemma wideLoss_unit : wideLoss p K s (tUnit _) ≤ loss p K s := by
  refine deficit_le_monic s (p.eval.iso (tLUnit X)).hom_monic
    (p.eval.map (tLUnit (X ⊗ₒ Y)).hom) ?_ (ahead_unit h K).le
  intro U
  change p.wr ((p.eval.map (tLUnit X).hom).push U) Y ≤ _
  rw [h.wr_push, wideBatten, batten, ← Mor.seq_push, ← AF.map_seq, tAssoc_tLUnit]
  exact le_of_eq (congrArg (fun f => Mor.push f _) (p.eye.active.wr_passive _ _))

theorem padded_loss (E : B.N) :
    wideLoss p K s E ≤ loss p K s * B.rank E := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (wideLoss_unit h K s) (B.rank_nonneg E))
  exact padding_le B.rank (wideLoss p K s) B.rank_nonneg (wideLoss_nonneg h K s)
    (fun _ _ => wideLoss_same h K s)
    (fun _ _ => ⟨_, B.rank_bip .., wideLoss_bip h K s ..⟩)
    B.has_rank B.rank_unit _

theorem padded_gate (U : p.Cut (E ⊗ₒ X)) :
    s * rk U ≤ gap (wideBatten p X Y E U) (ahead p K E) + loss p K s * B.rank E :=
  deficit_le_iff.mp (padded_loss h K s E) U

end

/-!
## The rectangle estimate in a passive category
-/

section
open PIT
open scoped Ac

variable {B : Bench} {X Y Z D E : B.N}

variable [Abel B.N] [Measured B.N]
variable {p : Lamp B} (h : p.Bright) (sc : p.eval.Scales 1)
include h sc

lemma wr_passive (V : Sb X) (Y : B.N) :
    p.wr (p.eval.sub V) Y = p.eval.sub ((tRight Y).sub V) := by
  change p.wr (p.eval.map V.incl).range Y =
    p.eval.sub ((V.incl ▷ₐ Y).range)
  erw [h.wr_range, p.eye.active.wr_passive, sc.exact.sub_range]

lemma ahead_passive (V : Sb X) (Y : B.N) :
    ahead p (p.eval.sub V) Y = p.eval.sub ((tLeft Y).sub V) := by
  change ahead p (p.eval.map V.incl).range Y =
    p.eval.sub ((Y ◁ₐ V.incl).range)
  erw [ahead_range h, p.eye.active.wl_passive, sc.exact.sub_range]

omit h in
lemma sub_gap (K L : Sb X) :
    gap (p.eval.sub K) (p.eval.sub L) = gap K L := by
  have r (S : Sb X) : rk (p.eval.sub S) = rk S := sc.sb_eq S
  rw [gap, gap, ← sc.exact.sub_inf, r, r]

theorem passive_cost (K : Sb (X ⊗ₒ Y)) (U : Sb (E ⊗ₒ X)) (s : ℝ) :
    s * rk U ≤
      gap ((tAssoc ..).hom.push ((tRight Y).sub U)) ((tLeft E).sub K)
        + loss p (p.eval.sub K) s * B.rank E := by
  have r : rk (p.eval.sub U) = rk U := sc.sb_eq U
  have c := padded_gate h (p.eval.sub K) s (p.eval.sub U)
  rwa [wideBatten, batten, wr_passive h sc, ← sc.exact.sub_push, ahead_passive h sc,
       sub_gap sc, r] at c

end

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
