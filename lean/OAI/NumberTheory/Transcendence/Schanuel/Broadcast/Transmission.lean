module

public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Ultralimit
public import OAI.NumberTheory.Transcendence.Schanuel.Broadcast.Pattern

/-!
# Transmitting classical states

`TransmissionLaw` is the interface for obtaining a classical state space from a
thermal engine by choosing a replication pattern.

A `Transmission` has two ingredients:
* `Broadcast.Link`, before taking any ancient limit. Simply reinterpret
  engine states on replicated registers ("blocks") as broadcast states,
  rescaling distances and transporting all structure.
* `Broadcast.LimitEmbedding`, the inclusion of classical states in the ancient
  ultralimit of those spaces.

The additional compatibility required here is that state space flips can be
effected by running some gate in the engine, localized to the relevant
register, pointwise in the sequence defining the ancient state.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Circuit CAT Broadcast Broadcast.Late

variable {ι : Type} {w : Presentation.ThermalScale ι}

structure Broadcast.Link (E : ThermalSystem w) (P : Pattern w) (B : Broadcast) where
  early {X : Type} [Alphabet X] : B X ≃ E (P.block X)
  dist_early {X : Type} [Alphabet X] (x y : B X) :
    dist (early x) (early y) * √(Real.log P.k) = dist x y
  wMap_early {X : Type} [Alphabet X] : WMap (early (X := X))
  early_pack {X Y : Type} [Alphabet X] [Alphabet Y] (x : B X) (y : B Y) :
    early (x ⊠ y) = run (P.zip X Y) (early x ⊠ early y)
  early_run {X Y : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (x : B X) :
    early (run e x) = run (P.embed e) (early x)
  early_ghz (X : Type) [Alphabet X] {a b : ℝ} (h : a ≤ b) :
    early (B.ghz X a b) = P.ghz E X a b

namespace Broadcast.Link

variable {E : ThermalSystem w} {P : Pattern w} {B : Broadcast} (L : Link E P B)
  {X Y : Type} [Alphabet X] [Alphabet Y]

lemma dist_early_sq (x y : B X) :
    dist (L.early x) (L.early y) ^ 2 * Real.log P.k = dist x y ^ 2 := by
  rw [← L.dist_early, mul_pow, Real.sq_sqrt P.log_pos.le]

lemma dist_early_symm (x y : E (P.block X)) :
    dist (L.early.symm x) (L.early.symm y) = dist x y * √(Real.log P.k) := by
  rw [← L.dist_early, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma wMap_early_symm : WMap (L.early (X := X)).symm where
  continuous := by
    suffices LipschitzWith ⟨√(Real.log P.k), Real.sqrt_nonneg _⟩ (L.early (X := X)).symm
      from this.continuous
    exact LipschitzWith.of_dist_le_mul fun x y =>
      ((L.dist_early_symm x y).trans (mul_comm ..)).le
  map u v h := by
    apply L.early.injective
    rw [Equiv.apply_symm_apply]
    exact (L.wMap_early.map v u (fun z => by rw [← h, Equiv.apply_symm_apply])).symm

/-- Run a block gate in broadcast coordinates. -/
def act (g : P.block X ⇝ P.block Y) (x : B X) : B Y :=
  L.early.symm (run g (L.early x))

lemma early_act (g : P.block X ⇝ P.block Y) (x : B X) :
    L.early (L.act g x) = run g (L.early x) :=
  Equiv.apply_symm_apply _ _

lemma isometry_act (g : P.block X ⇝ P.block Y) : Isometry (L.act g) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [act, act, dist_early_symm, dist_run, dist_early]

lemma wMap_act (g : P.block X ⇝ P.block Y) : WMap (L.act g) :=
  L.wMap_early_symm.comp ((PreservesInterpolation.wMap_run g).comp L.wMap_early)

lemma act_id (x : B X) : L.act idG x = x :=
  L.early.injective (by rw [early_act, run_id])

lemma act_seq {Z : Type} [Alphabet Z] (g : P.block X ⇝ P.block Y) (h : P.block Y ⇝ P.block Z)
    (x : B X) :
    L.act (g ⨟ h) x = L.act h (L.act g x) :=
  L.early.injective (by rw [early_act, run_seq, early_act, early_act])

lemma act_embed (e : X ≃ Y) (x : B X) : L.act (P.embed e) x = run e x :=
  L.early.injective (by rw [early_act, early_run])

lemma act_par {U V : Type} [Alphabet U] [Alphabet V] (g : P.block X ⇝ P.block U)
    (h : P.block Y ⇝ P.block V) (x : B X) (y : B Y) :
    L.act (invG (P.zip X Y) ⨟ g ⨷ h ⨟ P.zip U V) (x ⊠ y) =
      L.act g x ⊠ L.act h y :=
  L.early.injective (by
    rw [early_act, early_pack, run_seq, run_inv, run_seq, run_par, early_pack, early_act, early_act])

end Broadcast.Link

structure Transmission (E : ThermalSystem w) (P : Pattern w) (B : Broadcast) (A : StateSpace)
    extends Link E P B, LimitEmbedding B A where
  lim_flipPair (X : Type) [Alphabet X] (n : ℕ) :
    ∃ g : P.block X ⇝ P.block X,
      ∀ (Y : Type) [Alphabet Y] (x : A (X × Y)) (b : ℕ → B (X × Y)),
        Lim b (put x) →
        Lim (fun j => toLink.act (invG (P.zip X Y) ⨟ g ⨷ idG ⨟ P.zip X Y) (b j))
          (put (A.flipPair n x))

class TransmissionLaw : Prop where
  exists_tr {ι : Type} {w : Presentation.ThermalScale ι} (E : ThermalSystem w) (P : Pattern w) :
    ∃ B A, Nonempty (Transmission E P B A)

end OAI.NumberTheory.Transcendence.Schanuel
