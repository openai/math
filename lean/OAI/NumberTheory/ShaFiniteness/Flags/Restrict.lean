module

public import OAI.NumberTheory.ShaFiniteness.Flags.Lives
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Restricting flags and symmetries to a complete sublattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR

variable {L M : Type*} [RankLat L] [RankLat M]
variable {X Y : Type*} [Flags X] [Flags Y]

lemma Embed.isometry_push {f : Obj X → Obj Y} (hf : Embed 1 f) :
    Isometry (push f : X → Y) := by
  refine Isometry.of_dist_eq fun x y => (sq_eq_sq₀ dist_nonneg dist_nonneg).mp ?_
  rw [hf.dist_push_sq, one_mul]

lemma _root_.CompleteSublattice.embed (S : CompleteSublattice L) :
    Embed 1 ((↑) : S → L) where
  nonneg := zero_le_one
  top := rfl
  mono _ _ := id
  len_eq _ := (one_mul _).symm
  inf _ _ := rfl

variable {S : CompleteSublattice (Obj X)} [FTh S]

/-- Restrict a flag to the sublattice where it lives. -/
def Lives.restrict {x : X} (hx : Lives S x) : F S :=
  assemble _ (fun t => (⟨cut x t, hx t⟩ : S))

lemma Lives.cut_restrict {x : X} (hx : Lives S x) (t : ℝ) :
    cut hx.restrict t = (⟨cut x t, hx t⟩ : S) := by
  unfold Lives.restrict
  rw [cut_assemble]
  exact ⟨(isFil_cut x).anti, fun t => tendsto_subtype_rng.mpr ((isFil_cut x).left t),
    (isFil_cut x).tail⟩

/-- Include flags on a complete sublattice. -/
abbrev pushSub (y : F S) : X := push ((↑) : S → Obj X) y

lemma cut_pushSub (y : F S) (t : ℝ) : cut (pushSub y) t = Subtype.val (cut y t : S) :=
  S.embed.toPush.cut_push (X := F S) y t

lemma isometry_pushSub : Isometry (pushSub : F S → X) :=
  S.embed.isometry_push

lemma Lives.pushSub_restrict {x : X} (hx : Lives S x) : pushSub hx.restrict = x :=
  cut_ext fun t => by rw [cut_pushSub, hx.cut_restrict]

lemma lives_pushSub (y : F S) : Lives S (pushSub y) := by
  intro t
  rw [cut_pushSub]
  exact Subtype.property _

lemma restrict_pushSub (y : F S) : (lives_pushSub y).restrict = y :=
  isometry_pushSub.injective (lives_pushSub y).pushSub_restrict

/-- Restrict an isomorphism to complete sublattices in correspondence. -/
def RIso.restrict (e : RIso L M) (S : CompleteSublattice L) (T : CompleteSublattice M)
    (h : ∀ U, U ∈ S ↔ e U ∈ T) : RIso S T where
  toOrderIso := {
    toEquiv := e.toOrderIso.toEquiv.subtypeEquiv h
    map_rel_iff' := e.toOrderIso.map_rel_iff
  }
  len_eq U := e.len_eq U

lemma RIso.coe_restrict (e : RIso L M) (S : CompleteSublattice L) (T : CompleteSublattice M)
    (h) (U : S) : ↑(e.restrict S T h U) = e U :=
  rfl

end OAI.NumberTheory.ShaFiniteness
