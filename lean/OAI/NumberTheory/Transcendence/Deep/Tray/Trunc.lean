module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Cut
public import OAI.NumberTheory.Transcendence.Deep.Tray.ExtendLog
public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue

/-!
# Truncation of trays

An `IsTrunc` morphism is strict on logs and an `IsCut` on frames.
`T.trunc L` truncates by killing all filtration degrees from `L` on.
The projection `T.toTrunc L` has the expected universal property.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

open Function
variable {A T S : Tray} {L L' : ℕ∞}

lemma Frame.Hom.IsCut.j_surjective {R R' : Frame} {φ : R.Hom R'}
    (h : φ.IsCut L) : Surjective φ.j := by
  rintro ⟨y, hy⟩
  obtain ⟨x, hx, rfl⟩ := h.lifts_J hy
  exact ⟨⟨x, hx⟩, rfl⟩

lemma subsingleton_of_level_zero (ha : T.At 0) : Subsingleton T := by
  have h (x : T) : x = 0 := ha.eq_zero (i := 0) le_rfl (by simp)
  exact ⟨fun x y => (h x).trans (h y).symm⟩

lemma subsingleton_log_of_level_zero (ha : T.At 0) : Subsingleton T.log.M := by
  have := subsingleton_of_level_zero ha
  have h (m : T.log.M) : 1 = m :=
    T.isLog.inj (by simp) (GA.Piece.ext (Subsingleton.elim ..))
  exact ⟨fun x y => (h x).symm.trans (h y)⟩

namespace Hom

/-- The target is the quotient tray by `T.EF L`. -/
structure IsTrunc (φ : T.Hom S) (L : ℕ∞) : Prop extends Frame.Hom.IsCut φ.toFrame L where
  strict : φ.log.IsStrict

namespace IsTrunc
variable {φ : T.Hom S} (h : φ.IsTrunc L)
include h

lemma res_isIso (hl : 1 ≤ L) : φ.res.IsIso :=
  .of_strict T.res_isLog S.res_isLog (res_strict h.strict)
    ⟨res_ring_injective_iff.mpr (fun _ => (h.mem_J_iff hl).mp),
     res_ring_surjective h.f0_surjective⟩

lemma map_surjective : Surjective φ.map := by
  by_cases hz : L = 0
  · have := subsingleton_log_of_level_zero (hz ▸ h.level)
    exact fun _ => ⟨1, Subsingleton.elim ..⟩
  · exact (PLRing.Hom.term_surjective.mp
      (Hom.term_surjective h.j_surjective
        (h.res_isIso (Order.one_le_iff_ne_zero.mpr hz)).term_bijective.surjective)).2

lemma term_surjective : Surjective φ.src.term :=
  PLRing.Hom.term_surjective.mpr ⟨h.f0_surjective, h.map_surjective⟩

lemma cancel {g g' : S.Hom A} : g.comp φ = g'.comp φ ↔ g = g' :=
  ⟨cancel_right h.surjective h.map_surjective, fun e => e ▸ rfl⟩

section
variable (ψ : T.Hom A) (ha : A.At L)

/-- Descent across a truncation. -/
def lift : S.Hom A :=
  desc h.strict ψ _ (h.toIsCut.lift_comp ψ.toFrame ha)

lemma lift_toFrame : (h.lift ψ ha).toFrame = h.toIsCut.lift ψ.toFrame ha := rfl

@[simp] lemma lift_comp : (h.lift ψ ha).comp φ = ψ := desc_comp ..

@[simp] lemma lift_f (x) : (h.lift ψ ha).f (φ.f x) = ψ.f x :=
  congr_f (h.lift_comp ψ ha) x

@[simp] lemma lift_f0 (x) : (h.lift ψ ha).f0 (φ.f0 x) = ψ.f0 x :=
  congr_f0 (h.lift_comp ψ ha) x

@[simp] lemma lift_map (m) : (h.lift ψ ha).map (φ.map m) = ψ.map m :=
  congr_map (h.lift_comp ψ ha) m

end

lemma isIso (ha : T.At L) : φ.IsIso := by
  refine Hom.isIso (h.lift_comp (id T) ha) (h.cancel.mp ?_)
  rw [comp_assoc, lift_comp, comp_id, id_comp]

lemma of_comp {g : S.Hom A} (k : (g.comp φ).IsTrunc L') : g.IsTrunc L' :=
  ⟨h.toIsCut.of_comp k.toIsCut, .of_comp k.strict h.strict⟩

omit h in
lemma comp {g : S.Hom A} (k : g.IsTrunc L') (h : φ.IsTrunc L) (le : L' ≤ L) :
    (g.comp φ).IsTrunc L' :=
  ⟨k.toIsCut.comp h.toIsCut le, k.strict.comp h.strict⟩

lemma comp_iff {g : S.Hom A} (le : L' ≤ L) :
    (g.comp φ).IsTrunc L' ↔ g.IsTrunc L' :=
  ⟨h.of_comp, fun k => k.comp h le⟩

end IsTrunc

lemma IsIso.isTrunc {φ : T.Hom S} (h : φ.IsIso) (ha : T.At L) :
    φ.IsTrunc L :=
  ⟨h.toIsoFrame.isCut ha, h.src.strict⟩

lemma IsTrunc.iso_iff {φ : T.Hom S} (h : φ.IsTrunc L) {g : S.Hom A} :
    g.IsIso ↔ (g.comp φ).IsTrunc L :=
  (show g.IsIso ↔ g.IsTrunc L from
    ⟨(·.isTrunc h.level), (·.isIso h.level)⟩).trans (h.comp_iff le_rfl).symm

end Hom

section
variable (T L)

/-- Truncation. The underlying frame is `T.cut L`. -/
def trunc : Tray :=
  T.extendLog (T.toCut L) ((T.toCut_isCut L).unitOK T.unitOK)

/-- Canonical projection. -/
def toTrunc : T.Hom (T.trunc L) :=
  T.toExtend (T.toCut L) _

lemma trunc_toFrame : (T.trunc L).toFrame = T.cut L := rfl

lemma toTrunc_toFrame : (T.toTrunc L).toFrame = T.toCut L := rfl

lemma toTrunc_isTrunc : (T.toTrunc L).IsTrunc L :=
  ⟨T.toCut_isCut L, T.toExtend_strict ..⟩

lemma trunc_level : (T.trunc L).At L := (T.toTrunc_isTrunc L).level

end

lemma trunc_cancel {g g' : (T.trunc L).Hom S} :
    g.comp (T.toTrunc L) = g'.comp (T.toTrunc L) ↔ g = g' :=
  (T.toTrunc_isTrunc L).cancel

lemma toTrunc_res_isIso (T : Tray) (hl : 1 ≤ L) : (T.toTrunc L).res.IsIso :=
  (T.toTrunc_isTrunc L).res_isIso hl

lemma toTrunc_isIso (ha : T.At L) : (T.toTrunc L).IsIso :=
  (T.toTrunc_isTrunc L).isIso ha

namespace Hom
section
variable (φ : T.Hom S) (ha : S.At L)

/-- Lift from the truncation. -/
def truncLift : (T.trunc L).Hom S :=
  (T.toTrunc_isTrunc L).lift φ ha

lemma truncLift_toFrame : (φ.truncLift ha).toFrame = (T.toCut_isCut L).lift φ.toFrame ha :=
  rfl

@[simp] lemma truncLift_comp : (φ.truncLift ha).comp (T.toTrunc L) = φ :=
  IsTrunc.lift_comp ..

@[simp] lemma truncLift_f (x) : (φ.truncLift ha).f ((T.toTrunc L).f x) = φ.f x :=
  congr_f (truncLift_comp φ ha) x

@[simp] lemma truncLift_f0 (x) : (φ.truncLift ha).f0 ((T.toTrunc L).f0 x) = φ.f0 x :=
  congr_f0 (truncLift_comp φ ha) x

@[simp] lemma truncLift_map (m) : (φ.truncLift ha).map ((T.toTrunc L).map m) = φ.map m :=
  congr_map (truncLift_comp φ ha) m

lemma truncLift_iso_iff : (φ.truncLift ha).IsIso ↔ φ.IsTrunc L := by
  rw [(T.toTrunc_isTrunc L).iso_iff, truncLift_comp]

end

/-- Criterion by universality (tested on the two candidate quotients). -/
lemma isTrunc {φ : T.Hom S} (ha : S.At L)
    (extend : ∃ g : S.Hom (T.trunc L), g.comp φ = T.toTrunc L)
    (unique : ∀ f : S.Hom S, f.comp φ = φ → f = id S) : φ.IsTrunc L := by
  obtain ⟨g, hg⟩ := extend
  rw [← truncLift_iso_iff φ ha]
  refine isIso (σ := g) (trunc_cancel.mp ?_) (unique _ ?_)
  · rw [comp_assoc, truncLift_comp, hg, id_comp]
  · rw [comp_assoc, hg, truncLift_comp]

section
variable (φ : T.Hom S) (le : L' ≤ L)

/-- Map on truncations, optionally changing level. -/
def truncMap : (T.trunc L).Hom (S.trunc L') :=
  ((S.toTrunc L').comp φ).truncLift ((S.trunc_level L').mono le)

lemma truncMap_toFrame : (φ.truncMap le).toFrame = φ.cutMap le := rfl

@[simp] lemma truncMap_comp : (φ.truncMap le).comp (T.toTrunc L) = (S.toTrunc L').comp φ :=
  truncLift_comp ..

@[simp] lemma truncMap_f (x) :
    (φ.truncMap le).f ((T.toTrunc L).f x) = (S.toTrunc L').f (φ.f x) :=
  congr_f (truncMap_comp φ le) x

@[simp] lemma truncMap_f0 (x) :
    (φ.truncMap le).f0 ((T.toTrunc L).f0 x) = (S.toTrunc L').f0 (φ.f0 x) :=
  congr_f0 (truncMap_comp φ le) x

@[simp] lemma truncMap_map (m) :
    (φ.truncMap le).map ((T.toTrunc L).map m) = (S.toTrunc L').map (φ.map m) :=
  congr_map (truncMap_comp φ le) m

end

@[simp] lemma id_truncMap (T : Tray) (L : ℕ∞) :
    (id T).truncMap (le_refl L) = id _ :=
  trunc_cancel.mp (by simp)

lemma comp_truncMap (ψ : S.Hom A) (φ : T.Hom S) {L''} (h : L'' ≤ L') (k : L' ≤ L) :
    (ψ.comp φ).truncMap (h.trans k) = (ψ.truncMap h).comp (φ.truncMap k) :=
  trunc_cancel.mp (by rw [truncMap_comp, comp_assoc, truncMap_comp,
    ← comp_assoc (ψ.truncMap _), truncMap_comp, comp_assoc])

lemma IsTrunc.truncMap {φ : T.Hom S} {K} (h : φ.IsTrunc K) (le : L' ≤ L) (k : L' ≤ K) :
    (φ.truncMap le).IsTrunc L' :=
  (T.toTrunc_isTrunc L).of_comp (by
    rw [truncMap_comp]
    exact (S.toTrunc_isTrunc L').comp h k)

lemma IsTrunc.truncMap_isIso {φ : T.Hom S} {K} (h : φ.IsTrunc K) (k : L ≤ K) :
    (φ.truncMap (le_refl L)).IsIso :=
  (h.truncMap le_rfl k).isIso (T.trunc_level L)

lemma IsIso.truncMap {φ : T.Hom S} (h : φ.IsIso) (L : ℕ∞) :
    (φ.truncMap (le_refl L)).IsIso :=
  (h.isTrunc T.at_top).truncMap_isIso le_top

end Hom
end OAI.NumberTheory.Transcendence.Tray
