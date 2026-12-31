module

public import OAI.NumberTheory.Langlands.CatLimit
public import OAI.NumberTheory.Langlands.Serre.Exhibits
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# The two-stage interpretation of a measured ultralimit

Instead of quotienting families by those whose ultralimit length is zero,
first form the category ultraproduct (restricted to admissible objects),
with arrows families modulo eventual equality; then take the Serre quotient
for the induced length on that ultraproduct.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v w

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

private theorem zero_iff {D : Ac} [Abel D] {X Y Z : D} {f : Mor X Y} {g : Mor Y Z}
    (h : ShortExactA f g) :
    IsZeroA Y ↔ IsZeroA X ∧ IsZeroA Z := by
  simp only [IsZeroA.iff_elements]
  constructor
  · intro hy
    refine ⟨fun _ => h.monic ((hy _).trans (hy _).symm), ?_⟩
    intro z
    obtain ⟨y,rfl⟩ := h.epic z
    rw [hy y]
    simp
  · rintro ⟨hx,hz⟩ y
    obtain ⟨x,rfl⟩ := (h.exact y).mp (hz _)
    rw [hx x]
    simp

/-- Serre class of eventually zero families. -/
def aeZero : Serre P.Seq where
  null X := ∀ᶠ i in U.f, IsZeroA (P.eval i X)
  zero := Eventually.of_forall fun _ => IsZeroA.zero _
  exact _ _ _ _ _ h := by
    rw [← eventually_and]
    exact eventually_congr (Eventually.of_forall fun i => zero_iff (P.eval_exact i h))

theorem aeZero_weak {X Y : P.Seq} (f : Mor X Y) :
    P.aeZero.Weak f ↔ ∀ᶠ i in U.f, ((P.eval i).map f).IsIso := by
  simp only [Mor.isIso_iff, Serre.map_monic (P.eval_exact _),
    Serre.map_epic (P.eval_exact _), eventually_and]
  rfl

theorem aeZero_vanishes (X : P.Seq) (h : P.aeZero.null X) :
    P.seqLength X = 0 := by
  apply tendsto_nhds_unique (P.tendsto_seqLength X)
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with i hi
  exact ((P.weight i).isZero hi).symm

variable [Serre.Available.{max u v}]

/-- The category ultraproduct stage. -/
opaque aeQuo : P.aeZero.Quo := P.aeZero.quo

theorem aeQuo_map {X Y : P.Seq} (f g : Mor X Y) :
    P.aeQuo.F.map f = P.aeQuo.F.map g ↔
      ∀ᶠ i in U.f, (P.eval i).map f = (P.eval i).map g := by
  rw [← sub_eq_zero, ← AF.map_sub, Serre.Quo.map_eq_zero_iff]
  change (∀ᶠ i in U.f, IsZeroA _) ↔ _
  apply eventually_congr
  exact Eventually.of_forall fun i => by
    rw [← Serre.map_eq_zero (P.eval_exact i), AF.map_sub, sub_eq_zero]

theorem aeQuo_monic {X Y : P.Seq} (f : Mor X Y) :
    (P.aeQuo.F.map f).Monic ↔ ∀ᶠ i in U.f, ((P.eval i).map f).Monic := by
  simp only [Serre.Quo.map_monic_iff, Serre.map_monic (P.eval_exact _)]
  rfl

theorem aeQuo_epic {X Y : P.Seq} (f : Mor X Y) :
    (P.aeQuo.F.map f).Epic ↔ ∀ᶠ i in U.f, ((P.eval i).map f).Epic := by
  simp only [Serre.Quo.map_epic_iff, Serre.map_epic (P.eval_exact _)]
  rfl

theorem aeQuo_isIso {X Y : P.Seq} (f : Mor X Y) :
    (P.aeQuo.F.map f).IsIso ↔ ∀ᶠ i in U.f, ((P.eval i).map f).IsIso :=
  (P.aeQuo.map_isIso_iff f).trans (P.aeZero_weak f)

theorem aeQuo_full : P.aeQuo.F.Full := by
  intro X Y g
  obtain ⟨A,s,f,w,h⟩ := P.aeQuo.right_roof g
  have w' := (P.aeZero_weak s).mp w
  unfold Mor.IsIso at w'
  obtain ⟨t, ht⟩ := U.eventually_exists.mp w'
  let b := P.seqMor X A t
  have e : P.aeQuo.F.map (b ≫ₐ s) = P.aeQuo.F.map (aid _) := by
    rw [P.aeQuo_map]
    filter_upwards [ht] with i hi
    rw [AF.map_seq, AF.map_aid]
    exact hi.2
  exact ⟨b ≫ₐ f, by rw [AF.map_seq, ← h, ← Mor.seq_assoc,
      ← AF.map_seq, e, AF.map_aid, Mor.aid_seq]⟩

def aeLength : Length P.aeQuo.cat ℝ≥0∞ :=
  P.aeQuo.length P.seqLength P.aeZero_vanishes

theorem aeLength_map (X : P.Seq) :
    P.aeLength (P.aeQuo.F X) = P.seqLength X := rfl

theorem ae_inverts : P.q.Inverts P.aeZero.Weak :=
  Serre.inverts P.q_exact fun X h =>
    (P.quo.null_iff_isZero X).mp (P.aeZero_vanishes X h)

/-- Quotient by ultralimit length as second stage. -/
@[instance_reducible]
def aeDrop : AF P.aeQuo.cat P.cat :=
  P.aeQuo.desc P.q P.ae_inverts

theorem aeDrop_apply (X : P.Seq) :
    P.aeDrop (P.aeQuo.F X) = P.q X := rfl

theorem aeDrop_map {X Y : P.Seq} (f : Mor X Y) :
    P.aeDrop.map (P.aeQuo.F.map f) = P.q.map f :=
  P.aeQuo.desc_map _ _ f

theorem ae_seq_drop :
    P.aeQuo.F.seq P.aeDrop = P.q :=
  P.aeQuo.seq_desc _ _

theorem aeDrop_exhibits : Serre.Exhibits.{_,_,w} P.aeLength.serre P.aeDrop :=
  P.aeQuo.exhibits.cancel
    (P.aeQuo.desc_exact _ _ P.q_exact)
    (fun X => P.quo.null_iff_isZero (P.aeQuo.repr X))
    (T := P.negligible)
    (by rw [P.ae_seq_drop]; exact P.quo.exhibits)

end OAI.NumberTheory.Langlands.ULPlan
