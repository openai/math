module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.WindowMetrics
public import OAI.NumberTheory.Transcendence.PeriodBounds.LimitStates.Slope
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.BandSplitting

/-!
# Marker amplitudes

A marker is a step (cut label digits into low, high; cold, hot respectively).
It is an object even without bandwidth restrictions, as is clear by transport
through a quasi-isomorphism in LimitStates. (So the uncapped step too is close to
a capped representative.)

Large integral matrices still give arrows between markers if each *entry*
fits: label map from j to k permits entries scaled like the ratio
of amplitudes cutting k and j respectively.

Adapting `OAI.NumberTheory.Transcendence.Schanuel.Digit.Step`, in particular map_steps.
Integral here; raw matrix block argument via nonnegative entries.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open DigitWindows Filter Topology
open scoped Alphabet
namespace LimitStates

variable {ι : Type} [Digit] {I J : Type} [Finite I] {X : ι → DigitBand I}

variable [Arena.Facts]

namespace Obj

/-- Mark: cut label digits individually; low = cold, high = hot. -/
def mark (B : Batch ι) (t : Therm) (X : ι → DigitBand I) (c : ι → I → ℤ) :
    MDeck B X :=
  relabel (fun i => ((X i).cut (c i)).split.symm)
    (pack (anchor B _ t.l) (anchor B _ t.u))

end Obj

variable [CyclicCoordinates.Claims]

omit [Arena.Facts] in
lemma Scale.qiso_split (S : Scale ι) (w : Tendsto S.weight S.U (𝓝 0))
    {L H : ι → DigitBand I} (p : ∀ i, (X i).Parts (L i) (H i)) :
    S.QuasiAdditiveEquiv (fun i => (p i).split) := by
  apply Scale.Thin.of_encard_bound (fun _ => 2 ^ Nat.card I)
  · apply le_of_eq
    rw [Scale.eval_eq_zero_iff]
    simpa only [zero_mul] using w.mul_const _
  refine .of_forall (fun i =>
    Set.encard_le_coe_iff_finite_ncard_le.mpr ⟨Set.finite_range _, ?_⟩)
  simpa only [carrySet, ← sub_add_eq_sub_sub] using (p i).byte

variable {B : Batch ι} (w : Tendsto B.weight B.U (𝓝 0))
include w

omit [Arena.Facts] in
lemma markQ (X : ι → DigitBand I) (c : ι → I → ℤ) :
    B.QuasiAdditiveEquiv (fun i => ((X i).cut (c i)).split) :=
  Scale.qiso_split _ w _

namespace Obj

variable (t : Therm) (X : ι → DigitBand I) (c : ι → I → ℤ)

lemma band_mark : Band t.l t.u (mark B t X c) :=
  ((band_anchor _ _ le_rfl t.le).pack (band_anchor _ _ t.le le_rfl)).relabel (markQ w X c).symm

lemma lowBits_mark :
    (mark B t X c).lowBits (fun i => (X i).low (c i)) = anchor B _ t.l := by
  let p i := (X i).cut (c i)
  have r := Eventually.of_forall (f := B.U) (fun i => (p i).widths.lo)
  apply le_antisymm _ (((band_mark w t X c).lowBits r).lower)
  have f := (map_from_relabel (markQ w X c).symm).mp
    (map_down r (mark B t X c))
  refine le_of_map_id ((f.comp (map_inl ..)).congr fun i x => ?_)
  rw [← (p i).widths.proj]
  exact congrArg Prod.fst ((p i).split.apply_symm_apply (x, 0))

lemma highBits_mark :
    (mark B t X c).highBits (fun i => (X i).high (c i)) = anchor B _ t.u := by
  let p i := (X i).cut (c i)
  have r := Eventually.of_forall (f := B.U) (fun i => (p i).widths.hi)
  apply le_antisymm (((band_mark w t X c).highBits r).upper)
  have f := (map_to_relabel (markQ w X c).symm).mp
    (map_up r (mark B t X c))
  refine le_of_map_id (((map_snd ..).comp f).congr fun i x => ?_)
  rw [← (p i).widths.incl]
  exact congrArg Prod.snd ((p i).split.apply_symm_apply (0, x))

lemma sq_mark {a : MDeck B X} {x : Raw B _} (hx : x.Shows a) :
    Raw.sq (fun i => (X i).steps (B.arena i) t (c i)) x =
      sq (mark B t X c) a :=
  (Raw.Shows.pack (Raw.shows_anchor ..) (Raw.shows_anchor ..)).sq_run_eq
    (markQ w X c).symm hx

lemma eq_mark [B.Slender X] {a : MDeck B X} {x : Raw B _}
    (hx : x.Shows a)
    (d : Raw.sq (fun i => (X i).steps (B.arena i) t (c i)) x = 0) :
    a = mark B t X c := by
  rw [sq_mark w t X c hx] at d
  exact ((sq_eq_zero_iff_of_mass_le (B.mass_eq _).le).mp d).symm

variable [Finite J]

/-- Any map with thin low-to-high block. -/
lemma map_mark (Y : ι → DigitBand J) (d : ι → J → ℤ)
    {f : ∀ i, Labels (X i) → Labels (Y i)} (hf : B.QuasiAdditive f)
    (thin : B.Thin (fun i x =>
      (((Y i).cut (d i)).split
        (f i (((X i).cut (c i)).split.symm (x, 0)))).2)) :
    Map f (mark B t X c) (mark B t Y d) := by
  refine (map_from_relabel (markQ w X c).symm).mpr ?_
  refine (map_from_pack (hf.comp (markQ w X c).symm.quasi)).mpr ⟨?_, ?_⟩
  · apply (map_to_relabel (markQ w Y d).symm).mpr
    refine map_to_pack.mpr ⟨map_anchor ?_ _, map_thin thin ..⟩
    exact .comp .fst ((markQ w Y d).quasi.comp (hf.comp
      ((markQ w X c).symm.quasi.comp .inl)))
  exact (map_anchor (hf.comp ((markQ w X c).symm.quasi.comp .inr)) _).anti_right
    (band_mark w t Y d).upper

end Obj

end LimitStates

namespace LimitStates.Obj

variable [Digit]
local notation "b" => Digit.val

private lemma cross_zero {n a e d f m : ℕ} (p : n = a + e) (q : n = d + f)
    (h : m * b ^ a ≤ b ^ d) (x : DigitRing a) :
    (DigitRing.chart d f q (m • ((DigitRing.chart a e p).symm (x, 0)))).2 = 0 := by
  change DigitRing.cut d f _ = 0
  rw [DigitRing.cut, Nat.div_eq_of_lt, Nat.cast_zero]
  rw [DigitRing.chart_symm_apply, map_zero, add_zero, DigitRing.place, pow_zero,
    one_mul, nsmul_eq_mul, ← Nat.cast_mul, ZMod.val_natCast]
  apply lt_of_le_of_lt (Nat.mod_le ..)
  rcases Nat.eq_zero_or_pos m with rfl | pos
  · rw [zero_mul]; exact pow_pos Digit.prime.pos _
  exact (Nat.mul_lt_mul_of_pos_left x.val_lt pos).trans_le h

variable [Arena.Facts] [CyclicCoordinates.Claims] {ι : Type} {B : Batch ι}
  {I J : Type} [Fintype I] [Finite J]

variable (w : Tendsto B.weight B.U (𝓝 0)) (t : Therm) (K : ι → Region)
include w

local notation "X" => (fun i => Region.all (K i) I)
local notation "Y" => (fun i => Region.all (K i) J)

/-- Marker amplitude principle, in label direction. The matrix growth
hypothesis is entrywise. -/
lemma opZ_mark (c : ι → I → ℤ) (d : ι → J → ℤ) (M : ι → Matrix J I ℤ)
    (h : ∀ᶠ i in B.U, ∀ j k,
        (M i j k).natAbs * b ^ ((K i).low (c i k)).len ≤
          b ^ ((K i).low (d i j)).len) :
    Map (fun i x => opZ (K i) (M i) x) (mark B t X c) (mark B t Y d) := by
  let u := mark B t X c
  let v := mark B t Y d
  have column (k : I) (m : ι → J → ℕ) (hm : ∀ i j, m i j ≤ (M i j k).natAbs) :
      Map (fun i (x : Labels (X i)) j => m i j • x k) u v := by
    apply map_mark w t X c Y d (.of_additive fun _ _ _ => funext fun _ => smul_add ..)
    refine Scale.Thin.zero.congr_eventually ?_
    filter_upwards [h] with i hi x
    funext j
    exact (cross_zero
      (((X i).cut (c i)) k).1 (((Y i).cut (d i)) j).1
      ((Nat.mul_le_mul_right _ (hm i j)).trans (hi j k)) (x k)).symm

  let n i (x : Labels (X i)) (k : I) : Labels (Y i) := fun j => M i j k • x k
  have f : Map (fun i x => ∑ k, n i x k) u v := by
    apply Map.sum_finset
    intro k _
    have p := column k (fun i j => (M i j k).toNat) (by intros; omega)
    have q := column k (fun i j => (-M i j k).toNat) (by intros; omega)
    refine (p.sub q).congr fun i x => funext fun j => ?_
    change (M i j k).toNat • x k - (-M i j k).toNat • x k = M i j k • x k
    rw [← natCast_zsmul, ← natCast_zsmul, ← sub_smul]
    congr 1
    omega
  refine f.congr fun i x => ?_
  erw [opZ_apply]
  funext j
  exact Finset.sum_apply ..

lemma copZ_mark (c : ι → I × Bool → ℤ) (d : ι → J × Bool → ℤ) (M : ι → Matrix J I ℤ)
    (h : ∀ᶠ i in B.U, ∀ j k r,
        (M i j k).natAbs * b ^ ((K i).low (c i (k,r))).len ≤
          b ^ ((K i).low (d i (j,r))).len) :
    Map (fun i x => copZ (K i) (M i) x)
      (mark B t (fun i => (K i).all (I × Bool)) c)
      (mark B t (fun i => (K i).all (J × Bool)) d) := by
  apply opZ_mark w t K c d (fun i => dbl (M i))
  filter_upwards [h] with i hi
  rintro ⟨j,r⟩ ⟨k,s⟩
  rw [dbl_apply]
  split
  · subst s
    exact hi ..
  · simp

end LimitStates.Obj

end OAI.NumberTheory.Transcendence.PeriodBounds
