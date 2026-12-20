module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Telescoping
public import OAI.NumberTheory.RankCircuits.XL.Analytic.Dew

/-!
# Units for torsion columns

At the prime q, call an index stout if it has a nonzero tame
component. The "dewdrop" term is then a unit.

As a first application, a flake criterion and detection
of any change in level prime to q.

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

def Stout (q : Primes) {N} (P : Col N) : Prop :=
  ∃ (b m : ℕ), ¬ q.val ∣ b ∧ b • m • P = 0 ∧ m • P ≠ 0

structure Pair (q : Primes) {N} (P Q : Col N) : Prop where
  left : Stout q P
  right : Stout q Q
  sum : Stout q (P+Q)
  diff : Stout q (P-Q)

variable {q : Primes} {N M : ℕ} {P Q R S : Col N} {v : AbsoluteValue ℂ ℝ}

namespace Stout

lemma ne (h : Stout q P) : P ≠ 0 := by
  rintro rfl
  simp [Stout] at h

lemma tame (hq : ¬ q.val ∣ N) (h : P ≠ 0) : Stout q P :=
  ⟨N,1,hq,col_kill _,by simpa⟩

lemma from_mul {b : ℕ} (hq : ¬ q.val ∣ b) (h : b • P = 0) (hn : P ≠ 0) :
    Stout q P :=
  ⟨b,1,hq,by rw [one_smul, h],by simpa⟩

lemma neg (h : Stout q P) : Stout q (-P) := by
  simpa only [Stout, smul_neg, Ne, neg_eq_zero] using h

lemma map (h : Stout q P) (f : Col N →+ Col M) (hf : Function.Injective f) :
    Stout q (f P) := by
  simpa only [Stout, ← map_nsmul, Ne, hf.eq_iff' (map_zero f)] using h

lemma rotate (h : Stout q P) (g) : Stout q (spin g P) :=
  h.map _ (spin_injective g)

variable [NeZero N] [NeZero M]

lemma lift (h : Stout q P) (d : N ∣ M) : Stout q (hoist d P) :=
  h.map _ (hoist_inj d)

lemma of_lower (d : M ∣ N) (hq : ¬ q.val ∣ M) (h : lower d P ≠ 0) :
    Stout q P := by
  refine ⟨M,N/M,hq,?_⟩
  rw [← hoist_lower d, ← map_nsmul, col_kill, map_zero]
  exact ⟨rfl,hoist_ne d h⟩

lemma unit (h : Stout q P) (hv : Reduces v q) : v (dewdrop P) = 1 := by
  rw [dewdrop]
  split
  next e =>
    obtain ⟨b,m,hq,hz,hn⟩ := h
    apply ice_tame_power (m := m) hv hq
    · rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow,
        ← Prod.smul_fst, ← Prod.smul_fst, hz, Prod.fst_zero, AddChar.map_zero_eq_one]
    · rw [← AddChar.map_nsmul_eq_pow]
      rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := N)), ← Prod.smul_fst]
      exact ZMod.injective_stdAddChar.ne fun t => hn (Prod.ext t (by simp [e]))
  exact map_one _

end Stout

lemma Apart.tame (h : Apart P Q) (hq : ¬ q.val ∣ N) : Pair q P Q :=
  ⟨.tame hq h.left, .tame hq h.right, .tame hq h.sum, .tame hq h.diff⟩

namespace Pair

lemma apart (h : Pair q P Q) : Apart P Q :=
  ⟨h.left.ne, h.right.ne, h.sum.ne, h.diff.ne⟩

lemma map (h : Pair q P Q) (f : Col N →+ Col M) (hf : Function.Injective f) :
    Pair q (f P) (f Q) where
  left := h.left.map f hf
  right := h.right.map f hf
  sum := by rw [← map_add]; exact h.sum.map f hf
  diff := by rw [← map_sub]; exact h.diff.map f hf

lemma rotate (h : Pair q P Q) (g) : Pair q (spin g P) (spin g Q) :=
  h.map _ (spin_injective g)

variable [NeZero N]

lemma lift [NeZero M] (h : Pair q P Q) (d : N ∣ M) :
    Pair q (hoist d P) (hoist d Q) :=
  h.map _ (hoist_inj d)

lemma bead_unit (h : Pair q P Q) (hv : Reduces v q) : bead v P Q = 1 := by
  rw [bead, h.left.unit hv, h.right.unit hv, h.sum.unit hv, h.diff.unit hv]
  simp

variable [Weighted]

lemma gauss (h : Pair q P Q) (d : Pair q R S) (hv : Reduces v q) :
    gaussV v (ratio P Q R S) = 1 := by
  rw [gauss_ratio hv.nonarch h.apart d.apart, h.bead_unit hv, d.bead_unit hv, div_one]

lemma flake (h : Pair q P Q) (d : Pair q R S) (hv : Reduces v q) :
    Flake v (ratio P Q R S) := by
  apply Flake.make hv.nonarch (fun _ => (bright_ratio h.apart d.apart).inside)
  rintro a ⟨k,e⟩
  rw [smul_ratio e.symm h.left.ne h.right.ne d.apart]
  exact (h.rotate _).gauss (d.rotate _) hv

end Pair

/-! ## Standard columns -/

def east (N : ℕ) : Col N := (1,0)
def north (N : ℕ) : Col N := (0,1)
def both (N : ℕ) : Col N := (1,1)

lemma one_mod (h : 3 ≤ N) : (1 : ZMod N) ≠ 0 := by
  rw [← Nat.cast_one, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma double_mod (h : 3 ≤ N) : (1 : ZMod N) + 1 ≠ 0 := by
  rw [← Nat.cast_one, ← Nat.cast_add, Ne, ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)

lemma apart_std (h : 3 ≤ N) : Apart (east N) (north N) := by
  have g := one_mod h
  constructor
  · exact fun e => g (congrArg Prod.fst e)
  · exact fun e => g (congrArg Prod.snd e)
  · exact fun e => g (by simpa [east,north] using congrArg Prod.fst e)
  · exact sub_ne_zero.mpr fun e => g (congrArg Prod.fst e)

lemma apart_east (h : 3 ≤ N) : Apart (both N) (east N) where
  left e := one_mod h (congrArg Prod.snd e)
  right := (apart_std h).left
  sum e := one_mod h (by simpa [both,east] using congrArg Prod.snd e)
  diff := sub_ne_zero.mpr fun e => one_mod h (congrArg Prod.snd e)

lemma apart_north (h : 3 ≤ N) : Apart (both N) (north N) where
  left := (apart_east h).left
  right := (apart_std h).right
  sum e := one_mod h (by simpa [both,north] using congrArg Prod.fst e)
  diff := sub_ne_zero.mpr fun e => one_mod h (congrArg Prod.fst e)

lemma east_add (h : 3 ≤ N) : east N + east N ≠ 0 :=
  fun e => double_mod h (congrArg Prod.fst e)

lemma north_add (h : 3 ≤ N) : north N + north N ≠ 0 :=
  fun e => double_mod h (congrArg Prod.snd e)

lemma lower_east (d : N ∣ M) : lower d (east M) = east N :=
  Prod.ext (map_one (down d)) (map_zero (down d))

lemma lower_north (d : N ∣ M) : lower d (north M) = north N :=
  Prod.ext (map_zero (down d)) (map_one (down d))

lemma spin_detect {g : GL2 (ZMod N)}
    (h : spin g (east N) = east N) (h' : spin g (north N) = north N) : g = 1 := by
  simp [Prod.ext_iff, east, north, spin_fst, spin_snd] at h h'
  exact GL2.ext h.1 h'.1 h.2 h'.2

lemma sail_level [NeZero N] {k : KA} (hk : k ∈ (Level.full N).ka) (P : Col N) :
    sail k P = P := by rw [sail,(Level.mem_full ..).mp hk,spin_one]

lemma sail_level_hoist [NeZero N] [NeZero M] {k : KA} (hk : k ∈ (Level.full N).ka)
    (d : N ∣ M) (P) : sail k (hoist d P) = hoist d P := by
  rw [sail_hoist,sail_level hk]

/-! ## Tame detection -/

lemma changed_column [NeZero N] [NeZero M] (d : M ∣ N) (hM : 3 ≤ M)
    {k : KA} (hk : k ∈ (Level.full M).ka) (h : KA.res N k ≠ 1) :
    ∃ P : Col N, Apart (sail k P) P := by
  obtain ⟨P,hP,hd⟩ : ∃ P : Col N, sail k P ≠ P ∧ lower d P + lower d P ≠ 0 := by
    by_cases e : sail k (east N) = east N
    · exact ⟨north N, fun f => h (spin_detect e f), by rw [lower_north]; exact north_add hM⟩
    · exact ⟨east N, e, by rw [lower_east]; exact east_add hM⟩
  have hn : P ≠ 0 := by rintro rfl; exact hP (map_zero _)
  refine ⟨P, spin_ne _ hn, hn, fun e => hd ?_, sub_ne_zero.mpr hP⟩
  simpa only [map_add, lower_sail, sail_level hk, map_zero] using congrArg (lower d) e

lemma detect_tame [Weighted] {b} (hb : Pedestal b) (hv : Reduces v q)
    (d : b ∣ N) (hq : ¬ q.val ∣ N) {K} (hK : HasRoots K N)
    {a : CX} (ha : a.ga ∈ (Level.full b).ga) (h : a.ga ∉ (Level.full N).ga) :
    ∃ f ∈ fiber N K, a • f ∈ fiber N K ∧ Flake v f ∧ Flake v (a • f - f) := by
  have : NeZero b := ⟨by have := hb.large; omega⟩
  have : NeZero N := ⟨by rintro rfl; exact hq (dvd_zero _)⟩
  obtain ⟨k,hk,e⟩ := (Level.mem_ga ..).mp ha
  obtain ⟨P,hP⟩ := changed_column d hb.large hk (fun he =>
    h ((Level.mem_ga ..).mpr ⟨k,(Level.mem_full ..).mpr he,e⟩))
  have hs := (apart_std hb.large).lift d
  have g := sub_ne_zero.mp hP.diff
  have ht : Apart P (hoist d (east b)) := by
    refine ⟨hP.right, hs.left, fun h => g ?_, fun h => g ?_⟩
    · rw [eq_neg_of_add_eq_zero_left h, map_neg, sail_level_hoist hk]
    · rw [sub_eq_zero.mp h, sail_level_hoist hk]
  refine ⟨_, ratio_mem hK hP.right hs.left hs, ?_⟩
  rw [smul_ratio e.symm hP.right hs.left hs, sail_level_hoist hk, sail_level_hoist hk,
    sub_ratio hP.left hP.right hs.left hs]
  exact ⟨ratio_mem hK hP.left hs.left hs, (ht.tame hq).flake (hs.tame hq) hv,
    (hP.tame hq).flake (hs.tame hq) hv⟩

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
