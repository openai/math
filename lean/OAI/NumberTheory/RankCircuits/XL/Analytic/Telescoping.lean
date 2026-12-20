module

public import OAI.NumberTheory.RankCircuits.XL.Analytic.Sail

/-!
# Torsion column inclusions and projections
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart

open Auto
open Nat (Primes)
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic MCurve

variable {M N : ℕ}

def down (d : N ∣ M) := ZMod.castHom d (ZMod N)

def shuttle (d : N ∣ M) : ZMod N →+ ZMod M :=
  ZMod.lift N ⟨(AddMonoidHom.mulLeft (↑(M/N) : ZMod M)).comp (Int.castAddHom _),
    by
      change (↑(M/N) : ZMod M) * ((N:ℤ):ZMod M) = 0
      rw [Int.cast_natCast, ← Nat.cast_mul, Nat.div_mul_cancel d, ZMod.natCast_self]⟩

lemma shuttle_int (d : N ∣ M) (x : ℤ) :
    shuttle d x = ↑(M/N) * (x : ZMod M) :=
  ZMod.lift_castAddHom _ _ _

lemma shuttle_nat (d : N ∣ M) (x : ℕ) :
    shuttle d x = ↑(M/N) * (x : ZMod M) := by simpa using shuttle_int d x

lemma shuttle_down (d : N ∣ M) (x : ZMod M) :
    shuttle d (down d x) = ↑(M/N) * x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  rw [map_intCast, shuttle_int]

lemma shuttle_val [NeZero N] (d : N ∣ M) (x : ZMod N) :
    shuttle d x = ↑(M/N) * (x.val : ZMod M) := by
  rw [← shuttle_nat, ZMod.natCast_zmod_val]

def hoist (d : N ∣ M) : Col N →+ Col M :=
  AddMonoidHom.prodMap (shuttle d) (shuttle d)

def lower (d : N ∣ M) : Col M →+ Col N :=
  AddMonoidHom.prodMap (down d).toAddMonoidHom (down d).toAddMonoidHom

lemma hoist_fst (d : N ∣ M) (P) : (hoist d P).1 = shuttle d P.1 := rfl
lemma hoist_snd (d : N ∣ M) (P) : (hoist d P).2 = shuttle d P.2 := rfl
lemma lower_fst (d : N ∣ M) (P) : (lower d P).1 = down d P.1 := rfl
lemma lower_snd (d : N ∣ M) (P) : (lower d P).2 = down d P.2 := rfl

lemma enlarge_eq [NeZero N] (d : N ∣ M) (P) :
    enlarge M P = hoist d P :=
  Prod.ext (shuttle_val d P.1).symm (shuttle_val d P.2).symm

lemma lower_surj (d : N ∣ M) : Function.Surjective (lower d) := by
  intro P
  obtain ⟨x,hx⟩ := ZMod.castHom_surjective d P.1
  obtain ⟨y,hy⟩ := ZMod.castHom_surjective d P.2
  exact ⟨(x,y), Prod.ext hx hy⟩

lemma hoist_lower (d : N ∣ M) (P) :
    hoist d (lower d P) = (M/N) • P := by
  ext <;> simp [hoist_fst, hoist_snd, lower_fst, lower_snd, shuttle_down, nsmul_eq_mul]

lemma lower_hoist (d : N ∣ M) (P) :
    lower d (hoist d P) = (M/N) • P := by
  obtain ⟨P,rfl⟩ := lower_surj d P
  rw [hoist_lower, map_nsmul]

lemma col_kill (P : Col N) : N • P = 0 := by
  ext <;> simp [nsmul_eq_mul]

lemma lower_spin (d : N ∣ M) (g) (P) :
    lower d (spin g P) = spin (GL2.map (down d) g) (lower d P) := by
  ext <;> simp [spin_fst, spin_snd, lower_fst, lower_snd]

lemma spin_hoist (d : N ∣ M) (g) (P) :
    spin g (hoist d P) = hoist d (spin (GL2.map (down d) g) P) := by
  obtain ⟨P,rfl⟩ := lower_surj d P
  rw [← lower_spin, hoist_lower, hoist_lower, map_nsmul]

lemma down_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (x) :
    down d (down e x) = down (d.trans e) x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  simp

lemma lower_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (P) :
    lower d (lower e P) = lower (d.trans e) P :=
  Prod.ext (down_trans d e _) (down_trans d e _)

lemma hoist_trans {L : ℕ} (d : N ∣ M) (e : M ∣ L) (P) :
    hoist e (hoist d P) = hoist (d.trans e) P := by
  obtain ⟨P,rfl⟩ := lower_surj (d.trans e) P
  rw [hoist_lower, ← lower_trans d e, hoist_lower, map_nsmul, hoist_lower,
    ← mul_smul, mul_comm, ← Nat.mul_div_assoc _ d, Nat.div_mul_cancel e]

lemma index_pos [NeZero M] (d : N ∣ M) : 0 < M/N :=
  Nat.pos_of_ne_zero fun e => NeZero.ne M (by
    simpa [e] using (Nat.div_mul_cancel d).symm)

variable [NeZero N] [NeZero M]

lemma down_res (d : N ∣ M) (k) :
    GL2.map (down d) (KA.res M k) = KA.res N k :=
  KA.cast_res d k

lemma lower_sail (d : N ∣ M) (k) (P) :
    lower d (sail k P) = sail k (lower d P) := by rw [sail, lower_spin, down_res]

lemma sail_hoist (d : N ∣ M) (k) (P) :
    sail k (hoist d P) = hoist d (sail k P) := by rw [sail, spin_hoist, down_res]

lemma val_shuttle (d : N ∣ M) (x) :
    (shuttle d x).val = (M/N) * x.val := by
  rw [shuttle_val, ← Nat.cast_mul, ZMod.val_natCast_of_lt]
  exact (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt x) (index_pos d)).trans_eq
    (Nat.div_mul_cancel d)

lemma shuttle_inj (d : N ∣ M) : Function.Injective (shuttle d) := by
  intro x y e
  have h := congrArg ZMod.val e
  rw [val_shuttle, val_shuttle] at h
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (index_pos d) h)

lemma hoist_inj (d : N ∣ M) : Function.Injective (hoist d) := by
  intro x y e
  exact Prod.ext (shuttle_inj d (congrArg Prod.fst e)) (shuttle_inj d (congrArg Prod.snd e))

lemma hoist_ne (d : N ∣ M) {P} (h : P ≠ 0) : hoist d P ≠ 0 := by
  simpa only [map_zero] using (hoist_inj d).ne h

lemma Apart.lift {P Q} (h : Apart P Q) (d : N ∣ M) : Apart (hoist d P) (hoist d Q) where
  left := hoist_ne d h.left
  right := hoist_ne d h.right
  sum := by rw [← map_add]; exact hoist_ne d h.sum
  diff := by rw [← map_sub]; exact hoist_ne d h.diff

open ZMod (stdAddChar)

omit [NeZero N] in
lemma divide_index (d : N ∣ M) (z : ℂ) :
    (↑(M/N) * z) / (M:ℂ) = z / (N:ℂ) := by
  have hn : N ≠ 0 := by rintro rfl; simp [NeZero.ne] at d
  rw [div_eq_div_iff (by simp [NeZero.ne]) (by simp [hn]), mul_comm _ z, mul_assoc,
    ← Nat.cast_mul, Nat.div_mul_cancel d]

lemma char_shuttle (d : N ∣ M) (x) :
    stdAddChar (shuttle d x) = stdAddChar x := by
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective x
  rw [shuttle_int, ← Int.cast_natCast, ← Int.cast_mul, ZMod.stdAddChar_coe,
    ZMod.stdAddChar_coe, Int.cast_mul, Int.cast_natCast, mul_left_comm, divide_index d]

lemma dewdrop_hoist (d : N ∣ M) (P) : dewdrop (hoist d P) = dewdrop P := by
  simp only [dewdrop, hoist_fst, hoist_snd, char_shuttle,
    (shuttle_inj d).eq_iff' (map_zero _)]

lemma arg_hoist (d : N ∣ M) (P) :
    arg (asRow (hoist d P)) = arg (asRow P) := by
  funext τ
  simp [arg, asRow, hoist_fst, hoist_snd, ← map_neg, val_shuttle,
    mul_assoc, ← mul_add, divide_index d]

lemma tx_hoist (d : N ∣ M) (P) : tx (hoist d P) = tx P := by
  funext τ
  rw [tx, tx, torsion, torsion, arg_hoist]

lemma ratio_hoist (d : N ∣ M) (P Q R S) :
    ratio (hoist d P) (hoist d Q) (hoist d R) (hoist d S) = ratio P Q R S := by
  simp only [ratio, tx_hoist]

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
