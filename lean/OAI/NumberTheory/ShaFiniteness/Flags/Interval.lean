module

public import OAI.NumberTheory.HeckeWeil.AR.Rank

/-!
# Interval subquotients of a rank lattice
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open Set OAI.NumberTheory.HeckeWeil.AR

variable {L : Type*} [RankLat L] {a b : L}

instance : ValLat (Iic a) where
  len x := len (x : L)
  len_mono _ _ h := len_mono h
  len_val x y := len_val (x : L) y

instance : RankLat (Iic a) where
  len_bot := len_bot (L := L)
  dist_eq_d1 x y := dist_eq_d1 (x : L) y
  strict := ⟨fun _ _ h => strictMono_len (L := L) h⟩
  complete := isClosed_Iic.completeSpace_coe

lemma len_Iic (x : Iic a) : len x = len (x : L) := rfl
lemma gap_Iic (x y : Iic a) : gap x y = gap (x : L) y := rfl
lemma total_Iic : total (Iic a) = len a := rfl

lemma interval_len_val (a x y : L) :
    len (x ⊓ y) - len a + (len (x ⊔ y) - len a) = len x - len a + (len y - len a) := by
  rw [sub_add_sub_comm, len_val, ← sub_add_sub_comm]

instance : ValLat (Ici a) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

instance : ValLat (Icc a b) where
  len x := len (x : L) - len a
  len_mono _ _ h := sub_le_sub (len_mono h) le_rfl
  len_val x y := interval_len_val a x y

lemma len_Ici (x : Ici a) : len x = len (x : L) - len a := rfl
lemma len_Icc (x : Icc a b) : len x = len (x : L) - len a := rfl

lemma gap_Ici (x y : Ici a) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..
lemma gap_Icc (x y : Icc a b) : gap x y = gap (x : L) y :=
  sub_sub_sub_cancel_right ..

instance : RankLat (Ici a) :=
  letI : CompleteSpace (Ici a) := isClosed_Ici.completeSpace_coe
  RankLat.of (Ici a) (sub_self _) fun x y => by
    rw [Subtype.dist_eq, dist_eq_d1, d1, d1, gap_Ici, gap_Ici]

instance [Fact (a ≤ b)] : RankLat (Icc a b) where
  len_bot := sub_self _
  dist_eq_d1 x y := by rw [Subtype.dist_eq, dist_eq_d1, d1, d1, gap_Icc, gap_Icc]
  strict := ⟨fun _ _ h => (sub_lt_sub_iff_right _).mpr (strictMono_len (L := L) h)⟩
  complete := isClosed_Icc.completeSpace_coe

lemma total_Ici : total (Ici a) = total L - len a := rfl
lemma total_Icc [Fact (a ≤ b)] : total (Icc a b) = len b - len a := rfl

end OAI.NumberTheory.ShaFiniteness
