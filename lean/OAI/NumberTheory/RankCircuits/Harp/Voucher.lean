/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Book
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp

open EC Igneous NSA Growth

variable {E : Env} {C : Obj.{0}}

/-- Colored coupon certificate. -/
@[internal] def Voucher (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (d e m n : ℕˢ) (u : Line E) :=
  ★[j := job E](Spectral.ColoredDraw j c s t d e m n u)

@[internal] def Distinct (T H : Pick E) :=
  ★(pr T.label ≠ pr H.label)

theorem Distinct.symm {T H : Pick E} (h : Distinct T H) : Distinct H T := by
  standardize with h; exact ne_comm.mp h

theorem distinct_basic (E : Env) (s : Hy Bool) :
    Distinct (basicPick E s) (basicPick E (★(!s))) := by
  standardize
  cases s
  · exact (Spectral.basic_label_ne _).symm
  · exact Spectral.basic_label_ne _

theorem exists_basic_distinct (T : Pick E) : ∃ s, Distinct T (basicPick E s) := by
  standardize
  by_contra! h
  exact (Spectral.basic_label_ne _) ((h true).symm.trans (h false))

theorem voucher_probe_smul (T : Pick E) (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (a : ℤˢ) :
    Voucher c s t (2*★(a.natAbs^2)) 0 0 0 (probeLine (a • s) T) := by
  standardize
  exact T.draw_smul c s t a

namespace Atlas

abbrev Through (a : ℕˢ) := HFin (a+1)

theorem through_small {a : ℕˢ} (ha : heightS.Mod a) : heightS.Small (Through a) := by
  have : ((a+1:ℕˢ) : ℝˢ) = a + 1 := by standardize; simp
  apply Scale.small_hFin
  trop

@[internal] def powers (u : Line E) (a : ℕˢ) : Book E (Through a) :=
  opack fun i => u ^ hval i

theorem powers_apply (u : Line E) (a i) : powers u a i = u ^ hval i := by standardize; rfl

theorem hval_le {a} (i : Through a) : hval i ≤ a := by
  standardize; exact Nat.le_of_lt_succ i.isLt

theorem portable_powers {u : Line E} {a : ℕˢ} (hu : Soft u) (ha : heightS.Mod a) :
    Portable (powers u a) := by
  refine ⟨through_small ha, fun i => ?_⟩
  have : (hval i : ℝˢ) ≤ a := by standardize; exact_mod_cast Nat.le_of_lt_succ i.isLt
  rw [powers_apply]
  exact hu.pow (by trop)

@[internal] def column (s : Rod E) (T H : Pick E) (a : ℕˢ) :=
  overlay (powers (probeLine s T) a) (powers (probeLine s H) 1)

@[internal] def pairBound (m : ℕˢ) : IPred (Through m ×ᵢ Through m) :=
  ★(fun p => p.1.val + p.2.val ≤ m)

abbrev PairBound (m : ℕˢ) := ISub (pairBound m)

@[internal] def fst {m : ℕˢ} (p : PairBound m) : ℕˢ := ★(p.val.1.val)

@[internal] def snd {m : ℕˢ} (p : PairBound m) : ℕˢ := ★(p.val.2.val)

theorem pair_le {m} (p : PairBound m) : fst p + snd p ≤ m := by standardize; exact p.property

theorem pair_cast_le {m} (p : PairBound m) : (fst p : ℝˢ) + snd p ≤ m := by
  have g := pair_le p; standardize with g; exact_mod_cast g

@[internal] def dewPair (s t : Rod E) (m : ℕˢ) : Book E (PairBound m) :=
  opack fun p => tiltLine s ^ fst p * tiltLine t ^ snd p

theorem dewPair_apply (s t : Rod E) (m p) :
    dewPair s t m p = tiltLine s ^ fst p * tiltLine t ^ snd p := by standardize; rfl

theorem portable_dewPair (s t : Rod E) {m : ℕˢ} (hm : heightS.Mod m) :
    Portable (dewPair s t m) := by
  let := through_small hm
  refine ⟨inferInstance, fun p => ?_⟩
  rw [dewPair_apply]
  have := pair_cast_le p
  exact ((soft_tilt s).pow (by trop)).mul ((soft_tilt t).pow (by trop))

@[internal] def atlas (c : ToneSpace E ⟶ᵢ C) (s t : Rod E)
    (T H U G : Pick E) (a b m : ℕˢ) :=
  overlay (overlay (overlay (column s T H a) (column t U G b)) (patchBook c))
    (dewPair s t m)

theorem portable_column {s : Rod E} {T H : Pick E} {a : ℕˢ}
    (hT : Soft (probeLine s T)) (hH : Soft (probeLine s H)) (ha : heightS.Mod a) :
    Portable (column s T H a) :=
  (portable_powers hT ha).overlay (portable_powers hH (by
    have : ((1:ℕˢ) : ℝˢ) = 1 := by standardize; simp
    trop))

theorem portable_atlas (c : ToneSpace E ⟶ᵢ C) {s t : Rod E} {T H U G : Pick E}
    (hT : Soft (probeLine s T)) (hH : Soft (probeLine s H))
    (hU : Soft (probeLine t U)) (hG : Soft (probeLine t G))
    {a b m : ℕˢ} (ha : heightS.Mod a) (hb : heightS.Mod b) (hm : heightS.Mod m) :
    Portable (atlas c s t T H U G a b m) :=
  (((portable_column hT hH ha).overlay (portable_column hU hG hb)).overlay
    (portable_patchBook c)).overlay (portable_dewPair s t hm)

end Atlas
open Atlas

theorem Voucher.buys {c : ToneSpace E ⟶ᵢ C} {s t : Rod E} {d e m n : ℕˢ} {u}
    (h : Voucher c s t d e m n u) {T H U G : Pick E}
    (x : Distinct T H) (y : Distinct U G) {a b : ℕˢ}
    (da : d ≤ 2*a) (eb : e ≤ 2*b) :
    Buys (oneBook u) (atlas c s t T H U G a b m) (atlas c s t T H U G a b n) := by
  standardize with h x y da eb
  exact h.reads (Ne.symm x) (Ne.symm y) da eb

end OAI.NumberTheory.RankCircuits.Harp
