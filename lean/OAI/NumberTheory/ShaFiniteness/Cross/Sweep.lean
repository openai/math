module

public import OAI.NumberTheory.ShaFiniteness.Cross.Scan
public import OAI.NumberTheory.ShaFiniteness.Cross.Bar

/-!
# Sweeps

Here we package scans with bundle-level data. Sections and digit are neutral.
We have **one** slot face (object with specialization and lattices), with
degree changing as we advance in time.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Cross
open OAI.NumberTheory.HeckeWeil.AR WC Stage Stage.Obj

variable {V : Type} {wt : V → ℝ} {W : WC wt} {n : ℕ}

structure Sweep (S : W.Face) (D : W.Bundle) (B : Fin (n+1) → W.Bundle)
    extends Scan S.obj D.obj (fun j => (B j).obj) where
  coat : Fin (n+1) → W.Coat S
  neutral (j) : (B j).Semistable
  neutral_target : D.Semistable
  integral_ev (j) : (B j).Integral (coat j).bundle (ev j)
  integral_insert (i : Fin n) : (B i.succ).Integral (B i.castSucc) (insert i)
  integral_digit (i : Fin n) : (B i.castSucc).Integral D (digit i)

namespace Sweep
variable {S : W.Face} {D : W.Bundle} {B : Fin (n+1) → W.Bundle}
    (A : Sweep S D B)

abbrev slot (j) := (A.coat j).bundle

def balance (m : Fin (n+1) → S.obj.Cut) : ℝ :=
  ∑ i : Fin n, ((A.slot i.castSucc).price (m i.castSucc) - (A.slot i.castSucc).price (m i.succ))

structure Schedule (M : S.obj.Cut) (m : Fin (n+1) → S.obj.Cut) : Prop where
  anti : Antitone m
  zero : m 0 = ⊤
  last : m (.last _) = M
  stable (j) : A.Stable (m j)
  good (j k) : (A.slot j).Good (m k)
  hit (i : Fin n) :
    (A.ev i.castSucc).map ((A.ev i.castSucc).comap (m i.castSucc)) ⊔ m i.succ = m i.castSucc

namespace Schedule

variable {A} {M : S.obj.Cut} {m : Fin (n+1) → S.obj.Cut} (h : A.Schedule M m)
include h

theorem sum_len_output : ∑ i, len (A.output m i) = A.ideal M := by
  simp [A.sum_output h.anti h.stable h.zero, h.last, Scan.defect, h.hit]

variable [W.Sound]

theorem good_pre (j k) : (B j).Good ((A.ev j).comap (m k)) :=
  (A.integral_ev j).rational.comap (h.good j k)

theorem good_output (i : Fin n) : D.Good (A.output m i) :=
  (A.integral_digit i).rational.map (h.good_pre i.castSucc i.succ)

end Schedule

/-! ## Specialization to a bar -/

variable [W.Sound]

def bar (v) {d} (hd : 0 ≤ d) :
    Scan (S.bar v d) (D.bar v d) (fun j => (B j).bar v d) where
  ev j := (A.integral_ev j).barArrow v d
  digit i := (A.integral_digit i).barArrow v d
  insert i := (A.integral_insert i).barArrow v d
  inj i := by
    rw [← Hom.ker_eq_bot,
      (A.integral_insert i).barArrow_ker (A.neutral _) (A.neutral _) v hd,
      Hom.ker_eq_bot.mpr (A.inj i), (B i.succ).trace_bot]
  ker i := by
    rw [(A.integral_digit i).barArrow_ker (A.neutral _) A.neutral_target v hd,
      (A.integral_insert i).barArrow_range (A.neutral _) (A.neutral _) v hd, A.ker]
  start := by
    let j := Fin.last n
    have h := (B j).len_trace v hd ⊤
    rw [(B j).trace_top, Obj.len_top, Obj.len_top, A.start, zero_mul] at h
    exact h

def charge (M : S.obj.Cut) (m : Fin (n+1) → S.obj.Cut) (v : V) {d : ℝ} (hd : 0 ≤ d) : ℝ :=
  (A.bar v hd).penalty (S.trace v d M) (fun i => D.trace v d (A.output m i))

theorem charge_nonneg (M m v) {d} (hd : 0 ≤ d) : 0 ≤ A.charge M m v hd :=
  Scan.penalty_nonneg ..

namespace Schedule
variable {A} {M : S.obj.Cut} {m : Fin (n+1) → S.obj.Cut}

theorem sum_len_trace (h : A.Schedule M m) (v) {d} (hd : 0 ≤ d) :
    ∑ i, len (D.trace v d (A.output m i)) = (A.bar v hd).ideal (S.trace v d M) := by
  simp_rw [D.len_trace v hd, ← Finset.sum_mul, h.sum_len_output]
  rw [Scan.ideal, Scan.ideal]
  have aux (E : W.Bundle) : (E.bar v d).vol = E.obj.vol * d := by
    simpa using E.len_trace v hd ⊤
  rw [aux (B 0), show (S.bar v d).vol = S.obj.vol * d from aux (A.slot 0),
    show len (S.trace v d M) = len M * d from (A.slot 0).len_trace v hd M]
  ring

end Schedule
end Sweep
end OAI.NumberTheory.ShaFiniteness.Cross
