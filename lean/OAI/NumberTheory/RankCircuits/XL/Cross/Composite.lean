module

public import OAI.NumberTheory.RankCircuits.XL.Cross.Packet
public import OAI.NumberTheory.RankCircuits.XL.Cross.Clip
public import OAI.NumberTheory.RankCircuits.XL.Cross.Readout
public import OAI.NumberTheory.RankCircuits.XL.Auto.CompositeLevel
public import OAI.NumberTheory.RankCircuits.XL.Classic.Notes

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Cross
open Auto
open scoped OnePoint

open Nat (Primes)
open Classic

variable {p : Primes} {t : Primes → ℤ_[p]} {s : SymH p t} {B : ℕ} {q : Primes}

theorem clean_branch (hq : B < q.val) (i) :
    Clean B (branch q i).mat := by
  rw [Box.clean, det_branch, rough_prime]
  exact hq

theorem TailSph.hecN (hs : TailSph B s) (n : ℕ) : TailSph B (HecN n s) :=
  fun l h => (hs l h).hecN n

def visit (B : ℕ) (s : SymH p t) (k : KA) (x y : P) (D : Box) :=
  readout (clipped B D.mat * k) (D.q • x) (D.q • y) s

theorem readout_Hec (hs : TailSph B s) (hq : B < q.val) (k : KA) (x y : P) :
    readout k x y (Hec q s) = ∑ i, visit B s k x y (branch q i) := by
  rw [readout_apply, SymH.val_Hec,
    Symb.Hec_back s.centered_val ((s.sph_val q).mpr (hs q hq))]
  apply Finset.sum_congr rfl
  intro i _
  rw [← q_branch, ← readout_apply, visit]
  apply readout_congr hs
  intro l hl
  have ne : l ≠ q := by rintro rfl; exact (not_le_of_gt hq) hl
  rw [map_mul, map_mul, map_mul, map_mul, evG_clipped _ (clean_branch hq i) hl,
    evG_ig, Hecke.kin_backK q i ne, q_branch, evG_irat]

theorem visit_round (hq : B < q.val) (s : SymH p t) (k : KA) (x y : P) :
    visit B s k x y (roundBox q) = readout k x y s := by
  have z := clipped_central ((rough_prime q).mpr hq)
  rw [visit, roundBox, scale_smul, scale_smul, Box.mat_scale,
    ← Subgroup.mem_center_iff.mp z k, readout_shift, s.centered _ ((ig_mem_center _).mpr z)]

theorem readout_step (hs : TailSph B s) (hq : B < q.val) (m : ℕ) (k : KA) (x y : P) :
    readout k x y (HecN (q.val * m) s) =
      (∑ i, visit B (HecN m s) k x y (branch q i)) -
        if q.val ∣ m then q.val • visit B (HecN (m / q.val) s) k x y (roundBox q) else 0 := by
  rw [HecN_prime_mul, map_sub, readout_Hec (hs.hecN m) hq, visit_round hq]
  split
  · rw [map_nsmul]
  · rw [map_zero]

def contribution (r : Primes) (B : ℕ) (s : SymH p t) (k : KA) (x y : P) (A : Box) :=
  link (A.q • x) (A.q • y) o₀ ∞ • jumpN r (clipped B A.mat * k) s

def CompositeFormula (r : Primes) (B : ℕ) (s : SymH p t) (m : ℕ) : Prop :=
  ∀ (k : KA) (x y : P), Red r (ig k) x → Red r (ig k) y →
    PacketSum m (contribution r B s k x y) (readout k x y (HecN m s))

variable {r : Primes} {m : ℕ} {k : KA} {x y : P}

theorem CompositeFormula.visit (ih : CompositeFormula r B s m)
    (hr : r.val ≤ B) (hm : Rough B m)
    (hx : Red r (ig k) x) (hy : Red r (ig k) y)
    {D : Box} (hd : Clean B D.mat) :
    PacketSum m (fun A => contribution r B s k x y (A * D))
      (Cross.visit B (HecN m s) k x y D) := by
  apply Totals.congr (ih _ _ _
    ((hue_clipped _ hd hr k x).trans hx)
    ((hue_clipped _ hd hr k y).trans hy))
  rintro ⟨A,hA⟩
  have h : Clean B A.mat := A.clean.mpr (hA ▸ hm)
  simp only [contribution, map_mul, mul_smul, Box.mat_mul, clipped_mul h hd, mul_assoc]

theorem composite (hp : 3 ≤ p.val) (hr : r.val ≤ B) (hs : TailSph B s)
    (hm : Rough B m) :
    CompositeFormula r B s m := by
  induction m using Euler.induction with
  | zero =>
      intro k x y _ _
      rw [HecN_zero_idx, map_zero]
      exact packet_zero _
  | one =>
      intro k x y hx hy
      rw [HecN_one]
      apply packet_one
      apply (jumpN_expansion r hp s k hx hy).congr
      intro γ
      rw [contribution, Box.q_sd]
      congr 1
      apply jumpN_congr r hr hs
      intro l hl
      have h : Clean B (Box.sd γ).mat := (Box.sd γ).clean.mpr (by rw [Box.det_sd]; exact hm)
      rw [map_mul, map_mul, map_mul, map_mul, evG_clipped _ h hl, Box.q_sd, irat_sgQ]
  | step q n _ i j =>
      obtain ⟨hq,hn⟩ := rough_mul.mp hm
      have b := (rough_prime _).mp hq
      intro k x y hx hy
      rw [readout_step hs b]
      refine packet_step _ _ _ _ ?_ ?_
      · intro a
        exact (i hn).visit hr hn hx hy (clean_branch b a)
      · intro d
        have hd := hn.div d
        exact (j d hd).visit hr hd hx hy (by rw [roundBox, Box.mat_scale]; exact clean_scalar hq)

end OAI.NumberTheory.RankCircuits.XL.Cross
