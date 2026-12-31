module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Funded
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Chase
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Kink
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Transmission

/-!
# Funded paths; low crossing sorts

Tickets propagate through paths of moderate length. In an
outbound crossing the low specialization sorts on these paths.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Analysis.Langlands

open Logic.Langlands.Pulse


namespace Coupon

variable {S : Static} {X : Screen S} {fee : Fee X} {cap book : ℝ}
  {A : Alphabet} {n h : ℕ} [NeZero h] {x : X.Flag A} {c d : ℝ}

lemma path {r : Fin h → X.Flag A} (q : Coupon fee cap book c x)
    (t : ∀ i, Coupon fee cap book d (r i)) (j : Fin (h+1)) :
    Coupon fee cap book (c+d) (hop x r j) := by
  have e : Coupon fee cap book (c+j.val*((h:ℝ)⁻¹ * d)) (hop x r j) := by
    induction j using Fin.induction with
    | zero => simpa
    | succ i ih =>
      rw [hop_step, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact ih.add ((t i).scale (by positivity))
  apply e.mono
  rw [← mul_assoc, ← div_eq_mul_inv]
  exact add_le_add le_rfl (mul_le_of_le_one_left (t 0).nonneg
    ((div_le_one (Nat.cast_pos.mpr (NeZero.pos _))).mpr (Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt))))

lemma trail {r : Fin n → Fin h → X.Flag A} (q : Coupon fee cap book c x)
    (t : ∀ i j, Coupon fee cap book d (r i j)) (i : Fin (n+1)) :
    Coupon fee cap book (c+i.val*d) (march x r i) := by
  induction i using Fin.induction with
  | zero => simpa
  | succ i ih =>
    rw [march_step, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
    exact ih.path (t i) _

end Coupon

variable [Scope] [Clock]
  {A : ∀ [Tick], Alphabet} {n h : ∀ [Tick], ℕ}
  [∀ [Tick], NeZero n] [∀ [Tick], NeZero h] {K : ℕ}

namespace Funded

variable {L : ∀ [Tick], Mill} {s : ∀ [Tick], Side} {b : ∀ [Tick], Band}
  {x : ∀ [Tick], (L.slot s b).Flag A}

lemma path (hx : Funded K x) {r : ∀ [Tick], Fin h → (L.slot s b).Flag A}
    (hr : ∀ i : ∀ [Tick], Fin h, Funded K (r i))
    (j : ∀ [Tick], Fin (h+1)) :
    Funded K (hop x r j) := by
  obtain ⟨c,m,t⟩ := hx
  obtain ⟨d,n,v⟩ := uniform hr
  refine ⟨c+d,by rw [glim_add]; exact m.add n,?_⟩
  pulse [t,v] with a b
  exact a.path b _

lemma trail (hx : Funded K x) {r : ∀ [Tick], Fin n → Fin h → (L.slot s b).Flag A}
    (hr : ∀ (i : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h), Funded K (r i j))
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (i : ∀ [Tick], Fin (n+1)) :
    Funded K (march x r i) := by
  obtain ⟨c,m,t⟩ := hx
  obtain ⟨d,l,v⟩ := uniform (f := fun k : Fin n × Fin h => r k.1 k.2) (fun k => hr _ _)
  refine ⟨c+i.val*d,?_,?_⟩
  · rw [glim_add, glim_mul]
    refine m.add ((mn.of_le ?_ ?_).mul l)
    · pulse; exact Nat.cast_nonneg _
    · pulse; exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.isLt)
  pulse [t,v] with a g
  exact a.trail (fun i j => g (i,j)) _

end Funded

namespace Cross

variable {M : Mission} {L : ∀ [Tick], Stage M}
  {b c : ∀ [Tick], Band} {u : ∀ [Tick], Cross L b c}
  {x y : ∀ [Tick], (L.slot .low b).Flag A}

lemma Out.sort (p : Out u) (hx : Funded K x) (hy : Funded K y) :
    Hazy (u.low (x+y)) (u.low x + u.low y) :=
  sort_left (check_vast (s := .low) (t := .high) (p := u.p) (c := c) p hx hy)

lemma Out.sorted (p : Out u) (hx : Funded K x)
    {r : ∀ [Tick], Fin h → (L.slot .low b).Flag A}
    (hr : ∀ i : ∀ [Tick], Fin h, Funded K (r i)) :
    Chase.Sorted u.low x r := by
  intro i
  refine (p.sort (hx.path hr i.castSucc) ((hr i).scale hinv_nn hinv_moderate)).trans ?_
  apply hazy_of_eq
  pulse
  rw [u.low_scale (r i) (by positivity)]

lemma Out.route (p : Out u) (hx : Funded K x)
    {r : ∀ [Tick], Fin n → Fin h → (L.slot .low b).Flag A}
    (hr : ∀ (i : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h), Funded K (r i j))
    (mn : Moderate base (glim fun [Tick] => (n : ℝ))) :
    Chase.Route u.low x r :=
  fun i => p.sorted (hx.trail hr mn i.castSucc) (hr i)

/-- Traverse one segment. The station arithmetic path is obtained
from high increments. Under the gate it matches a mixture of low
alternative hops. If these alternatives end close to the corresponding
plain low path then low pressure along the hidden path cannot fall
noticeably. -/
lemma step {r : ∀ [Tick], Recipe L.toMill A} {z : ∀ [Tick], L.F.board.Flag A}
    {k : HR} (f : Full u) (p : Out u) (t : Stop u r)
    (a : Recipe.Ready r) (hz : Steam r z) (mz : Limited (gap z 0))
    (mh : Moderate base (glim fun [Tick] => (h : ℝ)))
    (mn : Moderate base (glim fun [Tick] => (n : ℝ)))
    (hx : Funded K x) (hy : Funded K y)
    (d : ∀ [Tick], Fin n → Fin h → (L.slot .low b).Flag A)
    (hd : ∀ (l : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h), Funded K (d l j))
    (i : ∀ [Tick], Fin n)
    (s : ∀ [Tick], Fin h → (L.slot .high c).Flag A)
    (hs : ∀ j : ∀ [Tick], Fin h, Cheap (s j))
    (test : ∀ j : ∀ [Tick], Fin h, 0 ≤ dot ((L.atBand .high c).flag z) (s j))
    (q : ∀ [Tick], u.Tile → Port A A)
    (start : Hazy (u.mosaic.channels q (u.low x)) (u.low y))
    (fixes : ∀ (l : ∀ [Tick], Fin n) (j : ∀ [Tick], Fin h),
      Often (u.mosaic.channels q (u.low (d l j)) = u.low (d l j)))
    (branch : ∀ [Tick], u.Tile → Bool)
    (w : ∀ [Tick], Bool → Fin h → (L.slot .low b).Flag A)
    (hw : ∀ o (j : ∀ [Tick], Fin h), Funded K (w o j))
    (gate : ∀ j : ∀ [Tick], Fin h, Hazy (u.mosaic.channels q (u.high (s j)))
      (u.mosaic.mix branch (fun o => u.low (w o j))))
    (close : ∀ o, Negligible k (gap (march y d i.succ)
      (hop (march y d i.castSucc) (w o) (Fin.last h)))) :
    Negligible k (max (
      dot (march x d i.castSucc) ((L.atBand .low b).flag z) -
      dot (march x d i.succ) ((L.atBand .low b).flag z)) 0) := by
  have ret (j : ∀ [Tick], Fin (n+1)) :=
    f.return_eq t a hz ((hx.trail hd mn j).cheap f.works f.b)
  rw [← ret, ← ret]
  apply Chase.pressure_drop (s := fun j => u.high (s j)) mh
    (mz.of_le (gap_nonneg ..) (f.center_le z))
    (fun j => (test j).trans (f.send_le t a hz (hs j)))
  have turn := Chase.turn_march mh mn (p.route hx hd mn) (p.route hy hd mn) start fixes
  have turn' := Chase.turn_hop (s := w) (r := fun j => u.high (s j))
    (m := u.mosaic) (q := q) (c := branch) (f := u.low)
    (x := u.low (march x d i.castSucc)) (y := march y d i.castSucc) mh
    (fun o => p.sorted (hy.trail hd mn i.castSucc) (hw o))
    (turn i.castSucc) gate (Fin.last h)
  apply ((close false).add (close true)).mono
  apply leO_of_abs_le
  rw [abs_of_nonneg (gap_nonneg ..)]
  exact (Chase.gap_le (w := fun o => hop (march y d i.castSucc) (w o) (Fin.last h))
    f.opens.gap_low (turn i.succ) turn').trans (le_abs_self _)

end Cross

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
