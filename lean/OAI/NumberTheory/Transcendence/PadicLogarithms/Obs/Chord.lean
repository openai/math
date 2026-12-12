module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Obs.Geometry

/-!
# Pricing the two paths

Chord and rail registers transport the state jointly; main gates
on rail, plus low-rank patches. Each gate priced before contraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms.Obs

open Real Tensor Format

/-- After slope encoding. `C` travels on chord, `A` on rail.
`J` indices stacked rank terms (already accounting for bit choices). -/
structure Chord (f : Format) where
  C : Type
  A : Type
  J : Type
  [cf : Fintype C]
  [af : Fintype A]
  [jf : Fintype J]
  [cn : Nonempty C]
  [an : Nonempty A]
  size : bits (C × A) ≤ f.base + f.tol
  gain : 32 ≤ f.n - 2 * bits A
  rank : (Nat.card J : ℝ) ≤ (Nat.card (C × A) : ℝ) / f.u ^ 100

namespace Chord

attribute [instance] cf af jf cn an

open scoped Classical

variable {f : Format} (c : Chord f)

abbrev S := c.C × c.A

/-- Parameters in an arbitrary ring. -/
structure Data (R : Type) where
  L : c.S → f.End → R
  R' : f.End → c.S → R
  B : Fin f.n → Bit → c.A → c.A → R
  V : Fin f.n → c.J → Bit → c.S → R
  W : Fin f.n → c.J → c.S → R

namespace Data

variable {c} {R : Type} [CommSemiring R] (d : c.Data R)

def main (j : Fin f.n) (z : Bit) (y x : c.S) : R :=
  if y.1 = x.1 then d.B j z y.2 x.2 else 0

def gate (j : Fin f.n) (z : Bit) (y x : c.S) : R :=
  d.main j z y x + ∑ k, d.V j k z y * d.W j k x

def out (x : f.Entry) : R :=
  ∑ s : f.Times → c.S, d.L (s 0) x.1 * d.R' x.2.1 (s (Fin.last _)) *
    ∏ j, d.gate j (x.2.2 j) (s j.succ) (s j.castSucc)

end Data

lemma bits_S : bits c.S ≤ f.u := by
  linarith [c.size, f.base_le, f.tol_le, f.two_le]

lemma bits_C : bits c.C ≤ f.u := by
  have h := c.bits_S
  rw [bits_prod] at h
  linarith [bits_nonneg c.A]

lemma bits_A : bits c.A ≤ f.u := by
  have h := c.bits_S
  rw [bits_prod] at h
  linarith [bits_nonneg c.C]

end Chord

lemma logb_small {x : ℝ} (hx : 0 ≤ x) : logb 2 (1+x) ≤ 2*x := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h
  have g : 1 ≤ 2 * log 2 := by linarith
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr (by
    nlinarith [log_le_sub_one_of_pos (by positivity : 0 < 1+x)])

namespace Chord

variable {f : Format} (c : Chord f)

/-! ### Width-sensitive addition -/

def charge (f : Format) := logb 2 (1 + 2 / f.u ^ 100)

lemma charge_le :
    (f.space + f.rise) * charge f ≤ f.tol := by
  have := f.pos
  calc
    _ ≤ (f.space + f.rise) * (2 * (2 / f.u ^ 100)) :=
      mul_le_mul_of_nonneg_left (logb_small (by positivity))
        (add_nonneg f.space_pos.le f.rise_pos.le)
    _ ≤ 2 * (2 * (2 / f.u ^ 100)) :=
      mul_le_mul_of_nonneg_right (by linarith [f.space_le, f.rise_le]) (by positivity)
    _ ≤ f.tol := by
      unfold Format.tol
      field_simp
      calc
        _ ≤ f.u ^ 3 := by convert pow_le_pow_left₀ (by norm_num) f.two_le 3 using 1
        _ ≤ _ := pow_le_pow_right₀ f.one (by decide)

def length : Option c.J → ℝ
  | none => charge f
  | some _ => charge f + bits c.S - 1

lemma kraft : ∑ k, (2 : ℝ)^(-c.length k) ≤ 1 := by
  have := f.pos
  have hs : (0:ℝ) < Nat.card c.S := Nat.cast_pos.mpr Nat.card_pos
  rw [Fintype.sum_option]
  simp only [length, rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [rpow_sub (by norm_num), rpow_one, rpow_add (by norm_num),
    charge, rpow_logb (by norm_num) (by norm_num) (by positivity),
    bits, rpow_logb (by norm_num) (by norm_num) hs, ← Nat.card_eq_fintype_card]
  apply le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right c.rank (by positivity)))
  exact le_of_eq (by field_simp)

def rate : ℝ := f.space * bits c.S + f.tol

lemma patch_bound (big : f.Big) (k : c.J) :
    f.rise * bits c.C + f.rise * bits c.C ≤
      c.rate - (f.space + f.rise) * c.length (some k) := by
  have h : 3*(f.rise*f.u) ≤ f.space := by
    have := f.pos
    unfold Format.rise Format.space
    field_simp
    exact big.num (by norm_num)
  rw [rate, length]
  linarith [charge_le (f := f), f.rise_pos,
    mul_le_mul_of_nonneg_left c.bits_C f.rise_pos.le,
    mul_le_mul_of_nonneg_left c.bits_S f.rise_pos.le]

/-! ### One gate -/

def posts (i : f.Times) : Layout Plane c.S :=
  (Layout.atom (f.chord i) _).prod (Layout.atom (f.rail i) _)

def seam (j : Fin f.n) : Layout Plane (Bit × c.S × c.S) :=
  (Layout.atom (f.station j) Bit).prod
    ((c.posts j.succ).prod (c.posts j.castSucc))

lemma seam_width (j : Fin f.n) :
    Width (c.seam j).supp (f.space + f.rise) := by
  refine ((width_quad (f.chord j.castSucc) (f.chord j.succ)
    (f.rail j.succ) (f.rail j.castSucc)).subset ?_).mono ?_
  · unfold seam posts
    repeat' first
      | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr (by simp [station]))
      | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  rw [f.chord_step, f.vertical, dist_comm (f.rail j.succ), f.rail_step,
    dist_comm, f.vertical]
  linarith

lemma seam_tp (big : f.Big) (d : c.Data ℂ) (j : Fin f.n) :
    TP (c.seam j) (fun x => d.gate j x.1 x.2.1 x.2.2) c.rate := by
  classical
  have z : (c.seam j).At (f.rail j.succ) (fun x => x.1) :=
    fun _ _ h => h.1 rfl
  have yc : (c.seam j).At (f.chord j.succ) (fun x => x.2.1.1) :=
    fun _ _ h => h.2.1.1 rfl
  have ya : (c.seam j).At (f.rail j.succ) (fun x => x.2.1.2) :=
    fun _ _ h => h.2.1.2 rfl
  have xc : (c.seam j).At (f.chord j.castSucc) (fun x => x.2.2.1) :=
    fun _ _ h => h.2.2.1 rfl
  have xa : (c.seam j).At (f.rail j.castSucc) (fun x => x.2.2.2) :=
    fun _ _ h => h.2.2.2 rfl
  let T : Option c.J → Bit × c.S × c.S → ℂ :=
    Option.elim' (fun x => d.main j x.1 x.2.1 x.2.2)
      (fun k x => d.V j k x.1 x.2.1 * d.W j k x.2.2)
  refine (tp_sum_length (T := T) (c.seam_width j) _ c.kraft ?_).congr (fun x => ?_)
  · rintro (_|k)
    · have step := (yc.band.prod (xc.band_send _)).tp
        (fun v => if v.1 = v.2 then 1 else 0)
      have op := (z.band.prod (ya.band.prod (xa.band_send _))).tp
        (fun v => d.B j v.1 v.2.1 v.2.2)
      refine ((step.mul op).congr ?_).mono ?_
      · intro x
        change _ = d.main j _ _ _
        simp [Data.main]
      · rw [f.chord_step, f.rail_step, rate, length, bits_prod]
        linarith [charge_le (f := f)]
    · have hy := (z.band.prod ((yc.band_send _).prod ya.band)).tp
        (fun v => d.V j k v.1 v.2)
      have hx := ((xc.band_send _).prod xa.band).tp (d.W j k)
      refine (hy.mul hx).mono ?_
      rw [f.vertical, f.vertical, add_zero, zero_add]
      exact c.patch_bound big k
  · rw [Fintype.sum_option]
    rfl

/-! ### Contraction -/

def cover := f.layout.prod (Layout.pi c.posts)

def fee (i : f.Times) (p : Plane) :=
  dist p (f.chord i) * bits c.C + dist p (f.rail i) * bits c.A

lemma pay (i : f.Times) (p : Plane) :
    Band c.cover p (fun x => x.2 i) (c.fee i p) := by
  have hc : c.cover.At (f.chord i) (fun x => (x.2 i).1) :=
    fun _ _ h => (h.2 i).1 rfl
  have ha : c.cover.At (f.rail i) (fun x => (x.2 i).2) :=
    fun _ _ h => (h.2 i).2 rfl
  rw [fee, dist_comm p, dist_comm p]
  exact (hc.band_send p).prod (ha.band_send p)

lemma budget :
    c.fee 0 src + c.fee (Fin.last _) dst + f.n * c.rate ≤ f.price := by
  unfold fee rate
  rw [f.src_chord, f.dst_chord]
  calc
    _ ≤ bits c.S + (2*f.gap + 4*f.tol)*bits c.A + f.n*f.tol := by
      have h := mul_le_mul_of_nonneg_right (f.src_rail 0) (bits_nonneg c.A)
      have g := mul_le_mul_of_nonneg_right f.dst_last (bits_nonneg c.A)
      rw [f.x₀] at h
      rw [f.x_last] at g
      rw [f.x₀, f.x_last, bits_prod]
      linarith only [h, g]
    _ ≤ f.price := by
      unfold Format.price
      linarith only [c.size, mul_le_mul_of_nonneg_right c.gain f.gap_pos.le,
        mul_le_mul_of_nonneg_right f.stations_le f.tol_pos.le, f.u_mul_tol,
        mul_le_mul_of_nonneg_right c.bits_A f.tol_pos.le, f.tol_le_gap,
        f.gap_pos]

theorem tp (big : f.Big) (d : c.Data ℂ) : TP f.layout d.out f.price := by
  have hx : c.cover.At src (fun x => x.1.1) := fun _ _ h => h.1.1 rfl
  have hy : c.cover.At dst (fun x => x.1.2.1) := fun _ _ h => h.1.2.1 rfl
  have gate (j) : TP c.cover
      (fun x => d.gate j (x.1.2.2 j) (x.2 j.succ) (x.2 j.castSucc)) c.rate :=
    (c.seam_tp big d j).pull (M := c.cover)
      (f := fun x => (x.1.2.2 j, x.2 j.succ, x.2 j.castSucc))
      (fun _ _ _ h => ⟨h.1.2.2 j, h.2 j.succ, h.2 j.castSucc⟩)
  have hlo := ((c.pay 0 src).prod hx.band).tp (fun v => d.L v.1 v.2)
  have hhi := (hy.band.prod (c.pay (Fin.last _) dst)).tp (fun v => d.R' v.1 v.2)
  refine ((hlo.mul hhi).mul
    (TP.prod (s := Finset.univ) (fun j _ => gate j))).contract.mono ?_
  simpa only [add_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] using c.budget

end Chord

end OAI.NumberTheory.Transcendence.PadicLogarithms.Obs
