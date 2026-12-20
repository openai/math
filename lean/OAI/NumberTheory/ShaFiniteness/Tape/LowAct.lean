module

public import OAI.NumberTheory.ShaFiniteness.Tape.Low

/-!
# Vertical operators on low digits
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness.Square
open Stage.Obj

variable {D : Script} (S : Square D) (q : Nat.Primes) {f g : D.R} {v w : ℝ}

def emit (d) (f : D.R) (w) :=
  (S.low q d _).comp (S.send f w (w + f.cost D.n))

theorem low_emit (d) (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) :
    (S.low q d w).comp (S.send f v w) = S.emit q d f v := by
  rw [emit, ← S.low_prefix q d hw, Hom.assoc, S.one_comp_send hf hw le_rfl]

theorem emit_prefix (d) (hf : f.Good D.n) (hw : v ≤ w) :
    (S.emit q d f w).comp (S.send 1 v w) = S.emit q d f v := by
  rw [emit,Hom.assoc,S.send_comp_one hf le_rfl hw,S.low_emit q d hf (add_le_add_left hw _)]

/-- Action on low digits. -/
def lowAct (d) (f : D.R) := S.emit q d f d

theorem lowAct_integral (d) (hf : f.Good D.n) :
    (S.V d).Integral (S.V d) (S.lowAct q d f) :=
  (S.low_integral q _ _).comp (S.send_integral hf le_rfl)

theorem low_send (d) (hf : f.Good D.n) (hw : v + f.cost D.n ≤ w) :
    (S.low q d w).comp (S.send f v w) = (S.lowAct q d f).comp (S.low q d v) := by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _ => (S.subsingleton_V h).elim ..
  refine S.eq_radix q hd (fun u hu hv => ?_) (fun u hu => ?_)
  · rw [S.low_emit q d hf hw,S.emit_prefix q d hf hv,Hom.assoc,S.low_left q hu hv,
      lowAct,S.emit_prefix q d hf hu]
  · have hs : u + f.cost D.n + d ≤ w := by linarith
    rw [Hom.assoc (S.lowAct ..),S.low_right q hu,Hom.comp_zero,Hom.assoc,
      S.send_comm hf (D.good_pow q hd) ((D.scalar_pow ..).commute f).symm hw
        (D.wc_pow q hd hu) (D.wc_pow q hd hs) le_rfl,
      ← Hom.assoc,S.low_right q hs,Hom.zero_comp]

section Ring
variable (d : ℝ)

theorem lowAct_eq (hf : f.Good D.n) (hw : d + f.cost D.n ≤ w) :
    S.lowAct q d f = (S.low q d w).comp (S.send f d w) :=
  (S.low_emit q d hf hw).symm

theorem lowAct_one : S.lowAct q d 1 = 1 := by
  rw [S.lowAct_eq q d Op.good_one (D.wc_one le_rfl),S.low_self,S.send_one_self]
  rfl

theorem lowAct_add (hf : f.Good D.n) (hg : g.Good D.n) :
    S.lowAct q d (f + g) = S.lowAct q d f + S.lowAct q d g := by
  let w := max (d + f.cost D.n) (d + g.cost D.n)
  rw [S.lowAct_eq q d (hf.add hg) (show _ ≤ w from
      D.wc_add hf hg (le_max_left ..) (le_max_right ..)),
    S.send_add hf hg (le_max_left ..) (le_max_right ..), Hom.comp_add,
    ← S.lowAct_eq q d hf (le_max_left ..),← S.lowAct_eq q d hg (le_max_right ..)]

theorem lowAct_mul (hf : f.Good D.n) (hg : g.Good D.n) :
    S.lowAct q d (f*g) = S.lowAct q d f * S.lowAct q d g := by
  rw [S.lowAct_eq q d (hf.mul hg) (D.wc_mul hf hg le_rfl le_rfl),
    S.send_mul hf hg le_rfl le_rfl,← Hom.assoc,S.low_send q d hf le_rfl,Hom.assoc]
  rfl

theorem lowAct_zero : S.lowAct q d 0 = 0 := by
  simpa using (S.lowAct_add q d Op.good_zero Op.good_zero).symm

theorem lowAct_sub (hf : f.Good D.n) (hg : g.Good D.n) :
    S.lowAct q d (f-g) = S.lowAct q d f - S.lowAct q d g := by
  rw [eq_sub_iff_add_eq, ← S.lowAct_add q d (hf.sub hg) hg,sub_add_cancel]

theorem lowAct_commute (hf : f.Good D.n) (hg : g.Good D.n) (h : Commute f g) :
    Commute (S.lowAct q d f) (S.lowAct q d g) := by
  rw [Commute,SemiconjBy,← S.lowAct_mul q d hf hg,h.eq,S.lowAct_mul q d hg hf]

end Ring

variable {d a b : ℝ}

theorem lowAct_pow_zero (hd : 0 ≤ d) : S.lowAct q d (D.pow q d) = 0 := by
  rw [S.lowAct_eq q d (D.good_pow q hd) (D.wc_pow q hd le_rfl),S.low_right q le_rfl]

theorem lowAct_pow_long (hd : 0 ≤ d) (ha : d ≤ a) : S.lowAct q d (D.pow q a) = 0 := by
  have hp : D.pow q a = D.pow q (a-d) * D.pow q d := by rw [← D.pow_add,sub_add_cancel]
  rw [hp,S.lowAct_mul q d (D.good_pow q (sub_nonneg.mpr ha)) (D.good_pow q hd),
    S.lowAct_pow_zero q hd,mul_zero]

theorem low_low (ha : d ≤ a) (w) :
    (S.low q d a).comp (S.low q a w) = S.low q d w := by
  rcases le_total d 0 with h|hd
  · exact Hom.ext fun _ => (S.subsingleton_V h).elim ..
  have hp := hd.trans ha
  refine S.eq_radix q hp (fun u hu hw => ?_) (fun u hu => ?_)
  · rw [Hom.assoc,S.low_left q hu hw,S.low_prefix q d hu,S.low_prefix q d hw]
  · rw [Hom.assoc,S.low_right q hu, Hom.comp_zero,
      S.low_send q d (D.good_pow q hp) (D.wc_pow q hp hu),S.lowAct_pow_long q hd ha,
      Hom.zero_comp]

theorem low_lowAct (ha : d ≤ a) (hf : f.Good D.n) :
    (S.low q d a).comp (S.lowAct q a f) = (S.lowAct q d f).comp (S.low q d a) := by
  rw [S.lowAct_eq q a hf le_rfl,← Hom.assoc,S.low_low q ha,S.low_send q d hf le_rfl]

/-- Shift operator inside a digit, as suffix inclusion following shorter low projection. -/
theorem lowAct_pow (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a + d = b) :
    S.lowAct q b (D.pow q d) = (S.send (D.pow q d) a b).comp (S.low q a b) := by
  refine S.eq_radix q ha (fun u hu hw => ?_) (fun u hu => ?_)
  · have hv : u+d ≤ b := by linarith
    rw [Hom.assoc,S.low_left q hu hw,S.send_comp_one (D.good_pow q hd)
      (D.wc_pow q hd hb.le) hu,← S.low_short q hw,
      ← S.low_send q b (D.good_pow q hd) (D.wc_pow q hd hv),S.low_self]
    rfl
  · have e : S.send (D.pow q a) u b =
        (S.lowAct q b (D.pow q a)).comp (S.low q b u) := by
      rw [← S.low_send q b (D.good_pow q ha) (D.wc_pow q ha hu),S.low_self]
      rfl
    rw [Hom.assoc,S.low_right q hu,Hom.comp_zero,e,← Hom.assoc]
    change (_ * _ : (S.V b).obj ⟶ₒ (S.V b).obj).comp _ = _
    rw [← S.lowAct_mul q b (D.good_pow q hd) (D.good_pow q ha),
      ← D.pow_add, add_comm d, hb, S.lowAct_pow_zero q (by linarith),Hom.zero_comp]

theorem lowAct_suffix (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : a + d = b) (hf : f.Good D.n) :
    (S.lowAct q b f).comp (S.send (D.pow q d) a b) =
      (S.send (D.pow q d) a b).comp (S.lowAct q a f) := by
  have hab : a ≤ b := by linarith
  have e := (S.lowAct_commute q b hf (D.good_pow q hd)
    ((D.scalar_pow ..).commute _).symm).eq
  rw [S.lowAct_pow q ha hd hb] at e
  change (S.lowAct ..).comp _ = Hom.comp _ _ at e
  rw [← Hom.assoc, Hom.assoc (S.send ..), S.low_lowAct q hab hf, ← Hom.assoc] at e
  apply Hom.ext
  intro x
  obtain ⟨y,rfl⟩ := S.low_surjective q hab x
  exact DFunLike.congr_fun e y

end OAI.NumberTheory.ShaFiniteness.Square
