module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Cast
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Arena.Valve

/-!
# Reading a chord of the cast positive sensor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
open scoped _root_.OAI.Analysis.Langlands

open Logic.Langlands.Pulse Real Stage ZMod


section
variable {M : Mission} {L : Stage M} {P : ℝ}

private lemma abs_gap {a a' b b' : ℝ} :
    |a*b - a'*b'| ≤ |a| * |b-b'| + |a-a'| * |b'| := by
  simpa [← mul_sub, ← sub_mul, abs_mul] using abs_sub_le (a*b) (a*b') (a'*b')

-- Touch variant of Stage.Valid.dir_dot (same proof, taking the
-- witness directly). Positive-area hypotheses would suffice if
-- one ignored all zero-weight pixel pairs.
private lemma ray_touch (h : L.Valid P) (d : ℕ) {p : Nat.Primes}  (hp : M.good p)
    {b c : Band} (gb : b.Good) (gc : c.Good)
    {i : L.pane .low b} {k : L.pane .high c}
    (ha : (show Cross L b c from ⟨p⟩).Touch (i,k)) :
    |L.dir .high c d k ⬝ᵥ L.dir .low b d i - M.value d p 1| ≤
      exp (M.load d b + M.load d c - P) := by
  obtain ⟨x,y,hx,hy,e⟩ := ha
  have sx := h.mem_support gb hx
  have sy := h.mem_support gc hy
  rw [← h.ray_exact d hp (j := 1) Nat.zero_lt_one sx.2 sy.2 e, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  let t := M.offset d + tune .low d * b.t
  let u := M.offset d + tune .high d * c.t
  calc
    _ ≤ ∑ _l : Fin M.r, (exp u * exp (t-P) + exp (u-P) * exp t) := by
      refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun l _ => abs_gap.trans ?_)
      exact add_le_add
        (mul_le_mul (h.dir_level _ _ gc k _) (h.dir_err d gb hx _) (abs_nonneg _) (exp_pos _).le)
        (mul_le_mul (h.dir_err d gc hy _) (h.ray_level _ _ gb sx _) (abs_nonneg _) (exp_pos _).le)
    _ = (2 * M.r) * exp (t + u - P) := by
      rw [← exp_add, ← exp_add,
        show u + (t-P) = t + u - P by ring,
        show u-P+t = t + u - P by ring,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ exp (2 * M.r) * exp (t + u - P) :=
      mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (2 * M.r)]) (exp_pos _).le
    _ ≤ _ := by
      have bt : t + 2 * M.r ≤ M.load d b := by
        dsimp [t, Mission.load, Mission.constant]
        rw [add_right_comm]
        refine add_le_add le_rfl ((le_abs_self _).trans ?_)
        rw [abs_mul, abs_tune]
      have cu : u ≤ M.load d c := offset_le_load _ _ _
      rw [← exp_add, exp_le_exp]
      linarith

end

namespace Session

variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers]
open Scene Site Receiver Roster Packet CastMembers

abbrev Digit [Tick] (i : Segment) := V → ZMod (packet.ℓ i)

/-- One scan can be heard as this digit. -/
def Heard (i : ∀ [Tick], Segment) (p : ∀ [Tick], Nat.Primes)
    (d : ∀ [Tick], Digit i) : Prop :=
  Often (∃ α : UnitAddCircle,
    dist (tone p (theta (station i))) α ≤ phaseLag ∧
    ∀ v, toAddCircle (d v) = packet.index v • α)

variable (i : ∀ [Tick], Segment) {p : ∀ [Tick], Nat.Primes}

section
omit [CastMembers]

lemma hears : Heard i (station i) (packet.coord i) := by
  unfold Heard
  pulse [(sta i).sound,crt] with s c
  refine ⟨↑(((packet.ℓ i).val:ℝ)⁻¹), s.hit, fun v => ?_⟩
  rw [← (c v).2 i,toAddCircle_natCast, ← AddCircle.coe_nsmul, nsmul_eq_mul,
    div_eq_mul_inv]

lemma Route.mute (r : Route p) (h : Often (p ∉ sep (station i))) :
    Heard i p 0 := by
  unfold Heard
  pulse [r.zone,h,(sta i).sound] with z h s
  exact ⟨0,s.miss p z h,by simp⟩

end

variable {i} {d : ∀ [Tick], Digit i}

private lemma decode (h : Heard i p d) :
    Often (∀ v, dist (↑(theta (station i) * (M.value M.d p 1 * A.u v) : ℝ)) (toAddCircle (d v)) ≤
      exp cash * phaseLag) := by
  unfold Heard at h
  pulse [h,crt] with h c
  obtain ⟨α,l,e⟩ := h
  intro v
  have g : (↑(theta (station i) * (M.value M.d p 1 * A.u v) : ℝ) : UnitAddCircle) =
      packet.index v • tone p (theta (station i)) := by
    rw [tone, ← AddCircle.coe_nsmul,nsmul_eq_mul]
    change (↑(theta (station i) * (M.value M.d p 1 * (u * packet.index v)) : ℝ) :
      UnitAddCircle) = _
    congr 1; ring
  rw [g,e,dist_eq_norm, ← smul_sub]
  rw [dist_eq_norm] at l
  exact norm_nsmul_le.trans (mul_le_mul (c v).1 l (norm_nonneg _) (exp_pos _).le)

private abbrev cutoff [Tick] := exp (-6*F)
private abbrev offsetCap [Tick] := exp (K*F) / n
private abbrev stepCap [Tick] := exp (-10*cash) * exp cash

private lemma move : Often (∀ v, |A.u v| ≤ stepCap) := by
  pulse [u_small,crt] with s c
  intro v
  change |u * (packet.index v:ℝ)| ≤ _
  rw [abs_mul,abs_of_nonneg (show (0:ℝ) ≤ packet.index v from Nat.cast_nonneg _)]
  exact mul_le_mul s (c v).1 (by positivity) (exp_pos _).le

section
omit [Site] [Roster] [Packet] [CastMembers]

omit [Receiver] in
private lemma load {b : ∀ [Tick], Band} (g : FieldOK b) :
    glim (M.load M.d b) ≼ₙ glim T := by
  have h : Often (|b.t| ≤ F) := g.fits.imp fun f => f.time
  unfold Mission.load
  pace [h,hT]

variable {b c : ∀ [Tick], Band}

private lemma thin : Often (M.r * (2*cutoff + 3/n) ≤ exp (-5*F)) := by
  pace [hT,depth]

private lemma drift (gb : FieldOK b) :
    Often (exp (M.load M.d b) * stepCap + 1/n ≤ cutoff) := by
  pace [hk,hT,depth,load gb]

private lemma accuracy (gb : FieldOK b) (gc : FieldOK c) :
    Often (2 / N + θcap * (M.r * (exp (M.load M.d c) * (1/n + offsetCap)) +
      exp (M.load M.d b + M.load M.d c - px) * stepCap) +
      exp cash * phaseLag ≤ 8/N) := by
  have pos : Often (0 < N) := .pure (NeZero.pos _)
  have a : Often (θcap * (M.r * (exp (M.load M.d c) * (1/n + offsetCap))) ≤ 1/N) := by
    pace [hT,depth,pos,logNt,load gc]
  have d : Often (θcap * (exp (M.load M.d b + M.load M.d c - px) * stepCap) ≤ 1/N) := by
    pace [hk,hT,pos,logNt,load gb,load gc]
  have z : Often (exp cash * phaseLag ≤ 1/N) := by pace [kt,pos,logNt]
  pulse [a,d,z] with a d z
  rw [mul_add θcap]
  refine (add_le_add (add_le_add le_rfl (add_le_add a d)) z).trans ?_
  rw [← add_div, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)

end

lemma Heard.near (h : Heard i p d) (r : Route p)
    {b c : ∀ [Tick], Band} (gb : FieldOK b) (gc : FieldOK c) :
    Often ((scan i c).Near (b := b) ⟨p⟩ F d) := by
  pulse [world.valid,awake,r.valid,(sta i).sound,gb.good,gc.good,decode h,move,thin,
    drift gb,accuracy gb gc] with w g vp s b0 c0 dec step thin drift acc
  intro t touch
  have ray := ray_touch w M.d vp.1 b0 c0 touch
  refine ⟨cutoff, (exp_pos _).le, thin, ?_⟩
  intro z int
  let v := A.word.get z
  have vmove (j) : |L.dir .low b M.d t.1 j * A.u v| + 1/n ≤ cutoff := by
    rw [abs_mul]
    exact (add_le_add (mul_le_mul (w.dir_le _ _ b0 _ _) (step v) (abs_nonneg _) (exp_pos _).le)
      le_rfl).trans drift
  have coarse (j) :
      |A.H.coarse (A.grid.get z) j - atPoint (A.y.get z) j| ≤ offsetCap :=
    (le_div_iff₀' (by exact_mod_cast NeZero.pos n)).mpr (g.good.coarse _ j)
  refine (phase_gate int _ _ _ (A.u v) _ _ (theta (station i)) _ (M.value M.d p 1)
    _ vmove (w.dir_le _ _ c0 _) coarse).trans (le_trans ?_ acc)
  refine add_le_add (add_le_add le_rfl (mul_le_mul s.cap (add_le_add le_rfl ?_) ?_
    (exp_pos _).le)) (dec v)
  · exact mul_le_mul ray (step v) (abs_nonneg _) (exp_pos _).le
  · unfold offsetCap
    positivity

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
