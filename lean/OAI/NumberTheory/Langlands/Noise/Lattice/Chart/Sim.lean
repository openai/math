module

public import OAI.NumberTheory.Langlands.Noise.Lattice.Chart

/-!
# Simulations and small lists

The linear simulation at z multiplies the active chart coordinate by z
and rounds. For approximate ring laws, condition on the centers of all
arguments and compare increments: the large main terms cancel in the active
coordinate, leaving a bounded lift, so the range has small cardinality.

For a rational coefficient with extra denominator, correct by a bounded
residual. First make the source chart point integral in the source lattice
by changing it modulo that lattice; this doesn't affect increments under
good noise. Thus the correction list costs only the extra denominator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Noise.Lattice

open NumberField Module

variable {E K : Type} [Field E] [NumberField E]
    [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open Real (exp)
open Cloud

variable {S : Setup E K} {k D n : ℕ}
    {p : Params S k D n}

namespace Chart

open ArithmeticGeometry.Langlands SetTheory.Langlands

variable (c : Chart p)

local notation "A" => Word K k

def lin (z : ℂ) (x : A) : A :=
  S.red k (p.rnd.approx (z * S.act (c.pt x))) -
    S.red k (p.rnd.approx (z * S.act (c.pt 0)))

lemma lin_zero (x) : c.lin 0 x = 0 := by simp [lin]

lemma lin_zero_input (z) : c.lin z 0 = 0 := sub_self _

lemma track_lin (d : ℕ) (z : ℂ) (x y) :
    Track S d (c.lin z x - c.lin z y) (z * S.act (c.gap x y)) (p.B+p.B) (p.B+p.B) := by
  have h (w) : Track S d (S.red k (p.rnd.approx w)) w p.B p.B :=
    ⟨_, rfl, p.rnd.mem .., p.rnd.act _, p.rnd.off _⟩
  rw [lin, lin, sub_sub_sub_cancel_right, gap, map_sub, mul_sub]
  exact (h _).sub (h _)

private lemma few_one {X L : Type} {f : X → A} {g : X → L} (hg : Few (p.v^3) g)
    (h : ∀ x y, g x = g y → Track S 1 (f x - f y) 0 p.T p.T) :
    Few (listSize k) f :=
  p.few Nat.one_pos (by simpa using one_le_pow₀ (n := 2) p.b1) hg h

lemma lin_add (z w : ℂ) :
    Few (listSize k) (fun x ↦ c.lin (z+w) x - c.lin z x - c.lin w x) := by
  refine few_one (p := p) ((Few.const ()).weaken (one_le_pow₀ p.vp)) ?_
  intro x y _
  refine (((c.track_lin 1 (z+w) x y).sub (c.track_lin 1 z x y)).sub
    (c.track_lin 1 w x y)).congr (by abel) (by ring) ?_ ?_ <;>
    growth [p.h.b, p.h.u, p.h.t]

lemma lin_fewAdd (z : ℂ) : FewAdd (listSize k) (c.lin z) := by
  have h := ((c.few.comp (fun x : A × A ↦ x.1+x.2)).pair (c.few.comp Prod.fst)).pair
    (c.few.comp Prod.snd)
  rw [← sq, ← pow_succ] at h
  apply few_one h
  rintro ⟨x, u⟩ ⟨y, v⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨hs, hx⟩, hu⟩ := he
  have e : c.gap (x+u) (y+v) = c.gap x y + c.gap u v :=
    c.identify hs (((c.box_gap ..).add (c.box_gap ..)).mono (by growth [p.h.b]))
      (by rw [map_add, c.red_gap hx, c.red_gap hu]; abel)
  refine (((c.track_lin 1 z (x+u) (y+v)).sub (c.track_lin 1 z x y)).sub
    (c.track_lin 1 z u v)).congr (by dsimp only; abel) (by rw [e, map_add]; ring)
      ?_ ?_ <;> growth [p.h.b, p.h.u, p.h.t]

private lemma gap_lin {w : ℂ} (hw : ‖w‖ ≤ p.B) {x y}
    (he : c.center (c.lin w x) = c.center (c.lin w y)) :
    ‖S.act (c.gap (c.lin w x) (c.lin w y)) - w * S.act (c.gap x y)‖ ≤ p.B+p.B := by
  obtain ⟨z, e, mem, act, off⟩ := c.track_lin p.d w x y
  rw [c.identify he ⟨mem, ?_, ?_⟩ e]
  · exact act
  · apply (norm_le_norm_sub_add _ _).trans
    refine (add_le_add act (norm_mul_le ..)).trans ?_
    refine (add_le_add le_rfl (mul_le_mul hw (c.box_gap x y).act
      (norm_nonneg _) p.bp.le)).trans ?_
    growth [p.h.b, p.h.r]
  · exact off.trans (by growth [p.h.b, p.h.u])

lemma lin_mul {z w : ℂ} (hz : ‖z‖ ≤ bound k) (hw : ‖w‖ ≤ bound k) :
    Few (listSize k) (fun x ↦ c.lin (z*w) x - c.lin z (c.lin w x)) := by
  apply few_one ((c.few.comp (c.lin w)).weaken (le_self_pow₀ p.vp (by decide)))
  intro x y he
  have h : ‖z * S.act (c.gap (c.lin w x) (c.lin w y)) - z*w * S.act (c.gap x y)‖ ≤
      p.B * (p.B+p.B) := by
    rw [mul_assoc, ← mul_sub, norm_mul]
    exact mul_le_mul (hz.trans p.h.coeff) (c.gap_lin (hw.trans p.h.coeff) he)
      (norm_nonneg _) p.bp.le
  refine ((c.track_lin 1 (z*w) x y).sub ((c.track_lin 1 z _ _).shift h)).congr
    (by abel) (sub_self _) ?_ ?_ <;> growth [p.h.b, p.h.u, p.h.t]

lemma lin_coeff {u d} (hd : Den k d) (hu : Coeff S k d u) :
    Few (listSize k) (fun x ↦ c.lin (S.σ u) x - Word.red k (S.τ u) * x) := by
  apply p.few (Nat.mul_pos hd.pos p.d_pos) _
    (c.few.weaken (le_self_pow₀ p.vp (by decide)))
  · intro x y e
    have h : Track S (d*p.d) (Word.red k (S.τ u) * (x-y))
        (S.σ u * S.act (c.gap x y)) 0 (p.B * (p.B^11 * p.U)) := by
      refine ⟨S.lift u * c.gap x y, by rw [map_mul, hu.red_lift, c.red_gap e],
        S.lat_mul hu.lat (c.box_gap ..).mem, ?_, ?_⟩
      · rw [map_mul, hu.act_lift, sub_self, norm_zero]
      · rw [map_mul]
        exact (norm_mul_le ..).trans <| mul_le_mul (hu.off_lift.trans p.h.coeff)
          (c.box_gap ..).off (norm_nonneg _) p.bp.le
    refine ((c.track_lin _ (S.σ u) x y).sub h).congr (by rw [mul_sub]; abel)
      (sub_self _) ?_ ?_ <;> growth [p.h.b, p.h.u, p.h.t]
  · rw [Nat.cast_mul, sq]
    exact mul_le_mul (hd.le.trans p.h.coeff) p.d_le (by positivity) p.bp.le

def source (i : ℕ) (x) := c.pt x - p.rnd.rem (D^i) (c.pt x)

def err (i j : ℕ) (u : E) (x) := p.rnd.rem (D^j) (S.lift u * c.source i x)

def corr (i j : ℕ) (u : E) (x : A) : A :=
  Word.red k (S.τ u) * x - S.red k (c.err i j u x) + S.red k (c.err i j u 0)

lemma corr_zero (i j u) : c.corr i j u 0 = 0 := by simp [corr]

lemma corr_coeff {i j a u} (hij : i < j) (ha : 0 < a) (hu : Coeff S k (a * D) u) :
    Few (a ^ finrank ℚ E) (fun x ↦ c.corr i j u x - Word.red k (S.τ u) * x) := by
  have hf : Few (a ^ finrank ℚ E) (c.err i j u) := by
    apply p.rnd.rem_few ha
    intro x
    refine S.lat_mono ?_ (S.lat_mul hu.lat (p.rnd.mem_rem (D^i) (c.pt x)))
    rw [mul_assoc, ← pow_succ']
    exact mul_dvd_mul_left _ (pow_dvd_pow _ hij)
  exact (hf.map (fun z ↦ S.red k (c.err i j u 0) - S.red k z)).congr (by intro; unfold corr; abel)

/-- Increment at a stable point. The extra inactive contribution (relative
to unchanged noise coordinate) is tiny even over the full typical range of
source inactive sizes. -/
structure Sim (i j : ℕ) (z : ℂ) (f : A → A) : Prop where
  le : ‖z‖ ≤ p.B
  track {x y} (hx : x ∉ c.bad) (hy : p.Box 1 y) (hi : y ∈ S.lat (D^i))
      (ho : ‖S.off y‖ ≤ p.B * p.width i) :
    Track S (D^j) (f (x + S.red k y) - f x) (z * S.act y) (2*p.B)
      (p.width j / p.B^30)

lemma sim_lin (i j) {z} (hz : ‖z‖ ≤ p.B) : c.Sim i j z (c.lin z) := by
  refine ⟨hz, fun {x y} hx hy _ _ ↦ ?_⟩
  have h := c.track_lin (D^j) z (x + S.red k y) x
  rw [c.increment hx hy] at h
  exact h.weaken (by rw [two_mul]) (by growth [p.h.b, p.width_lo j])

lemma sim_zero (i j) : c.Sim i j 0 0 := by
  have h := c.sim_lin i j (by simpa using p.bp.le : ‖(0 : ℂ)‖ ≤ p.B)
  rwa [show c.lin 0 = 0 from funext c.lin_zero] at h

lemma Sim.neg {c : Chart p} {i j z f} (h : c.Sim i j z f) : c.Sim i j (-z) (-f) := by
  refine ⟨by simpa using h.le, fun hx hy hi ho ↦ ?_⟩
  rw [Pi.neg_apply, Pi.neg_apply, neg_mul, neg_sub_neg, ← neg_sub]
  exact (h.track hx hy hi ho).neg

private lemma inactive {i j u d} (hij : i < j) (hu : Coeff S k d u)
    {y} (ho : ‖S.off y‖ ≤ p.B * p.width i) :
    ‖S.off (S.lift u * y)‖ + (p.B+p.B) ≤ p.width j / p.B^30 := by
  rw [map_mul]
  have h := (norm_mul_le ..).trans (mul_le_mul (hu.off_lift.trans p.h.coeff) ho
    (norm_nonneg _) p.bp.le)
  exact (add_le_add h le_rfl).trans (by growth [p.h.b, p.width_lo i, p.width_step hij])

lemma sim_mul {i j u} (hij : i < j) (hu : Coeff S k D u) :
    c.Sim i j (S.σ u) (fun x ↦ Word.red k (S.τ u) * x) := by
  refine ⟨(hu.arch _).trans p.h.coeff, fun {x y} _ _ hi ho ↦
    ⟨S.lift u * y, by rw [map_mul, hu.red_lift, mul_add]; abel,
     S.lat_mono ?_ (S.lat_mul hu.lat hi), ?_, ?_⟩⟩
  · rw [← pow_succ']; exact pow_dvd_pow _ hij
  · rw [map_mul, hu.act_lift, sub_self, norm_zero]; linarith [p.bp]
  · exact le_trans (le_add_of_nonneg_right (add_nonneg p.bp.le p.bp.le)) (inactive hij hu ho)

lemma sim_corr {i j d u} (hij : i < j) (hu : Coeff S k d u) :
    c.Sim i j (S.σ u) (c.corr i j u) := by
  refine ⟨(hu.arch _).trans p.h.coeff, fun {x y} hx hy hi ho ↦ ?_⟩
  let z := x + S.red k y
  have e : c.source i z - c.source i x = y := by
    have e' : c.pt z - c.pt x = y := c.increment hx hy
    rw [source, source, p.rnd.congr (by rwa [e'] : c.pt z - c.pt x ∈ S.lat (D^i))]
    rwa [sub_sub_sub_cancel_right]
  refine ⟨S.lift u * y - (c.err i j u z - c.err i j u x), ?_, ?_, ?_, ?_⟩
  · unfold corr
    rw [map_sub, map_sub, map_mul, hu.red_lift, mul_add]
    dsimp only [z]; abel
  · rw [← e, mul_sub, sub_sub_sub_comm]
    exact (S.lat _).sub_mem (p.rnd.mem_rem ..) (p.rnd.mem_rem ..)
  · rw [map_sub, map_mul, hu.act_lift, sub_right_comm, sub_self, zero_sub, norm_neg,
      map_sub, two_mul]
    exact (norm_sub_le ..).trans (add_le_add (p.rnd.act_rem ..) (p.rnd.act_rem ..))
  · rw [map_sub, map_sub]
    refine (norm_sub_le ..).trans (le_trans ?_ (inactive hij hu ho))
    exact add_le_add le_rfl ((norm_sub_le ..).trans
      (add_le_add (p.rnd.off_rem ..) (p.rnd.off_rem ..)))

end Chart
end OAI.NumberTheory.Langlands.Noise.Lattice
