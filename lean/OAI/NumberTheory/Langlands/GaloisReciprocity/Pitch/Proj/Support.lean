module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sampling
public import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.IndepPair.ScoreTensorMoments
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Comparing two supports

Two outputs passing a `Plan.Support` test can cross-test each other.
The resulting inequality `Supported.cross` controls distances in terms
of the objectives; no extra cost except for fee errors on the chosen tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj

variable {S : Static} {X : Screen S} {A B C : Alphabet}

/-- Linear-test analogue: e.g. objective value <u, P(t)> on test t. -/
abbrev Objective (X : Screen S) (A : Alphabet) :=
  ∀ {B}, Port A B → X.Flag B → ℝ

structure Supported (f : Fee X) (δ M k : ℝ) (u : Objective X A) (z : X.Flag A) : Prop
    extends Surface.Plan.Support δ M k f u z where
  range : z.InRange (-M) M
  pos : 0 < M
  nonneg : 0 ≤ k

namespace Supported
variable {f : Fee X} {δ M k : ℝ}
  {u : Objective X A} {z : X.Flag A} (h : Supported f δ M k u z)
include h

lemma weight_nonneg : 0 ≤ (k : EReal) := EReal.coe_nonneg.mpr h.nonneg

lemma lower (p : Port A B) (w : X.Flag B) {N a : ℝ}
    (hN : 0 < N) (hr : w.InRange (-N) N) (ha : f.pay w ≤ a) :
    u p w ≤ (X.run p z).pair w + k * a + 1000 * δ * M * N := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add, EReal.coe_add, EReal.coe_mul]
  exact (h.test p w N hN hr).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha h.weight_nonneg)) le_rfl)

lemma upper (hpay : 0 ≤ f.pay z) :
    z.pair z ≤ u (.refl A) z + 1000 * δ * M * M := by
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_add]
  exact le_trans (le_add_of_nonneg_right (EReal.mul_nonneg h.weight_nonneg hpay)) h.self

/-- Test on a (possibly transformed) second output, also passing support.
The second objective may differ. -/
lemma cross {v : Objective X B} {y : X.Flag B} (g : Supported f δ M k v y)
    (p : Port A C) (w : X.Flag C) {a : ℝ}
    (hr : w.InRange (-M) M) (hpay : f.pay w ≤ f.pay y + ↑a) :
    y.pair y - (X.run p z).pair w ≤
      v (.refl B) y - u p w + k * a + 2000 * δ * M * M := by
  let e := 1000 * δ * M * M
  have ht : u p w + y.pair y ≤
      (X.run p z).pair w + (v (.refl B) y + e) + k * a + e := by
    apply EReal.coe_le_coe_iff.mp
    simp only [EReal.coe_add, EReal.coe_mul]
    let s := ((X.run p z).pair w : EReal)
    calc
      _ ≤ s + ↑k * f.pay w + ↑e + ↑(y.pair y) :=
        add_le_add (h.test p w M h.pos hr) le_rfl
      _ ≤ s + ↑k * (f.pay y + ↑a) + ↑e + ↑(y.pair y) :=
        add_le_add (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hpay h.weight_nonneg)) le_rfl) le_rfl
      _ = s + (↑(y.pair y) + ↑k * f.pay y) + ↑k * ↑a + ↑e := by
        rw [EReal.left_distrib_of_nonneg_of_ne_top h.weight_nonneg (EReal.coe_ne_top k)]
        ac_rfl
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl g.self) le_rfl) le_rfl
  unfold e at ht
  linarith only [ht]

end Supported

/-- Quadrilateral estimate on flags. -/
lemma four (z z' w w' : X.Flag A) :
    2 * (z.pair w - z'.pair w + (z'.pair w' - z.pair w')) ≤
      dist z z' ^ 2 + dist w w' ^ 2 := by
  simp only [← Score2.pairing_eq]
  have h := le_trans (le_abs_self _) (pairing_quadrilateral z z' w w')
  linarith only [h, sq_nonneg (dist z z' - dist w w')]

/-- Objective from a single input in another screen and a beam there. -/
def screenObj {H : Screen S} (b : Beam X H) (q : H.Flag A) : Objective X A :=
  fun p w => (H.run p q).pair (b.flag w)

namespace Supported

variable {H : Screen S} {b : Beam X H} {f : Fee X} {δ M k : ℝ}
  {q : H.Flag A} {z : X.Flag A} (h : Supported f δ M k (screenObj b q) z)
include h

lemma norm_sq (hpay : 0 ≤ f.pay z) (hb : dist (b.flag z) 0 ≤ dist z 0) :
    dist z 0 ^ 2 ≤ dist q 0 ^ 2 + 2000 * δ * M * M := by
  have ht := h.upper hpay
  simp only [screenObj, Rack.run_refl, ← Score2.pairing_eq, pairing_self] at ht
  linarith only [ht, dist_sq_eq q (b.flag z), sq_nonneg (dist q (b.flag z)),
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hb]

lemma static (D : S.Flag A) {N : ℝ}
    (hN : 0 < N) (hr : D.InRange (-N) N) (hpay : f.pay (X.play D) ≤ 0) :
    q.pair (H.play D) ≤ z.pair (X.play D) + 1000 * δ * M * N := by
  simpa [screenObj] using
    h.lower (.refl A) _ hN (X.play_inRange hr) (a := 0) (by simpa using hpay)

private lemma cross_run {q' : H.Flag B} {z' : X.Flag B}
    (h' : Supported f δ M k (screenObj b q') z')
    (p : Port A C) (p' : Port B C)
    (hpay' : f.pay (X.run p' z') ≤ f.pay z') :
    (X.run p' z').pair (X.run p' z') - (X.run p z).pair (X.run p' z') ≤
      (H.run p' q').pair (b.flag (X.run p' z')) -
        (H.run p q).pair (b.flag (X.run p' z')) + 2000 * δ * M * M := by
  simpa [screenObj] using
    h.cross h' p _ (X.run_inRange p' h'.range) (a := 0) (by simpa using hpay')

/-- Nonexpansion estimate after two (possibly different) extensions. -/
lemma dist_sq {q' : H.Flag B} {z' : X.Flag B}
    (h' : Supported f δ M k (screenObj b q') z')
    (p : Port A C) (p' : Port B C)
    (hpay : f.pay (X.run p z) ≤ f.pay z)
    (hpay' : f.pay (X.run p' z') ≤ f.pay z')
    (hb : ∀ x y : X.Flag C, dist (b.flag x) (b.flag y) ≤ dist x y) :
    dist (X.run p z) (X.run p' z') ^ 2 ≤
      dist (H.run p q) (H.run p' q') ^ 2 + 8000 * δ * M * M := by
  let v := X.run p z
  let w := X.run p' z'
  have e : dist v w ^ 2 = (v.pair v - w.pair v) + (w.pair w - v.pair w) := by
    simp only [← Score2.pairing_eq, pairing_self]
    rw [dist_sq_eq v w, pairing_comm w v]
    ring
  linarith only [e, h.cross_run h' p p' hpay', h'.cross_run h p' p hpay,
    four (H.run p q) (H.run p' q') (b.flag v) (b.flag w),
    (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (hb v w)]

end Supported

lemma pair_registers (F : X.Flag A) (D : S.Flag B) :
    (X.run (.left A B) F).pair (X.run (.right A B) (X.play D)) =
      F.mean * D.mean :=
  (X.registers (Port.apart A B)).pair_left_right F D

lemma pair_adjoin_lower (F : X.Flag A) (D : S.Flag B) (hx : X.rank = 1) :
    F.mean * D.mean + dist D 0 ^ 2 ≤
      (X.adjoin F D).pair (X.play (S.run (.right A B) D)) := by
  rw [X.play_run, ← pair_registers]
  unfold Screen.adjoin
  simp only [← Score2.pairing_eq, ← Score2.coneAdd_eq]
  apply le_trans _ (pairing_coneAdd_ge ..)
  apply add_le_add le_rfl
  rw [Score2.pairing_eq, Rack.pair_run, Screen.pair_play, hx, one_mul,
    ← Score2.pairing_eq, pairing_self]

lemma dist_adjoin_upper (F : X.Flag A) (D : S.Flag B) (y : X.Flag (A.prod B)) (hx : X.rank = 1) :
    dist (X.adjoin F D) y ^ 2 ≤
      dist (X.run (.left A B) F) y ^ 2 + dist D 0 ^ 2 +
        2 * (F.mean * D.mean - y.pair (X.play (S.run (.right A B) D))) := by
  let w := X.run (.left A B) F
  let v := X.run (.right A B) (X.play D)
  have e : pairing v v = dist D 0 ^ 2 := by
    unfold v
    rw [Score2.pairing_eq, Rack.pair_run, Screen.pair_play, hx, one_mul,
      ← Score2.pairing_eq, pairing_self]
  rw [X.play_run, ← pair_registers]
  unfold Screen.adjoin
  simp only [← Score2.pairing_eq, ← Score2.coneAdd_eq]
  rw [dist_sq_eq, dist_sq_eq w, ← pairing_self, pairing_coneAdd_self, ← pairing_self w, e]
  linarith only [pairing_comm y v, pairing_coneAdd_ge w v y]

lemma mean_mem (D : S.Flag B) {M : ℝ} (h : D.InRange (-M) M) :
    -M ≤ D.mean ∧ D.mean ≤ M := by
  have hc (c : ℝ) : (Score.constant c : Score (S.Cut B)).L1 :=
    (Score2.constant c).l2.l1
  constructor
  · simpa [S.rank_eq] using Score.mean_monotone (hc _) D.l2.l1 h.1
  · simpa [S.rank_eq] using Score.mean_monotone D.l2.l1 (hc _) h.2

/-- Support projection commutes up to small error with adjoining a fresh
static factor. No opposition assumption on that factor. -/
lemma Supported.passive {H : Screen S} {b : Beam X H} {f : Fee X} {δ M k : ℝ}
    {q : H.Flag A} {z : X.Flag A} (h : Supported f δ M k (screenObj b q) z)
    {D : S.Flag B} {y : X.Flag (A.prod B)}
    (h' : Supported f δ M k (screenObj b (H.adjoin q D)) y)
    (hd : D.InRange (-M) M)
    (hx : X.rank = 1) (hh : H.rank = 1)
    (hst : ∀ {C} (F : S.Flag C), F.InRange (-M) M → f.pay (X.play F) ≤ 0)
    (hpay : f.pay (X.run (.left A B) z) ≤ f.pay z)
    (hb : ∀ x y : X.Flag (A.prod B), dist (b.flag x) (b.flag y) ≤ dist x y) :
    dist (X.adjoin z D) y ^ 2 ≤ 12000 * δ * M * M := by
  have h₁ : dist (X.run (.left A B) z) y ^ 2 ≤ dist D 0 ^ 2 + 8000 * δ * M * M := by
    have e := h.dist_sq h' (.left A B) (.refl _) hpay (by simp) hb
    rw [Rack.run_refl, Rack.run_refl, ← H.adjoin_zero, H.dist_adjoin_right, hh,
      one_mul, dist_comm 0 D] at e
    exact e

  have h₂ := S.run_inRange (.right A B) hd
  have h₃ : (Score2.constant (-D.mean) : S.Flag A).InRange (-M) M := by
    obtain ⟨hl, hu⟩ := mean_mem D hd
    exact ⟨Score.constant_mono (neg_le_neg hu), Score.constant_mono (neg_le.mpr hl)⟩
  have h₄ := h.static _ h.pos h₃ (hst _ h₃)
  simp only [Screen.play_constant, Score2.toScore_constant, Score.pair_constant] at h₄
  linarith only [h₁, h₄, h'.static _ h.pos h₂ (hst _ h₂),
    dist_adjoin_upper z D y hx, pair_adjoin_lower q D hh]

/-- Asymmetric two-step motion estimate.

Think `zp,zm` the forward/backward motions of z by some symmetry, and `qp`
the forward motion of q by a symmetry on the comparison screen, intertwined
by the beam. Only the pairing relations, supported objective values, and
one beam distance are needed. In use α ≈ 1 and beam distance ≤ original + small. -/
lemma Supported.motion {H : Screen S} (b : Beam X H) {f : Fee X} {δ M k : ℝ}
    {u : Objective X A} {z : X.Flag A} (h : Supported f δ M k u z)
    (q qp : H.Flag A) {α : ℝ} (ha : 0 ≤ α)
    (hu : ∀ w, u (.refl A) w = α * q.pair (b.flag w))
    (zp zm : X.Flag A) {a : ℝ}
    (hrp : zp.InRange (-M) M) (hrm : zm.InRange (-M) M)
    (hp : f.pay zp ≤ f.pay z + ↑a)
    (hm : f.pay zm ≤ f.pay z + ↑a)
    (he : zp.pair zp = z.pair z)
    (hd : z.pair zm = zp.pair z)
    (he' : qp.pair (b.flag zp) = q.pair (b.flag z))
    (hd' : qp.pair (b.flag z) = q.pair (b.flag zm)) :
    2 * dist z zp ^ 2 ≤
      α * (dist q qp ^ 2 + dist (b.flag z) (b.flag zp) ^ 2) +
      4 * (k * a + 2000 * δ * M * M) := by
  have h₁ := h.cross h (.refl _) zp hrp hp
  have h₂ := h.cross h (.refl _) zm hrm hm
  rw [Rack.run_refl, hu, hu] at h₁ h₂
  rw [hd] at h₂
  have e : dist z zp ^ 2 = (z.pair z - z.pair zp) + (z.pair z - zp.pair z) := by
    nth_rw 2 [← he]
    simp only [← Score2.pairing_eq, pairing_self]
    rw [dist_sq_eq z zp, pairing_comm zp z]
    ring
  have h₃ := mul_le_mul_of_nonneg_left (four q qp (b.flag z) (b.flag zp)) ha
  rw [he', hd'] at h₃
  linarith only [e, h₁, h₂, h₃]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Proj
