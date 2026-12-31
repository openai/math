module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Linearize.Run.Pulse.Budget
public import OAI.NumberTheory.Langlands.WireSys.Mix
import OAI.NumberTheory.Langlands.Degree.DegreeSlice

/-!
# Mixtures of trials

Combine trials by direct product of predicate systems and positive
mixture of rank and degree, thereby combining contiguous slope bins.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac NNReal

variable {C : Ac.{0}} [Tensor C] {W V : WireSys C} {A B : C}

namespace WireSys.Mix

variable (m : W.Mix V)

def join (p q : EReal) : EReal := ↑m.a * p + ↑m.b * q

theorem join_mono {p p' q q' : EReal} (hp : p ≤ p') (hq : q ≤ q') :
    m.join p q ≤ m.join p' q' :=
  add_le_add (mul_le_mul_of_nonneg_left hp (EReal.coe_nonneg.mpr m.left.le))
    (mul_le_mul_of_nonneg_left hq (EReal.coe_nonneg.mpr m.right.le))

theorem join_coe (p q : ℝ) : m.join ↑p ↑q = ↑(m.blend p q) := by
  simp [join, blend]

theorem join_add (p p' q q' : EReal) :
    m.join (p + p') (q + q') = m.join p q + m.join p' q' := by
  simp only [join]
  rw [EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr m.left.le) (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr m.right.le)
        (EReal.coe_ne_top _)]
  ac_rfl

theorem join_split {p q : EReal} (h : m.join p q ≠ ⊥) : p ≠ ⊥ ∧ q ≠ ⊥ := by
  rw [join, EReal.add_ne_bot_iff] at h
  constructor
  · rintro rfl; exact h.1 (EReal.coe_mul_bot_of_pos m.left)
  · rintro rfl; exact h.2 (EReal.coe_mul_bot_of_pos m.right)

def pull (f : W.Hom V) (hf : Continuous (f.app (X := A)))
    (D : Degree (V.pred A)) : Degree (W.pred A) where
  toFun p := D (f p)
  bot := by rw [f.app_bot, D.bot]
  top_ne_bot := by rw [f.app_top]; exact D.top_ne_bot
  bounded := by obtain ⟨c, h⟩ := D.bounded; exact ⟨c, fun _ => h _⟩
  supermod := by intro p q; dsimp only; rw [f.app_sup, f.app_inf]; exact D.supermod _ _
  usc := D.usc.comp hf

/-- Weighted sum of degrees on the two axes. -/
def degree (D : Degree (W.pred A)) (E : Degree (V.pred A)) : Degree (m.sys.pred A) :=
  let a : ℝ≥0 := ⟨m.a, m.left.le⟩
  let b : ℝ≥0 := ⟨m.b, m.right.le⟩
  a • pull m.fst m.uniform_fst.continuous D + b • pull m.snd m.uniform_snd.continuous E

end WireSys.Mix

namespace ArithmeticIntersections.Linearize.Run.Mix

open Elim
open WireSys.Mix

variable {S : Symbols C} {I : Initial S W} {ε : ℝ}
variable {R T : Run I ε} (m : R.V.Mix T.V)

/-- Mixed degree. -/
def d (x : S.sym A) : Degree (m.sys.pred A) := m.degree (R.D x) (T.D x)

theorem d_eq (x : S.sym A) (p : m.sys.pred A) :
    d m x p = m.join (R.D x (m.fst p)) (T.D x (m.snd p)) := rfl

theorem total (x : S.sym A) : (d m x).total = (I.P.degree x).total := by
  rw [← EReal.coe_eq_coe_iff, Degree.coe_total, d_eq, m.fst.app_top, m.snd.app_top,
    ← Degree.coe_total, ← Degree.coe_total, R.total, T.total, join_coe, blend_self]

theorem split (x : S.sym A) {p : m.sys.pred A} (h : d m x p ≠ ⊥) :
    R.D x (m.fst p) ≠ ⊥ ∧ T.D x (m.snd p) ≠ ⊥ := m.join_split h

theorem d_blend (x : S.sym A) {p : m.sys.pred A} (hp : R.D x (m.fst p) ≠ ⊥)
    (hq : T.D x (m.snd p) ≠ ⊥) :
    d m x p = ↑(m.blend (R.D x (m.fst p)).toReal (T.D x (m.snd p)).toReal) := by
  rw [d_eq, ← join_coe, (R.D x).coe_of_ne_bot hp, (T.D x).coe_of_ne_bot hq]

theorem narrow {x : S.sym A} (hx : I.N x) (p : m.sys.pred A) :
    d m x p ≤ ↑(ε * rk p) ∧ d m x p ≤ ↑(ε * (m.sys.mass A - rk p)) := by
  rw [d_eq, m.rank]
  obtain ⟨h, k⟩ := R.narrow hx (m.fst p)
  obtain ⟨h', k'⟩ := T.narrow hx (m.snd p)
  constructor
  · simpa only [join_coe, blend_mul] using m.join_mono h h'
  · simpa only [join_coe, blend_mul, blend_sub, m.mass, m.mass_eq, blend_self]
      using m.join_mono k k'

theorem even (q : W.pred B) : m.sys.EvenCut (m.emb R.e T.e q) := by
  intro A p
  rw [m.rank, (m.emb R.e T.e).rk_app, m.rank]
  change m.blend (rk (R.V.ten.rect (m.fst p) (R.e q)))
    (rk (T.V.ten.rect (m.snd p) (T.e q))) = _
  rw [R.even, T.even, R.e.rk_app, T.e.rk_app, blend_mul_right]

theorem fst_edge (p p' : m.sys.pred A) (q : W.pred B) :
    m.fst (m.sys.ten.edge p p' (m.emb R.e T.e q)) =
      R.V.ten.edge (m.fst p) (m.fst p') (R.e q) := rfl

theorem snd_edge (p p' : m.sys.pred A) (q : W.pred B) :
    m.snd (m.sys.ten.edge p p' (m.emb R.e T.e q)) =
      T.V.ten.edge (m.snd p) (m.snd p') (T.e q) := rfl

theorem share (x : S.sym A) (q : W.pred A) (r r' s s' : ℝ) :
    m.blend (I.share x q r r') (I.share x q s s') =
      I.share x q (m.blend r s) (m.blend r' s') := by
  simp only [Initial.share, blend_add, blend_mul_right, blend_sub]

/-- Mixture of two trials at fixed tolerance. -/
def run : Run I ε where
  V := m.sys
  complete := inferInstance
  e := m.emb R.e T.e
  even := even m
  D := d m
  total := total m
  D_match h p := by
    rw [d_eq, d_eq, m.fst.app_map, m.snd.app_map, R.D_match h, T.D_match h]
  D_prod x y p q := by
    rw [d_eq, d_eq, d_eq, ← join_add, ← R.D_prod, ← T.D_prod]
    rfl
  mixed x y p p' q h hp hp' hq := by
    obtain ⟨l, r⟩ := split m x hp
    obtain ⟨l', r'⟩ := split m x hp'
    obtain ⟨hl, hr⟩ := (m.le_iff ..).mp h
    have k := m.join_mono (R.mixed x y hl l l' hq) (T.mixed x y hr r r' hq)
    rw [join_coe, blend_add, share, blend_add, blend_mul, blend_mul] at k
    rwa [d_blend m x l r, d_blend m x l' r', EReal.toReal_coe, EReal.toReal_coe, d_eq,
      fst_edge, snd_edge, m.rank, m.rank]
  variation x y z p p' q h hp hp' hq j := by
    obtain ⟨l, r⟩ := split m x hp
    obtain ⟨l', r'⟩ := split m x hp'
    obtain ⟨hl, hr⟩ := (m.le_iff ..).mp h
    have k := m.join_mono (R.variation x y z hl l l' hq (m.fst j))
      (T.variation x y z hr r r' hq (m.snd j))
    rw [join_add, join_coe, blend_add, blend_sub, share, share, blend_mul] at k
    rwa [d_eq, d_eq, m.distance, fst_edge, snd_edge, m.rank, m.rank]
  narrow := narrow m

end ArithmeticIntersections.Linearize.Run.Mix

namespace ArithmeticIntersections.Linearize.Run.Pulse

open Elim

variable {S : Symbols C} {I : Initial S W} {ε : ℝ} {T : Run I 0} {a : T.Pulse A}

theorem merge (s t : Slab) (h : s.b = t.a) (hs : 0 < a.mass s) (ht : 0 < a.mass t)
    (l : a.Ticket s ε) (r : a.Ticket t ε) : Nonempty (a.Ticket (s.concat t h) ε) := by
  have hp := add_pos hs ht
  let m : l.U.V.Mix r.U.V := {
    a := a.mass s / (a.mass s + a.mass t)
    b := a.mass t / (a.mass s + a.mass t)
    left := div_pos hs hp
    right := div_pos ht hp
    sum := by rw [← add_div, div_self hp.ne']
    mass_eq := fun X => (l.U.mass_eq X).trans (r.U.mass_eq X).symm }
  have mul (x y : ℝ) :
      a.mass (s.concat t h) * m.blend x y = a.mass s * x + a.mass t * y := by
    rw [a.mass_concat, WireSys.Mix.blend, mul_add, ← mul_assoc,
      ← mul_assoc _ m.b]
    dsimp [m]
    rw [mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne']
  refine ⟨{
    U := Mix.run m
    cut := fun z => m.pair (l.cut z) (r.cut z)
    mono := fun hz => m.pair_mono (l.mono hz) (r.mono hz)
    old := fun q => by rw [l.old, r.old]; rfl
    pre := fun f p => (m.le_iff ..).mpr ⟨l.pre f p, r.pre f p⟩
    cyl := fun Y p => m.pair_ext (l.cyl Y p) (r.cyl Y p)
    rank := ?_
    pay := ?_
  }⟩
  · intro B z
    change a.mass _ * rk (m.pair (l.cut z) (r.cut z)) = _
    rw [m.rank, m.fst_pair, m.snd_pair, mul, l.rank, r.rank, a.share_concat]
  · intro B y z hz
    obtain ⟨ol, pl⟩ := l.pay y z hz
    obtain ⟨or', pr⟩ := r.pay y z hz
    have e : (Mix.run m).D y (m.pair (l.cut z) (r.cut z)) =
        ↑(m.blend (l.U.D y (l.cut z)).toReal (r.U.D y (r.cut z)).toReal) :=
      Mix.d_blend m y (p := m.pair (l.cut z) (r.cut z)) ol or'
    rw [e, EReal.toReal_coe, mul, a.share_concat, Slab.diff_concat, mul_add, add_sub_add_comm]
    exact ⟨EReal.coe_ne_bot _, add_le_add pl pr⟩

/-- Tickets at arbitrarily small positive tolerance. -/
theorem Stable.covered_pos (h : a.Stable) (he : 0 < ε) (s : Slab) : a.Covered s ε :=
  a.covered_of_merge h.upper he merge s

end ArithmeticIntersections.Linearize.Run.Pulse
end OAI.NumberTheory.Langlands
