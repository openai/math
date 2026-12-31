module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Counters
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Turns.Cascade
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Slots

/-!
# First counter: trip by a plain line

Cancel the X component of each terminal graph by one trip,
replacing it with substituted Z. Arbitrary layouts use the
same pair of trip directions, thanks to the static axiom.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board

open Langlands

open Langlands.PageMatrix

section

variable {R S : Type*} [NonUnitalRing R] [MetricSpace S] [Zero S] [CAT0Cone S]
  (P : SplitBook R S)
  {x m : R}

/-- A graph over x. -/
structure Chart (x m : R) : Prop where
  mx : m * x = m
  xm : x * m = x

namespace Chart

lemma idem (g : Chart x m) : IsIdempotentElem m := by
  unfold IsIdempotentElem
  calc
    _ = m * x * m := by rw [g.mx]
    _ = m := by rw [mul_assoc, g.xm, g.mx]

lemma base (g : Chart x m) : IsIdempotentElem x :=
  (show Chart m x from ⟨g.xm, g.mx⟩).idem

lemma opp (g : Chart x m) : ConeOpposite (P.pos m) (P.neg x) :=
  Turns.opp P g.mx g.xm

lemma par_pos (g : Chart x m) {a} (ha : IsIdempotentElem a) (h : x * a = 0) :
    ConeParallel (P.pos m) (P.neg x) (P.pos a) :=
  (P.pos_transverse_of g.idem.vreg g.base.vreg (g.opp _) ha.vreg h).parallel

lemma par_neg (g : Chart x m) {a} (ha : IsIdempotentElem a) (h : a * m = 0) :
    ConeParallel (P.pos m) (P.neg x) (P.neg a) :=
  (P.neg_transverse_of g.idem.vreg g.base.vreg (g.opp _) ha.vreg h).parallel

lemma arrow {u a b} (g : Chart x m) (ga : Chart u a) (gb : Chart u b)
    (xb : x * b = 0) (um : u * m = 0)
    (diff : m * a = a - b) :
    Arrow (P.pos m) (P.neg x) (P.pos a) (P.pos b) where
  par := g.par_pos _ gb.idem xb
  radius := by rw [(ga.opp _).radius_eq, (gb.opp _).radius_eq]
  eq := by
    have mb : m * b = 0 := by rw [← g.mx, mul_assoc, xb, mul_zero]
    have bm : b * m = 0 := by rw [← gb.mx, mul_assoc, um, mul_zero]
    have ab : a * b = a := calc
      _ = a * u * b := by rw [ga.mx]
      _ = _ := by rw [mul_assoc, gb.xm, ga.mx]
    simpa using Turns.tilt P (r := a - b) g.idem gb.idem mb bm
      (by rw [sub_mul, ab, gb.idem.eq]) (by rw [mul_sub, diff, mb, sub_zero])

end Chart
end

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]
  {B : Blocks p} {t : Run} {J : ℕ} {ρ : Reel}
  (D : Board A B t J ρ)

def xbox : B.Sq J D.R := paste (B.ix J) (B.ix J) 1

def detour (Θ : ℕ → Matrix B.X (Fin J) A) :=
  D.xbox - paste (B.iz J) (B.ix J) (D.col (fun n _ => Θ n))

variable (Θ : ℕ → Matrix B.X (Fin J) A)

lemma chart : Chart D.xbox (D.detour Θ) := by
  constructor <;> simp [detour, xbox, sub_mul, mul_sub, Apart.paste_mul]

lemma xbox_mem (i j) : D.xbox i j ∈ D.plain :=
  paste_mem _ _ _ (fun a b => by rw [Matrix.one_apply]; split <;> simp) ..

lemma detour_mem (s : D.Sound) (i j) : D.detour Θ i j ∈ D.plain :=
  D.plain.sub_mem (D.xbox_mem ..) (paste_mem _ _ _ (fun _ _ => s.eval_mem _) ..)

lemma detour_par (s : D.Sound) (l a) :
    ConeParallel ((D.read l).pos (D.detour Θ)) ((D.read l).neg D.xbox) (D.staticRay l a) := by
  have g := D.chart Θ
  cases a with
  | suffix =>
    apply g.par_pos _ s.topOp_idem
    simp [topOp, yTail, pad_paste, xbox, mul_add, Apart.paste_mul]
  | negPad =>
    apply g.par_neg _ D.pad_idem
    simp [pad_paste, detour, xbox, mul_sub, Apart.paste_mul]
  | negY =>
    apply g.par_neg _ s.yHead_idem
    simp [yHead, detour, xbox, mul_sub, Apart.paste_mul]
  | lift d =>
    apply g.par_pos _ (s.spanOp_idem d)
    simp [spanOp, xbox, Apart.paste_mul]

lemma detour_arrow (l Q R) :
    Arrow ((D.read l).pos (D.detour Θ)) ((D.read l).neg D.xbox)
      (D.cap l (B.ix J) Q R) (D.cap l (B.iz J) Q (fun n m => R n m * Θ n)) := by
  simp only [cap, block_eq, pad_paste]
  rw [D.col_mul R (fun n _ => Θ n)]
  apply (D.chart Θ).arrow (u := D.pad)
  · constructor <;> simp [pad_paste, mul_add, add_mul, Apart.paste_mul]
  · constructor <;> simp [pad_paste, mul_add, add_mul, Apart.paste_mul]
  · simp [xbox, mul_add, Apart.paste_mul]
  · simp [pad_paste, detour, xbox, mul_sub, Apart.paste_mul]
  · rw [add_sub_add_left_eq_sub]
    simp [detour, xbox, sub_mul, mul_add, Apart.paste_mul]

public theorem trip (s : D.Sound) :
    ∃ u v, ConeOpposite u v ∧
      (∀ l a, ConeParallel u v (D.staticRay l a)) ∧
      ∀ l Q R, Arrow u v (D.cap l (B.ix J) Q R)
        (D.cap l (B.iz J) Q (fun n m => R n m * Θ n)) := by
  obtain ⟨l⟩ := ρ.existsLayout
  have g := D.chart Θ
  have px (l') := (s.static l l' _ g.idem.vreg (D.detour_mem Θ s)).1
  have nx (l') := (s.static l l' _ g.base.vreg D.xbox_mem).2
  refine ⟨_, _, g.opp (D.read l), fun l' a => ?_, fun l' Q R => ?_⟩
  · rw [px l', nx l']
    exact D.detour_par Θ s l' a
  · rw [px l', nx l']
    exact D.detour_arrow Θ l' Q R

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Board
