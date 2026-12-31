module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.Till
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Ticket
public import OAI.NumberTheory.Langlands.ScoreCAT
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Grid.CogridCriterion
import OAI.NumberTheory.Langlands.ScoreComplete

/-!
# Glass grid for a half-flat
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure


open MeasureTheory Annuli

/-- Parameter half-space. -/
@[ext] structure Oct where
  p : ℝ
  r : ℝ
  y : ℝ
  pos : 0 ≤ y

namespace Oct

instance : Zero Oct := ⟨⟨0,0,0, le_rfl⟩⟩
instance : Add Oct :=
  ⟨fun a b => ⟨a.p+b.p, a.r+b.r, a.y+b.y, add_nonneg a.pos b.pos⟩⟩

def mul (a : Oct) (t : ℝ) : Oct :=
  ⟨(t ⊔ 0)*a.p, (t ⊔ 0)*a.r, (t ⊔ 0)*a.y, mul_nonneg le_sup_right a.pos⟩

lemma mul_zero (a : Oct) : a.mul 0 = 0 := by
  simp [mul]; rfl

lemma mul_one (a : Oct) : a.mul 1 = a := by simp [mul]

def Δ (g : Gram) (a b : Oct) := g.eval (a.p-b.p) (a.r-b.r) (a.y-b.y)

lemma Δ_mul (g : Gram) (a b : Oct) {t : ℝ} (ht : 0 ≤ t) :
    Δ g (a.mul t) (b.mul t) = t^2 * Δ g a b := by
  simp only [Δ, mul, sup_eq_left.mpr ht, Gram.eval]
  ring



def norm (g : Gram) (a : Oct) := g.eval a.p a.r a.y

lemma Δ_zero (g : Gram) (a : Oct) : Δ g a 0 = norm g a := by
  show g.eval (a.p-0) (a.r-0) (a.y-0) = g.eval ..
  simp

lemma Δ_two (g : Gram) (a : Oct) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    Δ g (a.mul s) (a.mul t) = (s-t)^2 * norm g a := by
  simp only [Δ, norm, mul, sup_eq_left.mpr ht, sup_eq_left.mpr hs, Gram.eval]
  ring

def dot (g : Gram) (a b : Oct) :=
  a.p*(g.pp*b.p + g.pr*b.r + g.py*b.y) +
  a.r*(g.rr*b.r + g.pr*b.p + g.ry*b.y) +
  a.y*(g.yy*b.y + g.py*b.p + g.ry*b.r)

/-- A half-flat. -/
structure IsPlane {X : Type*} [MetricSpace X] [Zero X] (g : Gram) (F : Oct → X) :
    Prop where
  zero : F 0 = 0
  metric a b : dist (F a) (F b) ^ 2 = Δ g a b


section
variable {X : Type*} [MetricSpace X] [Zero X]

private lemma same {x y : X}
    (h : pairing x x + pairing y y ≤ 2*pairing x y) : x = y := by
  rw [pairing_self, pairing_self, pairing] at h
  rw [← dist_eq_zero]
  nlinarith only [h, sq_nonneg (dist x y)]

/-- Additive pairing is enough to force additivity on the nose. -/
lemma coneAdd_flat [CAT0Cone X] {A : Type*} [Add A] {F : A → X}
    (hp : ∀ x y z, pairing (F (x+y)) (F z) = pairing (F x) (F z) + pairing (F y) (F z))
    (a b : A) :
    F (a+b) = coneAdd (F a) (F b) := by
  symm
  apply same
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pairing_coneAdd_ge ..) zero_le_two)
  rw [pairing_coneAdd_self, hp, pairing_comm (F a) (F (a+b)), hp,
    pairing_comm (F b) (F (a+b)), hp, pairing_comm (F b) (F a)]
  exact le_of_eq (by ring)

namespace IsPlane

variable {g : Gram} {F : Oct → X} (h : IsPlane g F)
include h

lemma norm_sq (a : Oct) : dist (F a) 0 ^ 2 = norm g a := by
  rw [← h.zero, h.metric, Δ_zero]

lemma pair (a b : Oct) : pairing (F a) (F b) = dot g a b := by
  rw [pairing, h.metric, h.norm_sq, h.norm_sq]
  simp only [norm, Δ, Gram.eval, dot]; ring

lemma pair_add (a b c : Oct) :
    pairing (F (a+b)) (F c) = pairing (F a) (F c) + pairing (F b) (F c) := by
  rw [h.pair, h.pair, h.pair, dot, dot, dot,
    show (a+b).p = a.p + b.p from rfl,
    show (a+b).r = a.r + b.r from rfl,
    show (a+b).y = a.y + b.y from rfl]
  simp only [add_mul]
  abel

lemma mul_dilate [CAT0Cone X] (a : Oct) {t : ℝ} (ht : 0 ≤ t) :
    F (a.mul t) = dilate t (F a) := by
  have q (b) : pairing (F (a.mul t)) (F b) = t * pairing (F a) (F b) := by
    simp only [h.pair, dot, mul, sup_eq_left.mpr ht]
    ring
  apply same
  rw [q, pairing_comm (F a), q, pairing_dilate _ _ ht, pairing_dilate_right _ _ ht,
    pairing_dilate_right _ _ ht, q]
  exact le_of_eq (by ring)

end IsPlane
end

set_option backward.isDefEq.respectTransparency.types false in
inductive Axis where
| P | MP | R | MR | Y
deriving DecidableEq, Fintype

namespace Axis

def v : Axis → Oct
 | P => ⟨1,0,0,le_rfl⟩
 | MP => ⟨-1,0,0,le_rfl⟩
 | R => ⟨0,1,0,le_rfl⟩
 | MR => ⟨0,-1,0,le_rfl⟩
 | Y => ⟨0,0,1,zero_le_one⟩

def coord : Axis → Glass → ℝ
 | P => Glass.p
 | MP => fun s => -s.p
 | R => Glass.r
 | MR => fun s => -s.r
 | Y => Glass.y

def embed : Glass ↪o (Axis → ℝ) :=
  OrderEmbedding.ofMapLEIff (fun s i => i.coord s) (by
    intro s t
    constructor
    · intro h
      exact ⟨(h P).antisymm (neg_le_neg_iff.mp (h MP)),
        (h R).antisymm (neg_le_neg_iff.mp (h MR)), h Y⟩
    · rintro ⟨hp,hr,hy⟩ (_|_|_|_|_)
      exact hp.le
      exact neg_le_neg hp.ge
      exact hr.le
      exact neg_le_neg hr.ge
      exact hy)

lemma meas : Measurable embed :=
  measurable_pi_iff.mpr (by
    rintro (_|_|_|_|_)
    exact Glass.mp
    exact Glass.mp.neg
    exact Glass.mr
    exact Glass.mr.neg
    exact Glass.my)

lemma mem {x : Axis → ℝ} (hp : x P + x MP = 0) (hr : x R + x MR = 0) :
    x ∈ Set.range embed := by
  refine ⟨(x P, x R, x Y), ?_⟩
  funext i
  cases i
  · rfl
  · exact show -x P = x MP by linarith
  · rfl
  · exact show -x R = x MR by linarith
  · rfl

lemma pm : P.v + MP.v = 0 := by
  show mk (1 + -1) (0+0) (0+0) _ = mk 0 0 0 _
  simp

lemma rm : R.v + MR.v = 0 := by
  show mk (0+0) (1 + -1) (0+0) _ = mk 0 0 0 _
  simp

end Axis
open Axis

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

def Lights (F : Oct → Score2 L) (G : Grid Glass L) : Prop :=
  ∀ i : Axis, G.Realizes (F i.v).toScore i.coord

namespace IsPlane
variable {g : Gram} {F : Oct → Score2 L} (h : IsPlane g F)
include h

lemma add (a b : Oct) : F (a+b) = F a + F b := by
  rw [coneAdd_flat h.pair_add, Score2.coneAdd_eq]

/-- Joint grid, with both signs available on P and R. -/
theorem lights : ∃ G, Lights F G := by
  obtain ⟨G,hg⟩ := Grid.Cogrid.of_flat F h.add h.pair_add v
  have k (i j : Axis) (e : i.v + j.v = 0) :
      ∀ᵐ x ∂G.law, x i + x j = 0 := by
    refine (((hg i).add (hg j)).eq_iff G.realizes_zero).mp ?_
    rw [← Score2.toScore_add, ← h.add, e, h.zero, Score2.toScore_zero]
  obtain ⟨H,rfl⟩ := G.exists_pullback embed meas (by
    filter_upwards [k _ _ pm, k _ _ rm] using fun _ => mem)
  exact ⟨H, fun i => (Grid.realizes_map_iff embed meas embed.monotone
    (measurable_pi_apply i) (fun _ _ e => e i)).mp (hg i)⟩

end IsPlane

lemma norm_P (g : Gram) : norm g P.v = g.pp := by simp [norm, v, Gram.eval]
lemma norm_R (g : Gram) : norm g R.v = g.rr := by simp [norm, v, Gram.eval]
lemma norm_Y (g : Gram) : norm g Y.v = g.yy := by simp [norm, v, Gram.eval]

namespace Lights

variable {g : Gram} {F : Oct → Score2 L} {G : Grid Glass L}
  (hg : Lights F G) (h : IsPlane g F)
include hg h

lemma close (hr : rk (⊤ : L) = 1) {C η : ℝ} (hη : 0 ≤ η)
    (hc : g.pp ≤ C) (he : g.eval 1 1 (-1) ≤ η ^ 2) :
    Baseline.Close C η G.law := by
  have s : G.Realizes (F (P.v+R.v)).toScore (fun t => t.p+t.r) := by
    rw [h.add, Score2.toScore_add]; exact (hg P).add (hg R)
  refine ⟨(hg P).l2_iff.mp (F _).l2, ?_, ?_, ?_⟩
  · exact ((s.l1_iff.mp (F _).l2.l1).sub ((hg Y).l1_iff.mp (F _).l2.l1)).abs
  · simp_rw [sq]
    show ∫ t, P.coord t * P.coord t ∂G.law ≤ C
    rw [← (hg P).pair (hg P), ← Score2.pairing_eq, pairing_self, h.norm_sq, norm_P]
    exact hc

  · refine (s.d1 (hg Y)).symm.trans_le ((Score.d1_le_sqrt_mul_d2 (F _).l2 (F _).l2).trans ?_)
    rw [hr, Real.sqrt_one, one_mul, ← Score2.dist_eq, ← sq_le_sq₀ dist_nonneg hη, h.metric]
    show g.eval ((1+0)-0) ((0+1)-0) ((0+0)-1) ≤ _
    simpa using he

end Lights

end Oct
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure
