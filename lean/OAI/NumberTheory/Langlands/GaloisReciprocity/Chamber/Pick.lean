module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.VoiceOps
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Tag
public import OAI.NumberTheory.Langlands.Biscore.Biscore
import OAI.NumberTheory.Langlands.Biscore.BiscorePair

/-!
# Physical and velocity readouts
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]

/-- A pane-wise port; provides a family of physical endpoints. -/
structure Rig.Pick (b : Rig U R ι) where
  α : I → Alphabet
  port (i : I) (s : (b i).Pane) : Port (α i) (b i).Label

variable {b : Rig U R ι}

namespace Rig.Pick

def tag (p : b.Pick) (t : ℝ) : b.End :=
  fun i s => (b i).T.tag (p.port i s) t

def move (p : b.Pick) (g : b.Auto) : b.Pick :=
  ⟨p.α, fun i s => (p.port i s).trans ((b i).substGate (g i)).port⟩

lemma tag_move (p : b.Pick) (g : b.Auto) (t) :
    (p.move g).tag t = b.move g (p.tag t) :=
  funext fun i => funext fun _ => ((b i).T.run_tag ..).symm

def mass (p : b.Pick) (i) := (b i).T.mass (p.α i)

def Rate (p : b.Pick) (v : ℝ) := Tendsto p.mass U.f (𝓝 v)

variable {p q : b.Pick} {v : ℝ}

lemma Rate.gauss (h : p.Rate v) (t) : b.Gauss (p.tag t) (t^2 * v) :=
  gauss_of (h.const_mul _) (fun i => mul_nonneg (sq_nonneg _) ((b i).T.mass_nonneg _))
    (fun i _ => (b i).T.hum_tag ..)

lemma Rate.move (h : p.Rate v) (g : b.Auto) : (p.move g).Rate v := h

def Same (p : b.Pick) (i s x y) := (p.port i s).get x = (p.port i s).get y
def Orbit (p : b.Pick) (i s x y) := (p.port i s).put x ((p.port i s).get y) = y

lemma hot (h : ∀ i s x y, p.Same i s x y ↔ q.Same i s x y) :
    p.tag 1 = q.tag 1 :=
  funext fun i => funext fun s => (b i).T.tag_fibers _ _ zero_le_one (h i s)

lemma cold (h : ∀ i s x y, p.Orbit i s x y ↔ q.Orbit i s x y) :
    p.tag (-1) = q.tag (-1) :=
  funext fun i => funext fun s => (b i).T.tag_orbits _ _ (by norm_num) (h i s)

lemma scale_tag (p : b.Pick) {c : ℝ} (hc : 0 ≤ c) (t) :
    (fun i s => (p.tag t i s).scale c) = p.tag (c*t) :=
  funext fun i => funext fun _ => (b i).T.scale_tag _ _ hc

end Rig.Pick

namespace Voice

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] (V : Voice b L)

/-- Readout at temperature t. -/
abbrev read (p : b.Pick) (t : ℝ) : Score L := (V.out (p.tag t)).toScore

structure Sworn (p : b.Pick) (v : ℝ) : Prop where
  rate : p.Rate v
  ok_hot : V.ok (p.tag 1)
  ok_cold : V.ok (p.tag (-1))
  opp : V.read p 1 + V.read p (-1) = 0

namespace Sworn
variable {V} {p : b.Pick} {v : ℝ} (h : V.Sworn p v)

/-- Measurement. -/
def key : Biscore L := ⟨V.read p 1, V.read p (-1), h.opp⟩

include h

@[simp] lemma pos : h.key.pos = V.read p 1 := rfl
@[simp] lemma neg : h.key.neg = V.read p (-1) := rfl

lemma hot : V.Sings (p.tag 1) v :=
  ⟨h.ok_hot, by simpa using h.rate.gauss 1⟩

lemma cold : V.Sings (p.tag (-1)) v :=
  ⟨h.ok_cold, by simpa using h.rate.gauss (-1)⟩

lemma sings (t) : V.Sings (p.tag t) (t^2 * v) := by
  rcases le_total 0 t with ht|ht
  · simpa only [p.scale_tag ht, mul_one] using h.hot.scale ht
  · simpa only [p.scale_tag (neg_nonneg.mpr ht), neg_mul_neg, mul_one, even_two.neg_pow]
      using h.cold.scale (neg_nonneg.mpr ht)

lemma scale {c} (hc : 0 ≤ c) (t) :
    (V.read p t).scale c = V.read p (c*t) := by
  have e := V.out_scale (h.sings t).ok (h.sings t).gauss hc
  rw [p.scale_tag hc] at e
  exact congrArg Score2.toScore e.symm

lemma act (g : b.Auto) (t) : (V.act g).mapScore (V.read p t) = V.read (p.move g) t := by
  rw [(h.sings t).act, ← Rig.Pick.tag_move]

lemma move (g : b.Auto) : V.Sworn (p.move g) v where
  rate := h.rate.move g
  ok_hot := p.tag_move g 1 ▸ V.ok_move g h.ok_hot
  ok_cold := p.tag_move g (-1) ▸ V.ok_move g h.ok_cold
  opp := by rw [← h.act, ← h.act, ← RankHom.mapScore_add, h.opp, RankHom.mapScore_zero]

lemma congr {q : b.Pick} (hq : q.Rate v)
    (e : q.tag 1 = p.tag 1) (f : q.tag (-1) = p.tag (-1)) :
    V.Sworn q v :=
  ⟨hq, e ▸ h.ok_hot, f ▸ h.ok_cold, by unfold read; rw [e, f]; exact h.opp⟩

variable {F : b.End} {w c : ℝ}

lemma opp' : V.out (p.tag 1) + V.out (p.tag (-1)) = 0 :=
  Score2.ext (congrArg Score.ge h.opp)

lemma respects (k : V.Sings F w)
    (a : b.PairLower (p.tag 1) F c)
    (d : b.PairLower (p.tag (-1)) F (-c)) :
    h.key.Respects (V.out F) := by
  refine (Biscore.respects_iff_pair (P:=h.key)
    (V.out (p.tag 1)).l2 (V.out (p.tag (-1))).l2 (V.out F).l2).mpr ?_
  obtain ⟨e,f⟩ := h.hot.sandwich h.cold k h.opp' a d
  exact (congrArg₂ (· + ·) e f).trans (add_neg_cancel _)

lemma pair (k : V.Sings F w)
    (a : b.PairLower (p.tag 1) F c)
    (d : b.PairLower (p.tag (-1)) F (-c)) (t) :
    (V.read p t).pair (V.out F) = t*c := by
  obtain ⟨e,f⟩ := h.hot.sandwich h.cold k h.opp' a d
  rcases le_total 0 t with ht|ht
  · rw [← mul_one t, ← h.scale ht, Score.scale_pair _ _ ht, e, mul_one]
  · have h' := neg_nonneg.mpr ht
    rw [show t = -t * -1 by ring, ← h.scale h', Score.scale_pair _ _ h', f]
    ring

/-- Velocity along the whole chord, with covariance c. -/
structure Chord (F : b.End) (w c : ℝ) : Prop where
  respects : h.key.Respects (V.out F)
  sings (t : ℝ) : V.Sings (p.tag t + F) (t^2 * v + w + 2*(t*c))
  out (t : ℝ) : (V.out (p.tag t + F)).toScore = V.read p t + (V.out F).toScore

lemma chord (k : V.Sings F w)
    (hs : ∀ t, b.Gauss (p.tag t + F) (t^2 * v + w + 2*(t*c))) :
    h.Chord F w c := by
  have low (t) := Rig.pairLower_of_add (h.rate.gauss t) k.gauss (hs t)
  have a := low 1; rw [one_mul] at a
  have d := low (-1); rw [neg_one_mul] at d
  have sum (t) := (h.sings t).add k (h.pair k a d t) (hs t)
  exact ⟨h.respects k a d, fun t => (sum t).1,
    fun t => congrArg Score2.toScore (sum t).2⟩

end Sworn
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
