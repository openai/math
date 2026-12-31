module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Pick
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid

/-!
# Pick velocity rules
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

open Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Finite ι]
  {b : Rig U R ι}

lemma Rig.comm (X Y : b.End) : X + Y = Y + X :=
  funext fun i => funext fun s => Score2.ext
    (congrArg Score.ge (add_comm (X i s).toScore (Y i s).toScore))

namespace Rig.Pick

def Apart (p q : b.Pick) : Prop := ∀ i s, (p.port i s).Apart (q.port i s)
def Off (p q : b.Pick) : Prop := ∀ i s, (p.port i s).Off (q.port i s)
def Sub (q p : b.Pick) : Prop := ∀ i s, ∃ u, q.port i s = Port.trans u (p.port i s)

variable {p q r : b.Pick}

lemma Apart.symm (h : p.Apart q) : q.Apart p := fun i s => (h i s).symm
lemma Apart.off (h : p.Apart q) : p.Off q := fun i s => (h i s).off

def Apart.sum (h : p.Apart q) : b.Pick :=
  ⟨_, fun i s => (h i s).pair⟩

lemma Apart.tag_sum (h : p.Apart q) (t) : h.sum.tag t = p.tag t + q.tag t :=
  funext fun i => funext fun s => (b i).T.tag_pair (h i s) _

lemma Apart.rate_sum {v w} (h : p.Apart q) (hp : p.Rate v) (hq : q.Rate w) :
    h.sum.Rate (v+w) := by
  have e : h.sum.mass = fun i => p.mass i + q.mass i :=
    funext fun i => (b i).T.mass_prod ..
  unfold Rate
  rw [e]
  exact hp.add hq

lemma Off.refresh (h : p.Off q) :
    ∃ r : b.Pick, r.Apart q ∧ r.tag 1 = p.tag 1 ∧
      (∀ i s x y, r.Same i s x y ↔ p.Same i s x y) := by
  choose u e a using fun i s => (h i s).remake
  let r : b.Pick := ⟨_, u⟩
  have f : ∀ i s x y, r.Same i s x y ↔ p.Same i s x y := by
    intro i s x y
    simp only [Same, r, e]
  exact ⟨r, a, hot f, f⟩

lemma Off.joint (h : p.Off q)
    (e : ∀ i s x y, r.Same i s x y ↔ p.Same i s x y ∧ q.Same i s x y) :
    p.tag 1 + q.tag 1 = r.tag 1 :=
  funext fun i => funext fun s => (b i).T.tag_joint (h i s) _ zero_le_one (e i s)

lemma Apart.same (h : p.Apart q) (i s x y) :
    h.sum.Same i s x y ↔ p.Same i s x y ∧ q.Same i s x y :=
  Prod.ext_iff

end Rig.Pick

namespace Voice.Sworn

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable {p q : b.Pick} {v w : ℝ} (h : V.Sworn p v) (k : V.Sworn q w)
include h k

lemma chord_apart (a : p.Apart q) (s) :
    h.Chord (q.tag s) (s^2 * w) 0 := by
  apply h.chord (k.sings s)
  intro t
  simp only [mul_zero, add_zero]
  refine Rig.gauss_of_panes ((h.rate.const_mul _).add (k.rate.const_mul _)) V.panes ?_
  exact .of_forall fun i j => (b i).T.hum_tag_apart (a i j) t s

lemma comm (a : p.Apart q) : h.key.Comm k.key :=
  ⟨(h.chord_apart k a 1).respects, (h.chord_apart k a (-1)).respects⟩

lemma read_sum (a : p.Apart q) (t) :
    V.read a.sum t = V.read p t + V.read q t := by
  unfold read; rw [a.tag_sum]
  exact (h.chord_apart k a t).out t

lemma sum (a : p.Apart q) : V.Sworn a.sum (v+w) where
  rate := a.rate_sum h.rate k.rate
  ok_hot := by rw [a.tag_sum]; exact ((h.chord_apart k a 1).sings _).ok
  ok_cold := by rw [a.tag_sum]; exact ((h.chord_apart k a (-1)).sings _).ok
  opp := by rw [h.read_sum k, h.read_sum k]; exact (h.comm k a).add.opp

lemma chord_sub (a : q.Sub p) (s) :
    h.Chord (q.tag s) (s^2 * w) (s*w) := by
  apply h.chord (k.sings s)
  intro t
  rw [← mul_assoc t]
  refine Rig.gauss_of_panes (((h.rate.const_mul _).add (k.rate.const_mul _)).add
    ((k.rate.const_mul _).const_mul _)) V.panes (.of_forall fun i j => ?_)
  obtain ⟨u,e⟩ := a i j
  simp only [Pi.add_apply, Rig.Pick.tag, e]
  exact (b i).T.hum_tag_trans ..

lemma comm_sub (a : q.Sub p) : h.key.Comm k.key :=
  ⟨(h.chord_sub k a 1).respects, (h.chord_sub k a (-1)).respects⟩

lemma chord_off (a : q.Off p) : h.Chord (q.tag 1) w 0 := by
  simpa only [one_pow, one_mul] using show h.Chord (q.tag 1) (1^2 * w) 0 from by
    apply h.chord (k.sings 1)
    intro t
    simp only [mul_zero, add_zero]
    rw [Rig.comm, add_comm (_ * v)]
    refine Rig.gauss_of_panes ((k.rate.const_mul _).add (h.rate.const_mul _)) V.panes ?_
    exact .of_forall fun i j => (b i).T.hum_tag_off (a i j) zero_le_one t

lemma respects_off (a : q.Off p) : h.key.Respects (V.read q 1) :=
  (h.chord_off k a).respects

lemma off_add (a : q.Off p) :
    (V.out (q.tag 1 + p.tag 1)).toScore = V.read q 1 + V.read p 1 := by
  rw [Rig.comm, (h.chord_off k a).out]
  exact add_comm ..

lemma joint {r : b.Pick} (a : q.Off p)
    (e : ∀ i s x y, r.Same i s x y ↔ q.Same i s x y ∧ p.Same i s x y) :
    V.read r 1 = V.read q 1 + V.read p 1 := by
  rw [← h.off_add k a, a.joint e]

lemma joint_eq {r s : b.Pick} {u z} (hr : V.Sworn r u) (hs : V.Sworn s z)
    (a : q.Off p) (c : s.Off r)
    (e : ∀ i j x y, q.Same i j x y ∧ p.Same i j x y ↔ s.Same i j x y ∧ r.Same i j x y) :
    V.read q 1 + V.read p 1 = V.read s 1 + V.read r 1 := by
  obtain ⟨t,d,_,ht⟩ := a.refresh
  have ed : ∀ i j x y, d.sum.Same i j x y ↔ q.Same i j x y ∧ p.Same i j x y := by
    intros; rw [d.same, ht]
  rw [← h.joint k a ed]
  exact hr.joint hs c (fun _ _ _ _ => (ed ..).trans (e ..))

end Voice.Sworn

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
