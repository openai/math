module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourAxle
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Cold.TourHum
import OAI.NumberTheory.Langlands.LatticeModifications.Step.Reverse

/-!
# Motor for sweeps

Run cold in reverse to get the expanding side: pre-compensate by
the inverse scalar turn. This finishes the rotor.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open Fr Matrix _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {n : ℕ} {E L ι : Type} [Fintype ι] [DecidableEq ι]
  {s : Shelf ι n E L} {X : Sheet p}
  {c : ℝ}

namespace Sheet

open AlgebraicGeometry.Langlands

lemma Analytic.mul {f g : X.Pt → Mer p n E} (h : X.Analytic f) (k : X.Analytic g) :
    X.Analytic fun z => f z * g z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨a * b, fun z => by simp [ha, hb]⟩

lemma constant (g : Mer p n E) : X.Analytic (fun _ => g) := by
  let f := algebraMap (K p) (Ban (K p) X.A)
  refine ⟨Gauge.map (MF.map p f (fun x => (norm_algebraMap' _ x).le)) g, fun z => ?_⟩
  ext w i j
  change X.eval z (MF.map p f _ ((g w).val i j)) = _
  unfold eval
  rw [← MF.map_comp]
  have e : (Ban.eval z).toRingHom.comp f = RingHom.id _ := RingHom.ext fun x => (Ban.eval z).commutes x
  simp only [e, MF.map_id]

lemma analytic_fixed {g : X.Pt → Mer p n E} (h : ∀ z w, g z = g w) : X.Analytic g := by
  rcases isEmpty_or_nonempty X.Pt with e | ⟨⟨w⟩⟩
  · exact ⟨1, isEmptyElim⟩
  · rw [funext (fun z => h z w)]
    exact constant _
end Sheet

namespace Post

def rev (x : Post p n E) : Post p n E :=
  ⟨x.step.rev, x.tag, x.dst, x.src, x.mer * x.step.diag x.tag.merZ⟩

variable {x y : Post p n E}

lemma Good.rev (h : x.Good c) : x.rev.Good c := by
  refine ⟨?_, h.renders.rev, ?_⟩
  · obtain ⟨a, ha, hb⟩ := h.modifies
    refine ⟨_, hb, ?_⟩
    simpa [Post.rev, Step.diag_rev] using ha
  · simpa [Post.rev] using h.clean.mul (Gauge.clean_diag x.step x.tag)

lemma Good.volt_rev (h : x.Good c) : x.rev.volt = -x.volt :=
  (h.renders.sound h.modifies).voltage_rev h.clean.balanced

lemma Link.rev (h : Link c x y) : Link c x.rev y.rev := by
  refine ⟨congrArg Step.rev h.step, h.tag, h.dst, h.src, ?_⟩
  simpa [Post.rev, ← h.step, ← h.tag] using h.twin.rev

lemma Lit.rev {x : X.Pt → Post p n E} (h : Lit X x) : Lit X fun z => (x z).rev where
  step z w := congrArg Step.rev (h.step z w)
  tag := h.tag
  mer := by
    simp only [Post.rev]
    exact h.mer.mul (Sheet.analytic_fixed (fun z w => by rw [h.step z w, h.tag z w]))
end Post

namespace Rotor

variable (s : Shelf ι n E L)

private def boost (l : L) (d : Step n E) (t : StringTag p) :=
  (Cold.turn s l d.rev t)⁻¹

private def startHot (a : Axle p n E L ι) (x : Hop p n E L) :=
  a.back true * boost s x.lane x.post.step x.post.tag

private def motor (p : Nat.Primes) : Rotor p n E L ι where
  turn l d t b :=
    if b then boost s l d t else Cold.turn s l d t
  ear a x b :=
    if b then Cold.ear s x.lane (x.after a.pos) (startHot s a x) x.post.rev
    else Cold.ear s x.lane a.pos (a.back false) x.post
  load d := Cold.size d.rev

variable {a : Axle p n E L ι} {x y : Hop p n E L}

private lemma tone (h : x.post.Good c) (hx : x.Ready a.pos) : (motor s p).Tone s c a x where
  fee
    | false => Cold.ear_fee s _ _ _ h
    | true => Cold.ear_fee s _ _ _ h.rev
  tail := Cold.ear_price s _ _ _ h
  head := (Cold.ear_price s _ _ _ h.rev).trans (by rw [h.volt_rev, neg_neg]; rfl)
  card := congrArg (Nat.cast (R := ℝ)) (Cold.card ..)
  cold := Cold.thread s _ _ _ h hx
  hot := by
    classical
    have j := Cold.thread s x.lane (x.after a.pos) (startHot s a x) h.rev
      (by simp [Hop.after, Post.rev])
    have u : Function.update (x.after a.pos) x.lane x.post.rev.dst = a.pos := by
      unfold Hop.Ready at hx
      simp [Hop.after, Post.rev, ← hx]
    have b : startHot s a x * Cold.turn s x.lane x.post.rev.step x.post.rev.tag =
        a.back true := by simp [startHot, boost, Post.rev]
    rw [u, b] at j
    exact j

lemma exists_sound (p : Nat.Primes) : ∃ R : Rotor p n E L ι, R.Sound s := by
  refine ⟨motor s p, tone s, ?_, ?_⟩
  · intro c a x y h _ k e r j b
    cases b
    · simpa [motor, e] using Cold.near s y.lane a.pos (a.back false) h k j
    · simpa [motor, e, Hop.after, startHot, j.dst, j.step, j.tag] using
        Cold.near s y.lane (y.after a.pos) (startHot s a y) h.rev k.rev j.rev
  · intro X c a x c0 h ha hx _ b
    cases b
    · simp only [motor, Bool.false_eq_true, ↓reduceIte]
      exact Cold.hum s c0 _ _ h hx (fun z w => congrFun (ha z w) false)
    · let y z := {(x z) with post := (x z).post.rev}
      have k : Hop.Lit X y := ⟨h.rate, h.lane, h.post.rev⟩
      simp only [motor, ↓reduceIte]
      exact Cold.hum s (x := y) c0 (fun z => (x z).after (a z).pos) (fun z => startHot s (a z) (x z)) k
        (fun z => (hx z).rev) (fun z w => by
          simp [startHot, ha z w, h.lane z w, h.post.step z w, h.post.tag z w])

end Rotor

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
