module

public import OAI.NumberTheory.RankCircuits.Freeze.Payphone
public import OAI.NumberTheory.RankCircuits.Freeze.Trim

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp MatTrop

set_option synthInstance.maxSize 4096

variable {g : Scale} {z : Archive} {s : Slot}

variable [PlaceAPI]
variable [Rails] [z.Ukulele] [z.RichHarp]

namespace Course
variable {l : Low s} {X : z.Z.Pt} {C : Course z} {t a b : ℝˢ}

theorem hides_of_trim (e : z.Exposed l X) {r} (h : z.StageRow r (t+a) X)
    (ht : |t| ≤ clockCap) {v : Gamma z.E} (m : ∀ k, Trim (QS 1300) t (v k))
    {d} (lim : Limits z.E d) (f : Harp.Fine z.E gS d)
    (mr : (QS 1300).Mod (hsqrt (plate z.E r a) / hsqrt d)) :
    Hides l X r v d :=
  ⟨e,lim,fun k => h.shelter (by trop only) ((m k).bass ht (by trop only)) f fun b i => by
    trop only [(m k).profile z.E r (by trop only) mr b,
      entry_le_hvnorm (profile z.E r (t+a) (v k) d b) i]⟩

theorem swing_low (e : z.Exposed l X) (ready : Ready z.E t C.gamma)
    (ht : |t| ≤ clockCap)
    (h : z.StageRow C.row (t+hlog (s.a / anchorFreq)) X) :
    (C.insert s (z.fChase s C.duet (z.onto l X))).Near (QS 1300)
      (inbound s (C.dropper s.a) (z.onto l X)) := by
  refine C.reprice (hides_of_trim e h ht (ready.trim ht) (C.limits_cheaper l.1)
    (by trop only [l]) ?_)
  rw [show plate z.E C.row (hlog (s.a / anchorFreq)) = C.cheaper s.a by
    have p : 0 < s.a / anchorFreq := by trop only [l]
    unfold cheaper left
    standardize with p; rw [Real.exp_log p]; rfl]
  trop only

theorem float (e : z.Exposed l X) (ready : Ready z.E t C.gamma)
    (ht : |t| ≤ clockCap) (ea : hexp a ≼ 1) (eb : hexp b ≼ 1)
    (h : z.StageRow C.row (t+a) X) (w : z.StageRow C.tail (t+b) X)
    {f} (det : |hdet (hm f)| = 1) (mild : Mild (QS 1300) f)
    {j} (small : SmallStep s j) :
    let x := z.poolMotion s (follow f) (z.onto l X)
    (C.insert s (z.lunge s C.duet j x)).Near (QS 1300)
      (inbound s (C.torch.returner j) (C.insert s x)) := by
  have m (k) : Trim (QS 1300) t (pull (follow f) C.gamma k) := by
    rw [pull_apply]
    exact (ready.trim ht k).follow det mild (by trop only)
  refine C.traverse _ (hides_of_trim e h ht m C.limits_left (by trop only) ?_)
    (hides_of_trim e w ht m C.limits_right (by trop only) ?_) small
  · rw [show plate z.E C.row a = C.left * hexp a by unfold left; standardize; rfl]
    trop only [ea]
  · rw [show plate z.E C.tail b = C.right * hexp b by unfold right; standardize; rfl]
    trop only [eb]

end OAI.NumberTheory.RankCircuits.Igneous.Freeze.Course
