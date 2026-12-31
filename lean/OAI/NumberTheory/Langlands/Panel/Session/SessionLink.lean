module

public import OAI.NumberTheory.Langlands.Panel.Session.SessionBoard
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic

/-! Tracking through linked layouts. -/

@[expose] public section
noncomputable section
open Filter Topology
namespace OAI.NumberTheory.Langlands.Panel.Session
open CutSeq

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type}
variable (S : Session U Ω)
variable {ι κ : τ → Type} [∀ i, Finite (ι i)] [∀ i, Finite (κ i)]
variable {Y : ∀ i, S.C i}

structure Follows (hY : S.Suitable Y) (r : Ray S.cuts (S.focus Y hY).cuts)
    (L : S.Layouts ι) (M : (S.focus Y hY).Layouts κ) (f : ∀ i, ι i → κ i) : Prop where
  sound : r.Sound
  source : S.Clean L
  target : (S.focus Y hY).Clean M
  links (ε : ℝ) (hp : 0 < ε) :
    ∀ᶠ i in U.f, (S.P i).Link (L i) (M i) (f i) (r.atIndex i) ε

variable {S} {hY : S.Suitable Y}

attribute [local instance] CutSeq.latMetric

namespace Follows

variable {r : Ray S.cuts (S.focus Y hY).cuts} {L : S.Layouts ι} {M : (S.focus Y hY).Layouts κ}
  {f : ∀ i, ι i → κ i}
  (h : S.Follows hY r L M f)

include h

private theorem lift {ε : ℝ} (hp : 0 < ε) (a : S.Board L) :
    let T := S.focus Y hY
    ∃ b : T.Board M, (S.steady L a → T.steady M b) ∧
      dist (r.cut (S.packed L a)) (T.packed M b) ≤ ε ∧
      ∀ e : ∀ i, κ i → Equiv.Perm (Ω i),
        dist (r.cut (S.packed L (S.twist L (fun i => e i ∘ f i) a)))
          (T.packed M (T.twist M e b)) ≤ ε := by
  classical
  intro T
  let good i := (S.P i).Link (L i) (M i) (f i) (r.atIndex i) ε
  have hg : ∀ᶠ i in U.f, good i := h.links ε hp
  let b : T.Board M := fun i => if hi : good i then hi.choose (a i) else ⊥
  refine ⟨b, ?_, ?_, ?_⟩
  · intro ha i
    dsimp [b]
    split
    · rename_i hi; exact hi.choose_spec.steady (ha i)
    · exact Split.stable_bot _
  · rw [packed,h.sound.cut_lim]
    apply T.cuts.rdist_lim_le
    filter_upwards [hg] with i hi
    have hb : b i = hi.choose (a i) := dite_eq_left hi
    rw [hb]
    exact hi.choose_spec.stamp _
  · intro e
    rw [packed, h.sound.cut_lim]
    apply T.cuts.rdist_lim_le
    filter_upwards [hg] with i hi
    have hb : T.twist M e b i = hi.choose ((S.P i).twist (L i) (e i ∘ f i) (a i)) := by
      rw [hi.choose_spec.twist]
      exact congrArg _ (dite_eq_left hi)
    rw [hb]
    exact hi.choose_spec.stamp _

theorem split {x} (hx : S.SplitScore L x) :
    (S.focus Y hY).SplitScore M (r x) := by
  let T := S.focus Y hY
  intro t
  rw [h.sound.ge]
  refine splitCuts_induction (p := fun a => r.cut a ∈ T.splitCuts M)
    (isClosed_splitCuts.preimage h.sound.continuous_cut) ?_ (hx t)
  intro a ha
  apply Metric.mem_closure_iff.mpr
  intro ε hp
  obtain ⟨b,hb,hd,-⟩ := h.lift (half_pos hp) a
  exact ⟨T.packed M b,⟨b,hb ha,rfl⟩,hd.trans_lt (half_lt_self hp)⟩

theorem turn (e : ∀ i, κ i → Equiv.Perm (Ω i)) (x) :
    r (S.turn L (fun i => e i ∘ f i) x) = (S.focus Y hY).turn M e (r x) := by
  ext t
  rw [h.sound.ge,(h.source.rigid_turn _).ge,(h.target.rigid_turn _).ge,h.sound.ge]
  generalize x.ge t = z
  obtain ⟨a,rfl⟩ := h.source.surj z
  rw [h.source.turn_packed]
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hp
  obtain ⟨b,-,hb,hd⟩ := h.lift (half_pos hp) a
  rw [zero_add, ← add_halves ε]
  refine (dist_triangle _ _ _).trans (add_le_add (hd e) ?_)
  rw [← h.target.turn_packed, dist_comm]
  exact ((h.target.rigid_turn e).rdist_le ..).trans hb

variable [API] [BookAPI] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem eval {x} (hx : S.Calm x) :
    r (S.eval L (fun i => x i ∘ f i)) = (S.focus Y hY).eval M x := by
  symm
  apply (h.target.edges hx).unique
  apply h.sound.edges (h.source.edges (hx.comp f))
  intro t
  rw [packed,h.sound.cut_lim]
  apply dist_le_zero.mp
  apply le_of_forall_pos_le_add
  intro ε hp
  rw [zero_add, ← add_halves ε]
  apply (S.focus Y hY).cuts.rdist_lim_le
  filter_upwards [h.links _ (half_pos hp)] with i hi
  exact hi.choose_spec.stamp_mark _ _

omit h in
theorem tracks {M : (S.focus Y hY).Layouts ι} (h : S.Follows hY r L M (fun _ => id)) :
    S.Tracks (S.focus Y hY) r L M :=
  ⟨fun hx => h.eval hx, fun e x => h.turn e x, fun hx => h.split hx⟩

theorem carries : S.Carries (S.focus Y hY) r where
  book {z} hz := by
    rw [← S.spec.eval_book h.source hz, ← (S.focus Y hY).spec.eval_book h.target hz]
    exact h.eval (x := fun i _ => z i) hz.calm
  gate e x := by
    rw [← h.source.constant_turn, ← h.target.constant_turn]
    exact h.turn (fun i _ => e i) x

end Follows

theorem follows_convey {R : ∀ i, RelA (S.X i) (Y i)} (hr : S.Good R)
    (hY : S.Suitable Y) {L : S.Layouts ι} (hL : S.Clean L) :
    S.Follows hY (S.convey hY R) L (fun i => (L i).post (R i)) (fun _ => id) :=
  ⟨(hr.rigid hY).toSound, hL, hL.post hr hY, fun _ hp =>
    .of_forall fun i => ((S.P i).link_post ..).mono hp.le⟩

theorem follows_refine {L : S.Layouts ι} {M : S.Layouts κ} (hL : S.Clean L) (hM : S.Clean M)
    {f} (h : S.Refines L M f) :
    S.Follows (Y := S.X) S.size (.stays S.cuts) L M f := by
  refine ⟨Ray.stays_sound _, hL, hM, fun ε hp => ?_⟩
  filter_upwards [h ε hp] with i hi
  exact (S.P i).link_refine hi

variable {σ : τ → Type} [∀ i, Fintype (σ i)] [∀ i, LinearOrder (σ i)]

theorem follows_grade {G : ∀ i, Grading (S.X i) (Y i) (σ i)}
    {L : S.Layouts ι} {M : (S.focus Y hY).Layouts ι} (hL : S.Clean L)
    (hM : (S.focus Y hY).Clean M) (h : S.Copies G L M) :
    S.Follows hY (S.grade hY G) L M (fun _ => id) := by
  refine ⟨S.grade_sound hY G, hL, hM, fun ε hp => ?_⟩
  filter_upwards [h (ε/3) (by positivity)] with i hi
  exact ((S.P i).link_grade _ hi).mono (by linarith)

end OAI.NumberTheory.Langlands.Panel.Session
