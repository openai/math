module

public import OAI.NumberTheory.RankCircuits.Virtual.Multiply

/-!
# Executing projections; transporting among horizontal centers
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {U V : Set F.M} {s : Gates F} {f : Fence F}
  {x y : ℝ}

/-- Lines carried along when cutting on path s. -/
def trail (T : Lines F) (x h : ℝ) (s : Gates F) : Lines F :=
  T ∪ s.image (fun f => f.line x (h-2))

variable {T : Lines F} {h a : ℝ}

lemma trail_mem {p} (hp : p ∈ T) : p ∈ trail T x h s :=
  Finset.mem_union_left _ hp

lemma trail_keeps (g : W.Tapped F z (trail T x h s)) :
    W.Keeps z x s :=
  fun _ hf => ⟨_,g _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hf))⟩

lemma trail_insert (f : Fence F) (s : Gates F) :
    trail T x h (insert f s) = insert (f.line x (h-2)) (trail T x h s) := by
  simp [trail]

/-- Result w of projecting z by path s. -/
structure Run (W : World S v α) (T : Lines F) (x h : ℝ) (z : Sig S L α)
    (U : Set F.M) (s : Gates F) (w : Sig S L α) : Prop where
  trail_ok : W.Tapped F w (trail T x h s)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.e y F U (W.val y z)

lemma Run.keeps (r : W.Run T x h z U s w) : W.Keeps w x s := trail_keeps r.trail_ok

lemma Run.tapped (r : W.Run T x h z U s w) : W.Tapped F w T :=
  fun _ hp => r.trail_ok _ (trail_mem hp)

lemma start_run (x h) (g : W.Tapped F z T) :
    W.Run T x h z univ ∅ z :=
  ⟨by simpa [trail],fun _ => ((W.grains _ _).e_all _).symm⟩

lemma Run.cut (r : W.Run T x h z U s w) (p : Path U s)
    (ok : IsCut U f.u f.b) {l r'}
    (b : W.Branch (trail T x h s) x h f w l r') :
    W.Run T x h z (U ∩ f.side) (insert f s) l := by
  refine ⟨?_,fun {y a} hy => ?_⟩
  · rw [trail_insert]; exact b.left.insert b.left_line
  · exact ((W.grains y F).left ok
      (((trail_keeps b.left).insert b.left_steep).band (p.cut f ok)
        (b.left.on_axis (trail_mem hy)).eval)
      (((trail_keeps b.right).insert b.right_steep).band (p.cut f.flip ok.flip)
        (b.right.on_axis (trail_mem hy)).eval)
      ((b.add (trail_mem hy)).trans (r.val hy))).symm

/-- Execution jointly at all indicated centers, preserving input lines. -/
lemma execute (p : Path U s) (ax : axis F x h ∈ T) (g : W.Tapped F z T) :
    ∃ w, W.Run T x h z U s w := by
  induction p with
  | start => exact ⟨_,start_run x h g⟩
  | cut p f ok ih =>
    obtain ⟨w,r⟩ := ih
    obtain ⟨l,r',b⟩ := split r.trail_ok (trail_mem ax) f
    exact ⟨_,r.cut p ok b⟩

lemma contraction (W : World S v α) (x) (F : Frame S) {U}
    (hU : IsCell U) (a) : ‖W.e x F U a‖ ≤ ‖a‖ := by
  obtain ⟨z,hz,rfl⟩ := W.exists_eval x a
  refine exp_test (norm_nonneg _) fun b hb => ?_
  obtain ⟨s,p⟩ := path hU
  have ax := Finset.mem_singleton_self (axis F x b)
  obtain ⟨w,r⟩ := execute (W := W) (z := z) p ax
    (tapped_singleton.mpr (by rw [plot_axis]; exact hz.tap hb))
  rw [← r.val ax]
  exact (r.tapped.on_axis ax).norm_le

def room (W : World S v α) (x) : Room S L (W.A x) where
  act := W.action x
  contraction := W.contraction x
  unit := W.norm_unit x
  power := W.power x
  ultra := W.ultra x

lemma Tap.lower_bound (hU : IsCell U) (hz : W.Eval x z)
    {u : F.M} (tap : W.Tap z (rod (F.site u) a))
    (d : ℝ) (hd : ∀ k ∈ U, d+x*k.fst ≤ a+⟪u,k⟫) :
    ‖W.e x F U (W.val x z)‖ ≤ exp (-d) := by
  obtain ⟨b,hb⟩ := hz
  obtain ⟨s,p⟩ := path hU
  have g : W.Tapped F z {rod u a} := tapped_singleton.mpr tap
  have ax := Finset.mem_insert_self (axis F x b) ({rod u a} : Lines F)
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hb)

  rw [← r.val ax]
  have tw : W.Tap w (rod (F.site u) a) := r.tapped (rod u a) (by simp)
  rw [← p.eq] at hd
  exact r.keeps.guard.transport (r.tapped.on_axis ax).eval (by rw [p.eq]; exact p.dichotomy)
    tw.weak d hd

/-- Project jointly at two centers; still represented by a common signal. -/
lemma joint (p : Path U s) (hx : W.Eval x z) (hy : W.Eval y z) :
    ∃ w, W.Keeps w x s ∧
      W.Eval x w ∧ W.val x w = W.e x F U (W.val x z) ∧
      W.Eval y w ∧ W.val y w = W.e y F U (W.val y z) := by
  obtain ⟨a,hx⟩ := hx
  obtain ⟨b,hy⟩ := hy
  have g : W.Tapped F z {axis F y b} := tapped_singleton.mpr (by rwa [plot_axis])
  let T := ({axis F x a, axis F y b} : Lines F)
  have ax : axis F x a ∈ T := by simp [T]
  have ay : axis F y b ∈ T := by simp [T]
  obtain ⟨w,r⟩ := execute p ax (g.with_axis hx)
  exact ⟨w,r.keeps,(r.tapped.on_axis ax).eval,r.val ax,(r.tapped.on_axis ay).eval,r.val ay⟩

/-- Valuation transport across horizontal centers. -/
lemma transport_bound (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {a} (ha : ‖W.e x F U (W.val x z)‖ ≤ exp (-a))
    {b} (hb : ∀ k ∈ U, b+(y-x)*k.fst ≤ a) :
    ‖W.e y F U (W.val y z)‖ ≤ exp (-b) := by
  obtain ⟨s,p⟩ := path hU
  obtain ⟨w,g,ex,hx,ey,hy⟩ := joint p hx hy
  rw [← hx] at ha; rw [← hy]
  have h := ex.weak ha
  rw [← site_core F] at h
  refine g.guard.transport ey (by rw [p.eq]; exact p.dichotomy) h b ?_
  rw [p.eq]
  intro k hk
  rw [real_inner_smul_left,Frame.inner_H]
  cash [hb k hk]

lemma transport (hx : W.Eval x z) (hy : W.Eval y z) (hU : IsCell U)
    {d} (hd : ∀ k ∈ U, (y-x)*k.fst ≤ d) :
    ‖W.e y F U (W.val y z)‖ ≤ exp d * ‖W.e x F U (W.val x z)‖ := by
  refine exp_close (P := fun r => _ ≤ exp d * r) (norm_nonneg _)
    (isClosed_le continuous_const (continuous_const.mul continuous_id')) fun a ha => ?_
  rw [← Real.exp_add,show d + -a = -(a-d) by ring]
  exact transport_bound hx hy hU ha.le (fun k hk => by cash [hd k hk])

end World
end OAI.NumberTheory.RankCircuits.Virtual
