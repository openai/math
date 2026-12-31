module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Frobenius
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.W.Spectrum

/-!
# Truncated ghost

Use full ghost upstairs and strict truncation to reach low precision.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

open EN

open Analysis.Langlands.Square Filter Topology

variable {p : ℕ} [Fact p.Prime] {B : Bank} [Basis B] {H : Hub B p}
  {A D : Node p} {k l : ℕ} {R : ℝ} {f g : Image}

variable {j : ℕ}

lemma spectral_trunc (hl : 0 < l) (hj : l ≤ j)
    {n} (h : l ≤ n) (x : Stack p (j+1) (Ball p n)) :
    Ball.reduce p h (spectral j x) =
      Stack.ghost hl hj (Stack.map p l (Ball.reduce p (Nat.le_trans hl h))
        (Stack.trunc (Nat.le_succ_of_le hj) x)) := by
  obtain ⟨x,rfl⟩ := Stack.map_surjective p _ (Ball.surj p n) x
  obtain ⟨_,rfl⟩ := Stack.surj p _ x
  have e : (Ball.reduce p (Nat.le_trans hl h)).comp (Ball.proj p n) = Ball.proj p 1 :=
    RingHom.ext fun _ => Ball.reduce_proj p (Nat.le_trans hl h) _
  rw [spectral_map,spectral_of,Ball.reduce_proj,Stack.trunc_map,Stack.trunc_of,
    ← Stack.map_comp,e,Stack.ghost_proj]

namespace Hub
variable (H)

lemma tape_lift (h : k ≤ l) (hr : 0 < R) (hf : Tent f) :
    ∀ᶠ D in big p, ∀ m y, Model.Read m (H.tape k R f D) y →
      ∃ x, m.Read (H.tape l R f D) x ∧ y = fun d => Stack.trunc h (x d) := by
  filter_upwards [H.tape_natural l k hr hf,(H.good l hr hf).signal.sheet,
    (H.good k hr hf).signal.sheet] with D v u z
  exact fun _ _ => trunc_lift h (v _ (H.trunc_natural h _ _)) (fun i =>
    (z.grade i).trans (u.grade (i.castLE h)).symm)

variable (hl : 0 < l) (hj : l ≤ j) (U : Sample p 1) (C : Sample p l)
    (r : Stack p l U → C)
    (hr : ∀ x, C.embed (r x) = Stack.ghost hl hj (Stack.map p l U.embed x))
include hr

lemma ghost_tent (hf : ProperTent (node U) l f) (hg : OFit .base C (spread p j f)) :
    Sends (H.showTent (node U) l f) (H.q (node C) (spread p j f)) r := by
  obtain ⟨R,hR,hh,c⟩ := ((eventually_gt_atTop 0).and ((H.hears hf).and
    (complete p 1 hg.toFrame))).exists
  have t := (H.good 1 hR (hf.tent.slide _)).signal.congr c
  obtain ⟨D,e,d,rise,temp,pulseRule,s⟩ := ((ev_edge (node U)).and ((ev_edge (node C)).and
    (hh.rises.and ((H.tape_lift (Nat.le_succ_of_le hj) hR hf.tent).and
      ((H.tape_pulse j hR hf.tent).and t.sheet))))).exists
  intro m x hx
  have sx := hx.mono hh.sheet.floor
  obtain ⟨_,hy,z⟩ := Safe.lift sx e
  obtain ⟨y,read,rfl⟩ := temp _ _ (rise e m hx hy z)
  have a := pulseRule m read
  have q : m.Read (H.q D (spread p j f)) (fun i => spectral j (y i)) := by
    rw [read_one,spread,s.grade] at a
    simpa [scene,spread,fee,pulse_eq,top] using a
  refine (H.transfer d hg (sx.anchor_post (labOf C) r)
    (q.mono (H.floor (d.fit hg))) ?_).mpr q
  intro i
  change C.embed (r _) = _
  rw [hr,← spectral_map,spectral_trunc hl hj, Stack.trunc_map,← Stack.map_comp]
  exact congrArg _ ((e.stack_iff ..).mp (z i))

lemma ghost_sees [EmMetricTheorem] (hf : OFit .base C f)
    (hg : Cap (node U) l (slide (fee p j) f)) :
    Sees (H.q (node C) f) (H.display (node U) l (slide (fee p j) f)).state r := by
  obtain ⟨u,a,b,-⟩ := approx hg
  obtain ⟨v,c,d,k⟩ := approx ((one_cap (A := node C)).mpr hf)
  let w n := spread p j (u n) ⊓ v n
  have fw n := (b n).cap.toFrame.slide (-(fee p j))
  have fit n : OFit .base C (w n) := by
    rw [show w n = v n ⊓ spread p j (u n) from inf_comm _ _]
    exact ((one_cap (A := node C)).mp (d n).cap).inf (fw n)
  have hw : Approaches f w := by
    have s := a.slide (-(fee p j))
    rw [slide_slide,neg_add_cancel,slide_zero] at s
    apply c.mk_le (fun _ => .of_forall fun _ => min_le_right ..)
    filter_upwards [s.ae,c.ae] with x i j
    simpa only [min_self] using! i.min j
  have sup n : OFit .base C (w n ⊔ f) :=
    ((one_cap (A := node C)).mp (k n)).of_le ((fit n).toFrame.sup hf.toFrame)
      (.of_forall fun _ => max_le_max (min_le_right ..) le_rfl)
  have pf n : ProperTent (node U) l (slide (fee p j) (w n)) := by
    refine ⟨(((b n).tent.slide (-(fee p j))).inf (d n).tent).slide _,
      (b n).cap.of_le ((fit n).toFrame.slide _) ?_⟩
    conv_rhs => rw [← slide_zero (u n),← add_neg_cancel (fee p j),← slide_slide]
    exact slide_mono _ (.of_forall fun _ => min_le_left ..)
  refine sees_limit ?_ (H.q_limit (A := node C) hw hf fit sup)
    (u := fun n => (H.showTent (node U) l (slide (fee p j) (w n))).state) ?_
  · have t := H.display_limit (hw.slide _) pf
    rw [tendsto_iff_dist_tendsto_zero] at t ⊢
    exact t
  · intro n
    have e : w n = spread p j (slide (fee p j) (w n)) := by simp [spread,slide_slide]
    exact (show Sends (H.showTent (node U) l (slide (fee p j) (w n))) (H.q (node C) (w n)) r by
      conv => arg 2; rw [e]
      exact H.ghost_tent hl hj U C r hr (pf n) (e ▸ fit n)).sees

end Hub
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.W

