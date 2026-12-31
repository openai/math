module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Voyage
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Cell as passenger of ultralimits

If the passive graded systems have a fixed-width limit with signal compatibility,
cells pass to a trace. If additionally bank keys pass through, so does mail.
Only need cells and flows defined frequently.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open ArithmeticGeometry.Langlands.Adic
open Filter hiding map_top map_bot map_inf
open scoped Ac

variable {J Ω : Type}
  {X : J → GradeSys.{0}} {Y : GradeSys.{0}}
  {M : ∀ i, Signals Ω (X i)} {N : Signals Ω Y}

/-- Fixed-width limit data for passive systems. -/
structure FloatRig (U : UFrame J) (M : ∀ i, Signals Ω (X i)) (N : Signals Ω Y) where
  win w : RankLimit U (fun i => (X i).win w) 1 (Y.win w)
  surj w : Function.Surjective (win w)
  pref w a : win w (fun i => (X i).pref w a) = Y.pref w a
  layer {w a v} (h : Fits w a v) (u : ∀ i, (X i).win w) :
    win v (fun i => (X i).layer a v (u i)) = Y.layer a v (win w u)
  mark {z t w x} (h : N.mark z t w x) : ∃ u, win w u = x ∧ ∀ᶠ i in U.f, (M i).mark z t w (u i)
  pull e w (u : ∀ i, (X i).win w) : win w (fun i => (M i).pull e w (u i)) = N.pull e w (win w u)

namespace Voyage

variable {I Ξ : Type} {n : I → ℝ} {U : UFrame J} {k : J → ℝ}
  {Z : J → AR.Ladder n (Ω × Ξ)}
  {x : ∀ i, ((Z i).R 0).C}
  {W : AR.Ladder n (Ω × Ξ)} {y : (W.R 0).C}
  (t : AR.TraceLadder U k Z x W y)


abbrev Hold (W : AR.Ladder n (Ω × Ξ)) (v : I) (y : (W.R 0).C) (N : Signals Ω Y) :=
  Cell (W.step 0) (W.clock 1) v y N

variable {v : I} (R : FloatRig U M N)
  (C : Uneven U (fun i => Hold (Z i) v (x i) (M i)))

def Afloat (D : Hold W v y N) : Prop :=
  ∀ w (u : ∀ i, (X i).win w) z, (∀ᶠ i in U.f, ∀ hi, (C.val i hi).page.map w (u i) = z i) →
    D.page.map w (R.win w u) = plank t v w z

private def projected (w) (u : ∀ i, (X i).win w) (i) : Win.Raw (xp (Z i) v (x i)) w :=
  C.act i (fun c => c.page.map w (u i))

private theorem rk_win (w) (u : ∀ i, (X i).win w) :
    Tendsto (fun i => rk (u i)) U.f (nhds (rk (R.win w u))) := by
  simpa only [Pi.one_apply, one_mul] using (R.win w).tendsto_rk u

include t in
private theorem length_xp (w : PosReal) :
    Tendsto (fun i => k i * len _ (xp (Z i) v (x i) 0 w)) U.f
      (nhds (len _ (xp W v y 0 w))) := by
  simpa only [Pi.top_apply, map_top, Sb.rk_top] using (plank t v w).tendsto_rk ⊤

private theorem desc (w) :
    ∃ f : Y.win w → Win.Raw (xp W v y) w,
      (∀ a, rk (f a) = len _ (xp W v y 0 w) * rk a) ∧
      (∀ u, f (R.win w u) = plank t v w (projected C w u)) := by
  have rank u : rk (plank t v w (projected C w u)) =
      len _ (xp W v y 0 w) * rk (R.win w u) := by
    refine tendsto_nhds_unique ((plank t v w).tendsto_rk _) ?_
    refine ((length_xp t (v := v) w).mul (rk_win R w u)).congr' ?_
    filter_upwards [C.often] with i hi
    rw [projected, C.act_eq hi, (C.val i hi).page.length, mul_assoc]
  have mono : Monotone (fun u => plank t v w (projected C w u)) := by
    intro u u' hu
    refine (plank t v w).mono ?_
    filter_upwards [C.often] with i hi
    rw [projected, projected, C.act_eq hi, C.act_eq hi]
    exact (C.val i hi).page.mono w (hu i)
  obtain ⟨f, -, hf⟩ := descend (R.win w) (R.surj w) (map_inf _) _ mono
    (fun a => len _ (xp W v y 0 w) * rk a) rank
  exact ⟨f, hf⟩

variable (v) in
theorem plank_layer {a : ℝ} {w h : PosReal} (ha : Fits w a h)
    (u : ∀ i, Win.Raw (xp (Z i) v (x i)) w) :
    plank t v h (fun i => (dial (Z i) v (x i)).layer a h (u i)) =
      (dial W v y).layer a h (plank t v w u) := by
  have hs : 0 + -a ≤ 0 := by simpa using ha.nonneg
  have he : h.val ≤ w.val + -a := by
    rw [← sub_eq_add_neg]
    exact le_sub_iff_add_le'.mpr ha.end_le
  simp only [plank, Win.Clock.layer, dial]
  rw [t.pass.win_push v hs le_rfl, t.pass.win_pull v le_rfl he, t.pass_clock]

variable (v) in
theorem plank_spoke (w) (g : Panel.Gen (Ω × Ξ))
    (u : ∀ i, Win.Raw (xp (Z i) v (x i)) w) :
    plank t v w (fun i => (spoke ((Z i).step 0) v (x i) g 0 w).push (u i)) =
      (spoke (W.step 0) v y g 0 w).push (plank t v w u) :=
  (t.op (.atom g)).win_push v 0 w u

private theorem float_page :
    ∃ d : Win.Copy Y (dial W v y),
      ∀ w u, d.map w (R.win w u) = plank t v w (projected C w u) := by
  choose f hlen hf using desc t R C
  refine ⟨⟨f, ?_, hlen, ?_, ?_, ?_⟩, hf⟩
  · have h := rk_win R 1 ⊤
    simp only [Pi.top_apply, map_top, GradeSys.rk_top] at h
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
    filter_upwards [C.often] with i hi
    exact (C.val i hi).page.mass.symm
  · intro w a b
    obtain ⟨u, rfl⟩ := R.surj w a
    obtain ⟨z, rfl⟩ := R.surj w b
    rw [← map_inf, hf, hf, hf, ← map_inf]
    apply RankLimit.congr
    filter_upwards [C.often] with i hi
    simp only [projected, Pi.inf_apply, C.act_eq hi, Win.Copy.meet]
  · intro w a ha hw
    rw [← R.pref, hf, ← plank_edge t v hw]
    apply RankLimit.congr
    filter_upwards [C.often] with i hi
    rw [projected, C.act_eq hi, Win.Copy.edge _ ha hw]
  · intro w a h ha b
    obtain ⟨u, rfl⟩ := R.surj w b
    rw [← R.layer ha, hf, hf, ← plank_layer t v ha]
    apply RankLimit.congr
    filter_upwards [C.often] with i hi
    rw [projected, projected, C.act_eq hi, C.act_eq hi]
    exact (C.val i hi).page.layer ha _

variable (v) in
theorem plank_mixed (w : PosReal)
    (u : ∀ i, Sb (((Z i).R 0).gen (x i))) :
    plank t v w (fun i => ((Z i).step 0).winSub v (((Z i).R 0).sp v (u i) 0 w)) =
      (W.step 0).winSub v ((W.R 0).sp v (t.base.gen u) 0 w) := by
  rw [← t.base.sp]
  exact t.winSub ..

variable (v) in
private theorem plank_range (w : PosReal) (g : Panel.Gen (Ω × Ξ)) :
    plank t v w (fun i => (spoke ((Z i).step 0) v (x i) g 0 w).range) =
      (spoke (W.step 0) v y g 0 w).range := by
  simpa only [Pi.top_apply, map_top, Mor.push_top] using plank_spoke t v w g ⊤

theorem afloat : ∃ D, Afloat t R C D := by
  obtain ⟨d, hd⟩ := float_page t R C
  refine ⟨⟨d, ?_, ?_, ?_⟩, ?_⟩
  · intro U₀ w a
    obtain ⟨u, rfl⟩ := t.base.surj_gen U₀
    obtain ⟨z, rfl⟩ := R.surj w a
    rw [hd, ← plank_mixed, ← map_inf]
    refine tendsto_nhds_unique ((plank t v w).tendsto_rk _) ?_
    refine (((plank t v w).tendsto_rk _).mul (rk_win R w z)).congr' ?_
    filter_upwards [C.often] with i hi
    rw [Pi.inf_apply, projected, C.act_eq hi, (C.val i hi).mixed (u i) w (z i), mul_assoc]
  · intro ι _ p z b w a ha
    obtain ⟨u, rfl, hu⟩ := R.mark ha
    rw [hd, ← plank_range t v w]
    apply RankLimit.congr
    filter_upwards [hu, C.often] with i hi ho
    rw [projected, C.act_eq ho, (C.val i ho).slice p z b hi]
  · intro w a e
    obtain ⟨u, rfl⟩ := R.surj w a
    rw [← R.pull, hd, hd, ← plank_spoke]
    apply RankLimit.congr
    filter_upwards [C.often] with i hi
    rw [projected, projected, C.act_eq hi, C.act_eq hi, Cell.gate]
  · intro w u z hz
    refine (hd w u).trans ((plank t v w).congr ?_)
    filter_upwards [hz, C.often] with i hi ho
    rw [projected, C.act_eq ho, hi ho]

variable {t R C} {D : Hold W v y N}
variable {p : ℕ} [Fact p.Prime] {Key : Drift p → Type*} {G : Type}
  {r : Slate G Key} {s : Shot r.q}
  {Fs : Uneven U (fun i => CellFlow ((Z i).step 0) v (x i) r s)}
  {F : CellFlow (W.step 0) v y r s}

theorem Afloat.mail (ha : Afloat t R C D) (hj : Joins t Fs F)
    {A : ∀ i, Bank (X i) Key} {B : Bank Y Key}
    (hb : ∀ k : Key r.d, ∀ x w b a, 0 ≤ b → R.win w (fun i => (A i).cut k x w b a) = B.cut k x w b a)
    (hm : ∀ᶠ i in U.f, ∀ hi hi', (C.val i hi).Mail (A i) r s (Fs.val i hi')) :
    D.Mail B r s F := by
  intro k hk b ht a
  have eq (z : r.d.T.X) (w : PosReal) :
      D.page.map w (B.cut k z w b a) =
        plank t v w (projected C w (fun i => (A i).cut k z w b a)) := by
    rw [← hb _ _ _ _ _ ht.1]
    apply ha
    exact .of_forall fun i hi => by rw [projected, C.act_eq hi]
  simp only [eq]
  refine hj (fun i j => projected C r.w (fun i => (A i).cut k (s.x j).val r.w b a) i) _ ?_
  filter_upwards [hm, C.often] with i hi ho
  intro hi'
  simp only [projected, C.act_eq ho]
  exact hi ho hi' k hk b ht a

end Voyage
end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
