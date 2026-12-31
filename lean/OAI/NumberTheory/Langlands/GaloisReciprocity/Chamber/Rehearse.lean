module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Orbit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.AngleDefs
import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rates
import OAI.Analysis.Langlands.Growth.Tactic

/-!
Dry opposition physical estimate: for each opposed pair from
the flute, fall on the actual fresh bath is infinitesimal.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch _root_.Filter
open scoped _root_.Topology

variable {I : Type} {U : UFrame I}
variable {E : Type} [Field E] [NumberField E]
variable {m : Modem E} {s : Frame U}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Physical tests to certify velocity opposition. -/
structure Podium.Pass {z : Choir m s ι} (p : Podium z) (D C : p.b.End) (v : ℝ) : Prop where
  gaussD : p.b.Gauss D v
  gaussC : p.b.Gauss C v
  opposed : ∀ᶠ i in U.f, p.see D i + p.see C i = 0
  small (ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, fall (p.bass i) (p.see D i) (p.see C i) ≤ ε

namespace Choir
variable (z : Choir m s ι) (j : I → ℕ) (X : Crumb)

variable (k : ι) (q : Side)

abbrev spark := z.dEnd j X (z.aria k q)
abbrev anchor := (z.dry j X).b.axis k (-Thermal.polarity q)

lemma see_anchor (i) :
    (z.dry j X).see (z.anchor j X k q) i =
      ((z.dry j X).X i).play ((z.flute i).mount ((z.flute i).ice k q)) :=
  (z.dry_slot j X i).1.draw_const ((z.flute i).mount ((z.flute i).ice k q))

omit [DecidableEq ι] in
lemma opposed (i) (D C : (z.dry j X).b.End)
    (o : ∀ k, D i k + C i k = 0) :
    (z.dry j X).see D i + (z.dry j X).see C i = 0 := by
  have h := (z.dry_slot j X i).1
  rw [Podium.see, Podium.see, ←h.draw_add]
  simp [Flute.mount, ← Rack.run_add, o, h.draw_const]

private lemma fade (s : Frame U) (c ε : ℝ) (h : 0 < ε) :
    ∀ᶠ i in U.f, c / (s i).M ≤ ε := by
  growth [s.huge, h]

lemma pass {j} (hc : s.Center j) :
    (z.dry j X).Pass (z.spark j X k q) (z.anchor j X k q) 1 where
  gaussD := (z.aria_sung k hc q).dGauss X
  gaussC := by
    apply (show (-Thermal.polarity q)^2 = 1 from by cases q <;> norm_num [Thermal.polarity]) ▸
      (z.rates _).gauss_axis k _
  opposed := .of_forall fun i => z.opposed j X i _ _ ((z.flute i).toot_opp k q)
  small ε he := by
    filter_upwards [z.law.reprise, z.page_mid hc X, d_small s X.band.len_pos,
      fade s (4*z.n+3) _ he] with i h b l δ
    rw [←z.page_len j X i] at l
    rw [z.see_anchor]
    exact ((z.flute i).echo k (z.dry_slot j X i).1 q).2.trans_le ((h.dim b l).trans δ)

omit [DecidableEq ι] in
lemma see_hidden (t i) :
    (z.dry j X).see ((z.dry j X).b.hidden t) i =
      ((z.dry j X).X i).play ((z.flute i).mount ((z.flute i).b.hidden t ())) :=
  (z.dry_slot j X i).1.draw_const ((z.flute i).mount ((z.flute i).b.hidden t ()))

omit [DecidableEq ι] in
lemma hidden_pass :
    (z.dry j X).Pass ((z.dry j X).b.hidden 1) ((z.dry j X).b.hidden (-1)) m.d := by
  have o (i) := z.opposed j X i ((z.dry j X).b.hidden 1) ((z.dry j X).b.hidden (-1))
    (by simp [Rig.hidden,Bank.hidden,Thermal.add_tag])
  refine ⟨?_,?_,.of_forall o, fun ε he => ?_⟩
  · simpa using (z.rates (z.dry j X).pane).gauss_hidden 1
  · simpa using (z.rates (z.dry j X).pane).gauss_hidden (-1)
  filter_upwards [z.valid, fade s 1 _ he] with i h δ
  apply (sub_le_self _ (debit_pos _ _ _ (o i))).trans
  rw [see_hidden,see_hidden]
  exact ((z.flute i).bell h (z.page j X i)).trans δ


end Choir

namespace Podium

omit [DecidableEq ι]

variable {z : Choir m s ι} (p : Podium z)

def pitchfork (D C : p.b.End) (t : ℝ) (i) :=
  (p.tone D C t i - p.tone D C 0 i) / t

variable {p} {D C : p.b.End} {v : ℝ}

omit [DecidableEq ι] in
lemma Pass.fade (a : p.Pass D C v) {t} (ht : 0 < t) (ht' : t ≤ 1) :
    Tendsto (fun i => p.pitchfork D C t i + p.pitchfork C C t i) U.f (𝓝 0) := by
  have e (i) : p.pitchfork D C t i + p.pitchfork C C t i =
      (debit (p.bass i) (p.see D i) (p.see C i) -
      debit (p.bass i + (p.see C i).scale t) (p.see D i) (p.see C i)) / t := by
    simp [pitchfork,tone,debit]
    ring
  refine tendsto_order.mpr ⟨fun b h => ?_, fun b h => ?_⟩
  · filter_upwards [a.opposed] with i hi
    rw [e]
    exact h.trans_le (div_nonneg (sub_nonneg.mpr (debit_shift _ _ _ hi ht.le)) ht.le)
  · obtain ⟨c,hc,l⟩ := exists_between (mul_pos h ht)
    filter_upwards [a.opposed, a.small _ hc] with i hi d
    rw [e, div_lt_iff₀ ht]
    exact ((fall_test _ _ _ hi ht.le ht').trans d).trans_lt l

lemma pitchfork_close (tame : Gr.Tame U (p.see D)) (C : p.b.End) (t : ℝ) :
    Tendsto (fun i =>
      ((p.base i + (p.see C i).scale t).pair (p.see D i) -
        (p.base i).pair (p.see D i)) / t - p.pitchfork D C t i) U.f (𝓝 0) := by
  obtain ⟨c,b⟩ := tame
  have g : Tendsto (fun i => dist (p.base i) (p.bass i) * c) U.f (𝓝 0) := by
    simpa using p.bass_gap.mul_const c
  have h (A : p.Lineup) : Tendsto
      (fun i => (p.base i + A i).pair (p.see D i) - (p.bass i + A i).pair (p.see D i))
      U.f (𝓝 0) := by
    refine squeeze_zero_norm' ?_ g
    filter_upwards [b] with i l
    rw [Real.norm_eq_abs, ← Score2.pairing_eq, ← Score2.pairing_eq]
    refine (abs_pairing_sub_le ..).trans (mul_le_mul ?_ l dist_nonneg dist_nonneg)
    simpa [Score2.coneAdd_eq] using dist_coneAdd_le (p.base i) (A i) (p.bass i) (A i)
  convert ((h fun i => (p.see C i).scale t).sub (h 0)).div_const t using 2
  · simp [pitchfork,tone]
    ring
  · simp

lemma pitchfork_limit (tame : Gr.Tame U (p.see D))
    (r : Gr.Angular U p.base (p.see D) (p.see C)) :
    Gr.RightLimit U (p.pitchfork D C) (Gr.dPair U p.base (p.see D) (p.see C)) := by
  have h (t) := (r.pair.inner t).sub (pitchfork_close tame C t)
  simp only [sub_sub_cancel, sub_zero] at h
  refine ⟨fun t => ?_, r.pair.outer.congr (fun t => (h t).limUnder_eq.symm)⟩
  rw [(h t).limUnder_eq]
  exact h t

lemma Pass.right (a : p.Pass D C v) {r t}
    (d : Gr.RightLimit U (p.pitchfork D C) r)
    (c : Gr.RightLimit U (p.pitchfork C C) t) :
    r + t = 0 := by
  refine tendsto_nhds_unique (d.outer.add c.outer) (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  exact tendsto_nhds_unique (a.fade hu.1 hu.2) ((d.inner u).add (c.inner u))

end Podium

namespace Choir
omit [DecidableEq ι]

variable {z : Choir m s ι} {j : I → ℕ} (h : z.Watch j)
  (r : Stencil ι z.n) {W : Window} {X Y : Crumb} {l : ℤ}
  (hw : W.p ∈ z.S) (v : Visit W.p X l Y)

abbrev fork (z : Choir m s ι) (j : I → ℕ) (r : Stencil ι z.n)
    (W : Window) (X : Crumb) (c l : ℤ) (a) :=
  (z.wet j X W).pitchfork (z.hear j r W X c l) ((z.wet j X W).cold a)


include h hw v

lemma Watch.right (c : ℤ) (a) {x y}
    (d : Gr.RightLimit U (z.fork j r W X c 0 a) x)
    (e : Gr.RightLimit U (z.fork j r W Y c l a) y) :
    x = y := by
  refine tendsto_nhds_unique d.outer (e.outer.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with t ht
  symm; rw [← sub_eq_zero]
  refine tendsto_nhds_unique ((d.inner t).sub (e.inner t)) ?_
  have g := h.match_tone r c a hw v (show 0 ≤ t from le_of_lt ht)
  convert (g.sub (h.match_tone r c a hw v le_rfl)).div_const t using 2
  · simp only [fork, Podium.pitchfork,interval]; ring
  · simp

end Choir
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
