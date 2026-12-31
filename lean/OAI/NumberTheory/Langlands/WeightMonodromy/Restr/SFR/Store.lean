module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Site
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Increment
import OAI.NumberTheory.Langlands.AbelSbBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {A Y : Type} [Fintype A] {C : Ac} [Abel C] [Measured C]
  {P : Slabs C A} {s : Site A Y} {g : ∀ H, Grain Y (P.slab H)}

variable (P s g) in
/-- Local part of Ground. -/
structure Store : Prop where
  site : s.Regular
  sl : P.Law s.n
  grain {H} (hH : 0 ≤ H) : (g H).Law s H
  step {H K x} (hx : Increment H K x) :
    (g H).Step (g K) s x (P.shrink H K x)

namespace Store

variable (L : Store P s g) {H K : ℝ} {x : Option A → ℝ}
  {p : A} {J : Band Y}
include L

theorem trans (hx : Increment H K x) {M y} (hy : Increment K M y) :
    P.shrink H K x ≫ₐ P.shrink K M y = P.shrink H M (x+y) :=
  Mor.seg_ext fun a b => (L.sl.action a b).trans hx hy

/-- Reduce a push to sole address. -/
theorem sole (hx : Increment H K x) (hp : s.addr = some p)
    {w} (hw : 0 ≤ w) (hJ : s.Fits J) (a b) :
    ∃ M, Increment M K (dotOne (some p) (s.here x)) ∧
      ((P.shrink H K x).seg a b).push (g H w J a b) =
        ((P.shrink M K (dotOne (some p) (s.here x))).seg a b).push (g M w J a b) := by
  let y := dotOne (some p) (s.here x)
  have hy : Increment _ K y := .target (dot_nonneg _ (s.here_nonneg hx.nonneg)) hx.small
  refine ⟨_, hy, ?_⟩
  have same : y (some p) = x (some p) := (dot_self ..).trans (s.here_some hp x)
  have le : y ≤ x := by
    intro i
    by_cases e : i = some p
    · subst i; exact same.le
    · exact (dot_ne _ _ e).le.trans (hx.nonneg i)
  have hz : s.here (x-y) = 0 := by rw [s.here_some hp, Pi.sub_apply, same, sub_self]
  have h := hx.sub_right hy le
  have tr := (L.sl.action a b).trans h hy
  rw [sub_add_cancel] at tr
  rw [← tr, Mor.seq_push, (L.step h).onto hz hw hJ]

theorem ker_mono (hx : Increment H K x) {M y} (hy : Increment H M y)
    (h : x ≤ y) (a b) :
    ((P.shrink H K x).seg a b).ker ≤ ((P.shrink H M y).seg a b).ker := by
  have tr := (L.sl.action a b).trans hx (hy.sub_left hx h)
  rw [add_sub_cancel] at tr
  rw [← tr, Mor.ker_seq]
  exact Mor.ker_le_pull ..

/-- Reset for a sole increment. -/
theorem reset {t} (hp : s.addr = some p) (hx : Increment H K (dotOne (some p) t))
    {w} (hw : 0 ≤ w) (c) {a b} (ab : a ≤ b) :
    (b-a ≤ (w*s.L - t)*Real.exp c →
      ((P.shrink H K (dotOne (some p) t)).seg a b).ker ≤ g H w (s.period c) a b) ∧
    (b-a ≤ (t - w*s.L)*Real.exp c →
      g H w (s.period c) a b ≤ ((P.shrink H K (dotOne (some p) t)).seg a b).ker) := by
  simpa only [dot_self] using (L.step hx).reset hp (fun _ => dot_ne _ _) hw c ab

theorem reset2 {M t u} (hp : s.addr = some p) (hx : Increment H K (dotOne (some p) t))
    (hy : Increment K M (dotOne (some p) u)) {w} (hw : 0 ≤ w) (c) {a b} (ab : a ≤ b) :
    let f := (P.shrink H K (dotOne (some p) t)).seg a b
    let ker := ((P.shrink K M (dotOne (some p) u)).seg a b).ker
    (b-a ≤ (w*s.L - (t+u))*Real.exp c → ker ≤ f.push (g H w (s.period c) a b)) ∧
    (b-a ≤ (t+u - w*s.L)*Real.exp c → f.push (g H w (s.period c) a b) ≤ ker) := by
  intro f ker
  have tr := (L.sl.action a b).trans hx hy
  have both := hx.trans hy
  rw [← dot_add] at tr both
  have h := L.reset hp both hw c ab
  rw [← tr, Mor.ker_seq] at h
  refine ⟨fun d => ?_, fun d => Mor.push_le_iff.mpr (h.2 d)⟩
  exact ((L.sl.action a b).epic hx |>.push_pull ker).ge.trans (f.push_mono (h.1 d))

end Store
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
