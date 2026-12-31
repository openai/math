module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Transferring crooks along trial equivalence

Same argument with cylinders as Window.ReplicaProof.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook

open scoped Ac
open FundamentalCurve

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X Y : C} {d : ℝ}
  {w v : WinRead S}

abbrev Pen (S : WireSys C) (X : C) := PPTrial S.pred ℝ X

abbrev see (w : WinRead S) (s : Pen S X) := w.trial s id id

def Two (w : WinRead S) (d : ℝ) (x : w.pred X) (y : w.pred Y) : Prop :=
  S.mass X = 1 → S.mass Y = 1 →
  ∀ {p}, p ∈ Set.Icc 0 d → w.mark p X ≤ x → w.mark p Y ≤ y →
  ∀ {t}, t ∈ Set.Icc 0 d →
    Crook p (d - rk x) (d - rk y) (d - rk (w.ten.cyl Y x ⊔ w.ten.lcyl X y))
      (d - rk (x ⊔ w.mark (p/2) X)) t (d - rk (x ⊔ w.mark t X))

def Law (w : WinRead S) (d : ℝ) : Prop :=
  ∀ {X Y} (s : Pen S X) (t : Pen S Y), Two w d (see w s) (see w t)

theorem law_trial {I : Type} (h : Law w d)
    (s : PPTrial S.pred I X) (t : PPTrial S.pred I Y) (a : I → ℝ) :
    Two w d (w.trial s id a) (w.trial t id a) := by
  have g := h (s.rename (Sum.map id a)) (t.rename (Sum.map id a))
  unfold see at g
  rw [w.trial_rename,w.trial_rename] at g
  exact g

private def out (s : Pen S X) (Y : C) : Pen S (X ⊗ₒ Y) :=
  s.renameAlong (tRight Y) (Sum.map (fun x => S.ten.cyl Y x) id)

private theorem see_out (g : w.Good d) (s : Pen S X) (Y : C) :
    see w (out s Y) = w.ten.cyl Y (see w s) :=
  g.trial_cyl s (fun x => S.ten.cyl Y x) id id (fun _ _ => rfl) id

private theorem see_mix (g : w.Good d) (s : Pen S X) (t : Pen S Y) :
    see w ((out s Y).sup ((out t X).map (tBraid Y X).hom)) =
      w.ten.cyl Y (see w s) ⊔ w.ten.lcyl X (see w t) := by
  rw [← see_out g]
  unfold see
  rw [w.trial_sup,w.trial_map]
  rw [show w.trial (out t X) id id = _ from see_out g t X]
  rfl

variable (h : w.Same v)
include h

private theorem same (s : Pen S X) : rk (see w s) = rk (see v s) :=
  h s id id

private theorem same_mark (s : Pen S X) (p : ℝ) :
    rk (see w s ⊔ w.mark p X) = rk (see v s ⊔ v.mark p X) :=
  same h (s.sup (.mark p))

private theorem same_le {s : Pen S X} {p : ℝ} (hle : w.mark p X ≤ see w s) :
    v.mark p X ≤ see v s := by
  refine sup_eq_left.mp (eq_of_le_of_rk_ge le_sup_left ?_).symm
  rw [← same_mark h, ← same h, sup_eq_left.mpr hle]

theorem transport (g : w.Good d) (k : v.Good d) (l : Law v d) :
    Law w d := by
  intro X Y s t a b p hp hx hy u hu
  rw [same_mark h, same_mark h, ← see_mix g, same h, same h, same h, see_mix k]
  exact l s t a b hp (same_le h hx) (same_le h hy) hu

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Crook
