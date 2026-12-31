module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Collar
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Slide
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.EmSees

/-!
# Window lemmas

Internal to optics construction.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square EN

namespace Glass

variable {B : Bank} {A : AL} {k : ℕ} {fit : Image → Prop}
    {W : Image → Em B.geo A} (l : Glass B k fit W)
include l

lemma restrictTo {fit'} (h : ∀ f, fit' f → fit f) : Glass B k fit' W where
  nonneg hf := l.nonneg (h _ hf)
  zero := l.zero
  mono hf hg := l.mono (h _ hf) (h _ hg)
  shade hf := l.shade (h _ hf)
  inf hf hg hs := l.inf (h _ hf) (h _ hg) (h _ hs)
  sup hf hg hs := l.sup (h _ hf) (h _ hg) (h _ hs)
  lon_eq hf := l.lon_eq (h _ hf)
  dist_sq hf hg hs := l.dist_sq (h _ hf) (h _ hg) (h _ hs)
  peel_iff hf := l.peel_iff (h _ hf)

variable {f g : Image}

lemma cap_window [B.OK] {b} (hf : fit f)
    (hf' : fit (collar f (fun _ => b))) (hb : 0 ≤ b) (h : TopLE f b) :
    W f ≤ Em.c B.geo A b := by
  rw [← B.shade_const]
  exact ((l.shade hf (reg_const b) (.of_forall fun _ => hb) _).mp
    (l.mono hf hf' (h.mono fun _ k => le_min le_rfl k))).2

variable [EmCore B.geo]
lemma collar_window {q} (hf : fit f) (hq : Reg q) (hn : ∀ᵐ a ∂ω, 0 ≤ q a) :
    W (collar f q) = W f ⊓ B.shade A q :=
  eq_of_forall_le_iff fun _ => (l.shade hf hq hn _).trans le_inf_iff.symm

lemma inf_window (hf : fit f) (hg : fit g) (hs : fit (f ⊔ g)) :
    W (f ⊓ g) = W f ⊓ W g :=
  eq_of_forall_le_iff fun _ => (l.inf hf hg hs _).trans le_inf_iff.symm

lemma sup_window (hf : fit f) (hg : fit g) (hs : fit (f ⊔ g)) :
    W (f ⊔ g) = W f ⊔ W g :=
  eq_of_forall_ge_iff fun _ => (l.sup hf hg hs _).trans sup_le_iff.symm

end Glass

variable {G : Geo finiteKit} [EmCore G] {A : AL}

lemma sees_drop (y : Em G A) (t : ℝ) {X : L} (x : State G X) (v : X → A) :
    Sees (Em.c G A 0 ⊔ y.translate (-t)) x v ↔
      Sees (Em.c G A 0) x v ∧ Sees y (warm x t) v := by
  rw [sees_sup_iff]
  unfold Sees
  rw [← emit_warm_iff t (y := (y.translate _).state),
    Em.state_translate, warm_warm,neg_add_cancel,warm_zero]

omit [EmCore G] in
lemma test_ext {y z : Em G A}
    (h : ∀ x : State G A.lab, Sees y x id ↔ Sees z x id) : y = z :=
  le_antisymm ((h _).mpr (Sees.self z)) ((h _).mp (Sees.self y))

lemma Glass.peel_window {B : Bank} [EmCore B.geo] {k fit}
    {W : Image → Em B.geo A} (l : Glass B k fit W)
    {f} (hf : fit f) {t} (ht : 0 ≤ t) :
    W (peel t f) = Em.c B.geo A 0 ⊔ (W f).translate (-t) :=
  test_ext fun _ => (l.peel_iff hf ht ..).trans (sees_drop _ _ _ _).symm

namespace Glass

variable {B : Bank} {k : ℕ} {w b : ℝ} {m : Mode}
    {W : Image → Em B.geo A} (l : Glass B k (Fits m w b) W)
    {f g : Image}
include l

lemma cap_fits [B.OK] (hf : Fits m w b f) {t} (ht : 0 ≤ t) (h : TopLE f t) :
    W f ≤ Em.c B.geo A t :=
  l.cap_window hf (hf.collar (reg_const _) (.of_forall fun _ => ht)) ht h

lemma ae_window (hf : Fits m w b f) (he : f =ᵐ[rays] g) : W f = W g :=
  le_antisymm (l.mono hf (hf.congr he) he.le) (l.mono (hf.congr he) hf he.symm.le)

end Glass
end OAI.NumberTheory.Langlands.WeightMonodromy.MT

