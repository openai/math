module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterTemperatures
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ThermalPermutations
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace

/-!
# Thermal lookup bound in Room

The one-cloud bound from D.Toll passes freely to replica-completed
systems. Here specialized to poses on reels, yielding bounds used for
both old and fresh systems. Applies also if the input comes by putting
a suitable state from an earlier wire system.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel Topology
open scoped Alphabet

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]

/-! ## Testing closed conditions -/

lemma paint_test {A : Reel F.sea.Reg}
    (P : F.room A → Prop) (c : IsClosed {p | P p})
    (h : ∀ᶠ n in atTop, ∀ x p, F.Paint n x p → P p)
    (p : F.room A) : P p := by
  refine c.mem_of_tendsto (model_render p).tendsto ?_
  filter_upwards [h, eventually_ge_atTop A.birth] with n t a
  rw [place_of_le a]
  exact t _ _ ((F.sea.lim_rep _).portray _)

lemma paint_test₂ {A B : Reel F.sea.Reg}
    (P : F.room A → F.room B → Prop)
    (c : IsClosed {p : F.room A × F.room B | P p.1 p.2})
    (h : ∀ᶠ n in atTop, ∀ x y p q, F.Paint n x p → F.Paint n y q → P p q)
    (p : F.room A) (q : F.room B) : P p q := by
  refine c.mem_of_tendsto ((model_render p).tendsto.prodMk_nhds (model_render q).tendsto) ?_
  filter_upwards [h, eventually_ge_atTop A.birth, eventually_ge_atTop B.birth] with n t a b
  rw [place_of_le a, place_of_le b]
  exact t _ _ _ _ ((F.sea.lim_rep _).portray _) ((F.sea.lim_rep _).portray _)

/-! ## A zipped displacement -/

namespace ReferenceChoice

variable {F} (H : F.ReferenceChoice)
variable {X Y : Type} [Alphabet X] [Alphabet Y]

abbrev row (X : Type) [Alphabet X] := H.wrap.obj X

def drag (x : F.room (H.row X)) (y : F.room (H.row Y)) (e : Equiv.Perm (X × Y)) : ℝ :=
  dist (run (H.wrap.map e) (run (H.wrap.zip X Y) (x ⊠ y))) (run (H.wrap.zip X Y) (x ⊠ y))

lemma continuous_drag (y : F.room (H.row Y)) (e : Equiv.Perm (X × Y)) :
    Continuous (fun x => H.drag x y e) := by
  unfold drag
  fun_prop

lemma strict_zip (A B : Type) [Alphabet A] [Alphabet B] : Strict (H.wrap.zip A B) :=
  H.zip_strict (x := H.alpha A) (y := H.alpha B) (z := H.alpha _)

lemma strict_map (e : X ≃ Y) : Strict (H.wrap.map e) :=
  H.map_strict (x := H.alpha X) (y := H.alpha Y) (e := e)

lemma lim_drag {n : ℕ}
    {x : F.room (H.row X)} {y : F.room (H.row Y)}
    {xs : F.J → Dome F.C F.Bin (F.page n X)} {ys : F.J → Dome F.C F.Bin (F.page n Y)}
    (hx : F.Paint n xs x) (hy : F.Paint n ys y)
    (e : Equiv.Perm (X × Y)) :
    Tendsto (fun j =>
      dist (run (F.mapG n e) (run (F.zipG n X Y) (xs j ⊠ ys j)))
        (run (F.zipG n X Y) (xs j ⊠ ys j)) / F.unit n)
      F.u (𝓝 (H.drag x y e)) := by
  have p := (hx.pack hy).act (g := H.wrap.zip X Y) (H.strict_zip X Y) (Nat.zero_le n)
  exact (p.act (g := H.wrap.map e) (H.strict_map e) (Nat.zero_le n)).dist p

lemma lim_drag_key {n : ℕ}
    {x : F.room (H.row X)} {y : F.room (H.row Y)}
    {xs : F.J → Dome F.C F.Bin (F.page n X)} {ys : F.J → Dome F.C F.Bin (F.page n Y)}
    (hx : F.Paint n xs x) (hy : F.Paint n ys y)
    (f : X → Equiv.Perm Y) :
    Tendsto (fun j =>
      dist (run (F.keyG n f) (xs j ⊠ ys j)) (xs j ⊠ ys j) / F.unit n)
      F.u (𝓝 (H.drag x y (byKey f))) := by
  have k : F.zipG n X Y ⨟ F.mapG n (byKey f) = F.keyG n f ⨟ F.zipG n X Y := by
    unfold zipG mapG keyG
    hatch!
    intros; rfl
  refine (H.lim_drag hx hy (byKey f)).congr fun j => ?_
  rw [← run_seq, k, run_seq, dist_run]

variable [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation] {Z : Type} [Alphabet Z] [AddCommGroup Z]

/-- Uniform thermal lookup on any row-reel family. The compared anchors
`y`, `z` must be GHZs at the same temperatures, as seen at common stages.
The controlling factor `x` can be arbitrary. -/
lemma lookup {y : F.room (H.row Y)} {z : F.room (H.row Z)}
    (b t : F.J → ℝ) (ht : ∀ᶠ j in (F.u : Filter F.J), b j ≤ t j)
    (hy : ∀ n, F.Paint n (fun j => F.flask n Y (b j) (t j)) y)
    (hz : ∀ n, F.Paint n (fun j => F.flask n Z (b j) (t j)) z)
    (x : F.room (H.row X)) (g : X → Z) (f : Z → Equiv.Perm Y) :
    H.drag x y (byKey (f ∘ g)) ≤ 8 * H.drag x z (shear g) := by
  refine F.paint_test (fun x => H.drag x y _ ≤ 8 * H.drag x z _) (isClosed_le (H.continuous_drag ..)
    (continuous_const.mul (H.continuous_drag ..))) (.of_forall fun n xs x hx => ?_) x
  refine le_of_tendsto_of_tendsto (H.lim_drag_key hx (hy n) (f ∘ g))
    ((H.lim_drag_key hx (hz n) (fun a => Equiv.subRight (g a))).const_mul _) ?_
  filter_upwards [ht] with j hj
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (F.unit_pos n).le
  exact (Dome.skein _ _ F.allows_digit).lookup (X := F.page n X)
    (xs j) (F.sites n) (fun _ k l => g (k l)) (F.k_mono hj) f

end ReferenceChoice

/-! ## Young and old -/

variable [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation] {Z : Type} [Alphabet Z] [AddCommGroup Z]
variable {X Y : Type} [Alphabet X] [Alphabet Y]

lemma lookup_tile {b t : ℝ} (h : b ≤ t)
    (x : F.room (F.fresh X)) (g : X → Z) (f : Z → Equiv.Perm Y) :
    F.cool.drag x (F.tile Y b t) (byKey (f ∘ g)) ≤
      8 * F.cool.drag x (F.tile Z b t) (shear g) :=
  F.cool.lookup (fun _ => b) (fun _ => t) (.of_forall fun _ => h)
    (fun n => F.paint_tile Y n b t) (fun n => F.paint_tile Z n b t) x g f

lemma lookup_beam (t : ℝ)
    (x : F.room (F.old X)) (g : X → Z) (f : Z → Equiv.Perm Y) :
    F.umber.drag x (F.beam Y t) (byKey (f ∘ g)) ≤
      8 * F.umber.drag x (F.beam Z t) (shear g) :=
  F.umber.lookup F.bottom (fun _ => t) (F.bottom_le t)
    (fun n => F.paint_beam Y n t) (fun n => F.paint_beam Z n t) x g f

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
