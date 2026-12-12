module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitCenters
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# CircleInterpolant

A test loop assembled from finitely many inputs by the `patch`
operation. Its `shade` is the W center, an operation of finite
arity (here we allow index sets larger than support). Reduces
checking a W embedding to finite tests and passes through
iterated limits used for *Arithmetic estimates* realization of comparisons of
recentered states, including disks.

Adapts arguments of `Schanuel.CAT.LoopApprox` and `Schanuel.CAT.LimitCenters`
and OAI.NumberTheory.Transcendence PeriodBounds MetricCompletion.Screen.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel CAT Filter
open scoped unitInterval Topology

inductive CircleInterpolant (α : Type*) where
  | seed (a : α)
  | mix (left right : CircleInterpolant α) (t : C(Circle, I))

namespace CircleInterpolant

variable {α : Type*} {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Space X] [Space Y]

def palette (x : α → X) : CircleInterpolant α → C(Circle, X)
  | .seed a => .const _ (x a)
  | .mix p q t => patch (palette x p) (palette x q) t

theorem dense_palette : DenseRange (palette (id : X → X)) := fun u =>
  patch_dense (by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ t
    exact ⟨mix p q t, by rw [palette]⟩)
    u fun z => subset_closure ⟨seed (u z), by rw [palette]; rfl⟩

@[fun_prop]
lemma continuous_palette (p : CircleInterpolant α) : Continuous (fun x : α → X => palette x p) := by
  induction p with
  | seed => simp only [palette]; fun_prop
  | mix p q t ip iq =>
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    simp only [palette, patch, ContinuousMap.coe_mk]
    fun_prop

lemma map_palette {f : X → Y} {r : ℝ} (h : ∀ x y, dist (f x) (f y) = r * dist x y)
    (p : CircleInterpolant α) (x : α → X) (z : Circle) :
    f (p.palette x z) = p.palette (f ∘ x) z := by
  induction p with
  | seed => rw [palette, palette]; rfl
  | mix _ _ _ ip iq =>
    simp only [palette, patch, ContinuousMap.coe_mk, ← ip, ← iq]
    apply eq_chord <;> simp [h, mul_left_comm]

variable [WSpace X] [WSpace Y]

def shade (p : CircleInterpolant α) (x : α → X) : X := wCenter (p.palette x)

@[fun_prop]
lemma continuous_shade (p : CircleInterpolant α) : Continuous (p.shade (X := X)) :=
  continuous_wCenter.comp p.continuous_palette

lemma map_shade {f : X → Y} (w : WMap f) {r : ℝ} (h : ∀ x y, dist (f x) (f y) = r * dist x y)
    (p : CircleInterpolant α) (x : α → X) :
    f (p.shade x) = p.shade (f ∘ x) :=
  w.map _ _ (map_palette h p x)

lemma wMap {f : X → Y} (hf : Isometry f)
    (e : ∀ p : CircleInterpolant X, f (p.shade id) = p.shade f) :
    WMap f := by
  let g : C(X,Y) := ⟨f, hf.continuous⟩
  refine ⟨hf.continuous, fun u v eqn => ?_⟩
  rw [show v = g.comp u from ContinuousMap.ext (fun z => (eqn z).symm)]
  have cl : IsClosed {u | g (wCenter u) = wCenter (g.comp u)} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal ?_ cl (dense_palette u)
  rintro _ ⟨p,rfl⟩
  rw [Set.mem_ofPred_eq]
  rw [show g.comp (p.palette id) = p.palette f from ContinuousMap.ext
    (map_palette (r := 1) (f := f) (by simp [hf.dist_eq]) p id)]
  exact e p

variable {ι : Type*} {Z : ι → Type*} [∀ i, MetricSpace (Z i)]
  [∀ i, Space (Z i)] [∀ i, WSpace (Z i)]

lemma eventually_shade {l : Filter ι} (p : CircleInterpolant α)
    {x y : ∀ i, α → Z i} (h : ∀ a, ∀ᶠ i in l, x i a = y i a) :
    ∀ᶠ i in l, p.shade (x i) = p.shade (y i) := by
  suffices ∀ᶠ i in l, p.palette (x i) = p.palette (y i) from
    this.mono fun _ e => congrArg wCenter e
  induction p with
  | seed a =>
    filter_upwards [h a] with i hi
    rw [palette, palette, hi]
  | mix _ _ _ ip iq =>
    filter_upwards [ip, iq] with i a b
    rw [palette, palette, a, b]

lemma shade_lim {U : Ultrafilter ι} [UL.Free U] {o : ∀ i, Z i} (p : CircleInterpolant α)
    {x : ∀ i, α → Z i} {a : α → UL U o}
    (h : ∀ t, UL.Lim (fun i => x i t) (a t)) :
    UL.Lim (fun i => p.shade (x i)) (p.shade a) := by
  refine UL.LimC.wCenter (u := fun i => p.palette (x i)) (a := p.palette a) ?_
  induction p with
  | seed t =>
    simp only [palette]
    exact (h t).limC_const
  | mix _ _ t ip iq =>
    simp only [palette]
    exact fun _ z e => (ip e).chord (iq e) ((t.continuous.tendsto z).comp e)

end CircleInterpolant
end OAI.NumberTheory.Transcendence.PeriodBounds
