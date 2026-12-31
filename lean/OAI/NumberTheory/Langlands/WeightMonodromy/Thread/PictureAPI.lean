module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Picture

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open MT Analysis.Langlands.Square Filter Topology EN
open Bose (Body Band)

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}

@[expose]
def Input.Film (C : Input T G) {L : Lab finiteKit} (x : State G L)
    (F : ℝ → Panel T L) : Prop :=
  ∀ᶠ t in atTop, (F t).Valid C.M ∧ C.showPanel (F t) = warm x t ∧
    ∀ s, t ≤ s → (F s).pt C.M = LMS.flow (C.M.square _) ((F t).pt C.M) (s - t)

structure PictureLaw (C : Input T G) : Prop where
  rate (A : Lab finiteKit) : G.rate A = logCard A

  show_gate {A B} {x : Panel T A} (hx : x.Valid C.M) (e : A.Gate B) :
    C.showPanel (x.gate e) = push e (C.showPanel x)
  show_prod {A B} {x : Panel T A} {y : Panel T B} (hx : x.Valid C.M) (hy : y.Valid C.M) :
    C.showPanel (x.prod y) = C.showPanel x ⊗ₑ C.showPanel y

  film_gate {A B} {x : State G A} {F} (hx : C.Film x F) (e : A.Gate B) :
    C.Film (push e x) (fun t => (F t).gate e)
  film_prod {A B} {x : State G A} {y : State G B} {F H}
      (hx : C.Film x F) (hy : C.Film y H) :
    C.Film (x ⊗ₑ y) (fun t => (F t).prod (H t))
  film_metric {A} {x y : State G A} {F H} (hx : C.Film x F) (hy : C.Film y H) :
    Tendsto (fun t => dist ((F t).pt C.M) ((H t).pt C.M) ^ 2 / area) atTop
      (𝓝 (dist x y ^ 2))

  lens_zero (L : Lab finiteKit) : C.lens L 0 = 0
  lens_gate {A B : Lab finiteKit} (e : A.Gate B) {p} (hp : IsTap p) :
    push e (C.lens A p) = C.lens B p
  lens_prod (A B : Lab finiteKit) {p} (hp : IsTap p) :
    C.lens (A.prod B) p = C.lens A p ⊗ₑ C.lens B p
  zero {ι : Type} [Fintype ι] (L : Lab finiteKit) {p} (hp : IsTap p)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y) :
    C.picture L p 0 y = C.lens L p

  warm_picture {ι : Type} [Fintype ι] (L : Lab finiteKit) {p} (hp : IsTap p)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y) {g : ι → Image}
      (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I) (t : ℝ) :
    warm (C.picture L p g y) t = C.picture L (fun a => p a + t) g y

  metric {ι : Type} [Fintype ι] (L : Lab finiteKit)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y)
      {p p'} (hp : IsTap p) (hp' : IsTap p') {g g' : ι → Image}
      (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I ∧ Mask (g' i) I) :
    dist (C.picture L p g y) (C.picture L p' g' y) ^ 2 =
      logCard L * (∫ a, (p a - p' a) ^ 2 ∂ω) +
        ∑ i, crossEnergy (p - p') (g i - g' i)

  realized {ι : Type} [Fintype ι] (L : Lab finiteKit)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y)
      {p t B} (hp : IsTap p) (hB : Realized p t B)
      {g : ι → Image} {f : ι → ℂ → ℝ}
      (hf : ∀ i, ∃ a, Band a (q*a) (f i))
      (hg : ∀ i, shadow (f i) =ᵐ[rays] g i) :
    warm (C.picture L p g y) t = C.showPanel (T.sensor L B f y)
  film {ι : Type} [Fintype ι] (L : Lab finiteKit)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y)
      {p} (hp : IsTap p) {B : ℝ → Body} (hB : ∀ᶠ t in atTop, Realized p t (B t))
      {g : ι → Image} {f : ι → ℂ → ℝ}
      (hf : ∀ i, ∃ a, Band a (q*a) (f i))
      (hg : ∀ i, shadow (f i) =ᵐ[rays] g i) :
    C.Film (C.picture L p g y) (fun t => T.sensor L (B t) f y)

  tends {ι : Type} [Fintype ι] (L : Lab finiteKit)
      {y : T.Tag → ι → L → K} {q} (hy : T.Fresh q y)
      {p} (hp : IsTap p) {ps : ℕ → Profile} (hps : ∀ n, IsTap (ps n))
      (pb : ∃ c, ∀ n a, a ∈ arc → |ps n a| ≤ c)
      (pc : ∀ᵐ a ∂ω, Tendsto (fun n => ps n a) atTop (𝓝 (p a)))
      {g : ι → Image} {gs : ℕ → ι → Image}
      (hg : ∀ i, ∃ I, Narrow (Real.log q) I ∧ Mask (g i) I ∧ ∀ n, Mask (gs n i) I)
      (gb : ∀ i, ∃ c, ∀ n, TopLE (gs n i) c)
      (gc : ∀ i, ∀ᵐ x ∂rays, Tendsto (fun n => gs n i x) atTop (𝓝 (g i x))) :
    Tendsto (fun n => C.picture L (ps n) (gs n) y) atTop (𝓝 (C.picture L p g y))

class PictureAPI : Prop where
  law : ∀ {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
    (C : Input T G), PictureLaw C
  body_poly {K : Type} [Field K] {T : Thermal K} (M : Model T)
      (L : Lab finiteKit) (B : Body) :
    (T.body L B).pt M = M.poly (register (replica L)) B

  sensor_flow {K : Type} [Field K] {T : Thermal K} (M : Model T)
      {ι : Type} [Fintype ι] (L : Lab finiteKit) {y : T.Tag → ι → L → K}
      {q} (hy : T.Fresh q y) (B : Body) {f : ι → ℂ → ℝ}
      (hf : ∀ i, ∃ a, Band a (q*a) (f i))
      {t : ℝ} (ht : 0 ≤ t) :
    LMS.flow (M.square _) ((T.sensor L B f y).pt M) t =
      (T.sensor L (B + Body.square t) f y).pt M

alias Input.pictureLaw := PictureAPI.law

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
