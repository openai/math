module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Kronecker.WkKronecker
public import OAI.NumberTheory.Langlands.LatticeModifications.Lifting.Wk.Rotate
public import OAI.NumberTheory.Langlands.BiproDefs

/-!
# The local deformation chart
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

namespace Wk

theorem app_sum {A C H : Ac.{0}} [Tensor A] {S : ActionA C A} {T : ActionA H A}
    {ι : Type} {F G : Wk S T} (s : Finset ι) (f : ι → Mor F G) (X : C) :
    app (∑ i ∈ s, f i) X = ∑ i ∈ s, app (f i) X :=
  (eval X).map_sum s f

end Wk

namespace Deform

open ActionA Wk Kronecker

variable {A H : Ac.{0}} [Tensor A] {T : ActionA H A} {ι : Type}

abbrev J (A : Ac.{0}) [Tensor A] (ι : Type) := action (ι := ι) (regular A)

section
variable [Fintype ι]

/-- The matrix ∑ Dᵢ yᵢ on the Kronecker shape. -/
def combine {F : Strict T} {R : Wk (J A ι) T} (y : ι → Mor R (tail F)) :
    Mor R (head F) :=
  ∑ i, y i ≫ₐ link F i

theorem app_combine {F : Strict T} {R : Wk (J A ι) T} (y : ι → Mor R (tail F)) (D) :
    app (combine y) D = ∑ i, app (y i) D ≫ₐ (af F).map (edge D i) :=
  app_sum ..

/-- The matrix ∑ Dᵢ aᵢ. -/
def pencil {F G : Strict T} (a : ι → Mor F G) :
    Mor (tail (ι := ι) F) (head G) :=
  combine (fun i => tail.map (a i))

theorem app_pencil {F G : Strict T} (a : ι → Mor F G) (D) :
    app (pencil a) D = ∑ i, app (a i) (src D) ≫ₐ (af G).map (edge D i) :=
  app_combine ..

end

variable [Abel H]

/-- Kernel-cokernel data on the Kronecker shape. -/
structure Frame (ι : Type) [Fintype ι] (T : ActionA H A) where
  F : Strict T
  G : Strict T
  f : ι → Mor F F
  g : ι → Mor G G
  P : Wk (J A ι) T
  Q : Wk (J A ι) T
  i : Mor P (tail F)
  q : Mor (head G) Q
  mono : ∀ D, (app i D).Monic
  ker : ∀ D, ExactA (app i D) (app (pencil f) D)
  epi : ∀ D, (app q D).Epic
  coker : ∀ D, ExactA (app (pencil g) D) (app q D)
  d : Mor P Q

/-- The relation used to purify the deformation. -/
structure Chart (ι : Type) [Fintype ι] (T : ActionA H A) extends Frame ι T where
  R : Wk (J A ι) T
  p : Mor R P
  y : ι → Mor R (tail G)
  comm : p ≫ₐ d = combine y ≫ₐ q

variable [Fintype ι]

def Chart.Pure (c : Chart ι T) : Prop :=
  ∀ {D D'} (u : Mor D D') (x), (af c.P).map u x = 0 →
    ∃ r, app c.p D r = x ∧ (af c.R).map u r = 0

variable [Measured H]

def Frame.mass (c : Frame ι T) : ℝ :=
  len H (af c.F (tUnit A)) + len H (af c.G (tUnit A))

def Frame.rk (c : Frame ι T) (D : cat A ι) : ℝ :=
  (len H).rk (app (pencil c.f) D) +
  (len H).rk (app (pencil c.g) D) +
  (len H).rk (app c.d D)

end Deform
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
