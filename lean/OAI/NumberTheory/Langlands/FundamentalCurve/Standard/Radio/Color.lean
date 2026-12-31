module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio.Hue

/-!
# Pointed Galois sign reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio

open CategoryTheory Sites Shape

open Canvas
variable {k l : Type} [Field k] [Field l] {C : Canvas l} [GalCompact C.K]
variable {F : Type} [Field F] [NumberField F] {η : ClosureHom ℚ F}
variable {I : Cof} (a : C.Has (KF C.K η) (right I))
variable {D : Clock k} {T : Type} {P : Sheet D.floor T}

/-- Reading of monodromy on a polarization, on the fiber above the
pointed sheet (identity embedding). Forget time. -/
abbrev Color (F : Type) [Field F] (D : Clock k) (P : Sheet D.floor T) :=
  Tint (P.pull D.deck.incl) → AbsGal F → ℂ

variable (L : Hue D (C.Band (right I))) (u : Knot (L.temp.push a.sheets) P)

/-- Read color via the identification by finite covers. The double cover
is identified with a sheeting over `a`: polarization in those coordinates
as well. The Galois reading acts on the two points of the fiber. -/
def Parses (μ : Color F D P) : Prop :=
  ∀ A, ∀ ν, ∀ g : Polar a.sheets ν,
    Tint.KnotOver (u.view D.deck.incl.view) (sky L.cold g) A →
    ∀ τ, C.Services ν τ → ∀ x,
      μ A x = polarity τ (η.galMap x) (↑(1 : C.K))
theorem parses [Finite T] (c : C.Census) (s : L.Sound) :
    ∃! μ, Parses a L u μ := by
  obtain ⟨σ,hσ,-⟩ := c.read a.sheets
  have polar {ν τ} (g : Polar a.sheets ν) (r : C.Services ν τ) : Polar σ τ :=
    ⟨(c.arrows _ r hσ).mpr g.proj,(c.arrows _ r r).mpr g.swap⟩
  choose ν g q using rainbow s.cold (u.view D.deck.incl.view)
  choose τ r using fun A => (c.read (ν A)).exists
  refine ⟨fun A x => polarity (τ A) (η.galMap x) (↑(1 : C.K)),?_,?_⟩
  · intro A ν' g' q' τ' r' x
    obtain ⟨w,hw,b,f⟩ := same_stars s.cold (q A).some q'
    exact same_color (polar (g A) (r A)) (polar g' r')
      ((c.arrows _ (r A) r').mpr hw) b f (((c.model η a hσ).2 _).mpr ⟨_,rfl⟩)
  · intro μ h
    funext A x
    exact h _ _ _ (q A).some _ (r A) x

/-- Required value for a timed polarization. -/
def Flash (μ : Color F D P) (χ : AbsGal F →ₜ* ℂ) (A : Tint P) : Prop :=
  ∀ x, μ (Tint.pull (A := A) D.deck.incl) x = χ x

theorem lit_from (χ : AbsGal F →ₜ* ℂ) (r : PolarCard a χ)
    {μ} (h : Parses a L u μ) :
    ∃ A, Flash μ χ A := by
  obtain ⟨A,⟨q⟩⟩ := Tint.change (sky L.temp r.polar) u
  exact ⟨A,fun x => (h _ _ r.polar (q.pull D.deck.incl) _ r.read x).trans (r.realizes x)⟩

theorem flashes [Finite T] (c : C.Census) (s : L.Sound) {μ} (h : Parses a L u μ)
    {χ : AbsGal F →ₜ* ℂ} {A : Tint P} (f : Flash μ χ A) :
    ∃ r : PolarCard a χ, Aligned u (r.timed.bundle L) A.line := by
  obtain ⟨ν,g,⟨q⟩⟩ := s.rain u A
  obtain ⟨τ,r,-⟩ := c.read ν
  exact ⟨⟨_,_,r,g,fun x => (h _ _ g (q.pull D.deck.incl) _ r x).symm.trans (f x)⟩,q.line⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Radio
