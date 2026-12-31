module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Hush
import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Light

/-!
# Cycle classes off support
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper CompactlySupported

variable {k : Type} [Field k]

/-- The open of a patch. -/
def patchOff {D : Display k} (p : D.Patch) : Off D.Test where
  ok X := p.on X = ⊤
  res u h := by rw [← p.map u,h]; rfl

variable [Points k] {G : Ground} {H : Harmonic G.K} (A : Album k G H)
  {P Q R : Permission G.Z} (h : P.Dvs G.Pt) (v : P.DvsC G.Pt)

/-- Complement of the profile's support. -/
def away : Off (A.D P).Test := patchOff ((A.U P).ord.patch ((A.U P).ord.support h))

def awayC : Off (A.D P).Test where
  ok X := (A.away v.re).ok X ∧ (A.away v.im).ok X
  res u p := ⟨Off.res _ u p.1, Off.res _ u p.2⟩

theorem quiet_away [HaveOmega k] : h ∈ A.quiet (A.away h) :=
  fun _ p => (Setup.presented_off_support p).lifted

theorem quietC_away [HaveOmega k] : v ∈ A.quietC (A.awayC v) :=
  ⟨fun _ e => A.quiet_away v.re _ e.1, fun _ e => A.quiet_away v.im _ e.2⟩

variable {X : (A.D P).Test} {Y : (A.D Q).Test}

/-- Support rules for unions and substitutions. -/
structure Shade : Prop where
  add {P : Permission G.Z} {h h' : P.Dvs G.Pt} {X : _} :
    (A.away h).ok X → (A.away h').ok X → (A.away (h+h')).ok X
  move {P Q : Permission G.Z} (f : P ⟶ Q) (X : _) {h : _} :
    (A.away h).ok ((A.shift f).obj X) → (A.away (G.divPull f h)).ok X

variable {A h v}

lemma away_of_fits {s} (hs : (A.U P).ord.Fits s h)
    (e : ((A.U P).ord.patch s).on X = ⊤) : (A.away h).ok X :=
  top_unique (e ▸ Orders.Law.patch_anti (self := (inferInstance : (A.U P).ord.Law)) hs X)

lemma away_zero (X : (A.D P).Test) : (A.away (P := P) 0).ok X :=
  away_of_fits (s := ⊥) (Orders.Fits.zero (L := (A.U P).ord))
    (by rw [Orders.Law.patch_bot (self := (inferInstance : (A.U P).ord.Law))]; rfl)

lemma away_smul (c : ℝ) (e : (A.away h).ok X) : (A.away (c • h)).ok X :=
  away_of_fits (((A.U P).ord.fits_support h).smul _) e

namespace Shade

open LinearAlgebra.Langlands

variable (r : A.Shade)

/-- Off support at a test. -/
def far (X : (A.D P).Test) : Submodule ℝ (P.Dvs G.Pt) where
  carrier := {h | (A.away h).ok X}
  zero_mem' := away_zero _
  add_mem' := r.add
  smul_mem' c _ := away_smul c

abbrev farC (X : (A.D P).Test) := Trial.complexSub (L := P.Dvs G.Pt) (r.far X)

include r

lemma away_move (f : P ⟶ Q) (g : Q.Dvs G.Pt) :
    (A.away g).pull (A.shift f).functor ≤ A.away (G.divPull f g) :=
  fun _ => r.move f _

lemma awayC_hop (j : A.Hop X Y) {g} (h : (A.awayC g).ok Y) :
    (A.awayC (P := P) (Complexif.map (E := Q.Dvs G.Pt) (F := P.Dvs G.Pt)
      (G.divPull j.f) g)).ok X := by
  obtain ⟨u,-⟩ := j.lift
  obtain ⟨r₁,r₂⟩ := (A.awayC g).res u h
  exact ⟨r.move _ _ r₁,r.move _ _ r₂⟩

lemma awayC_move (f : P ⟶ Q) (g : Q.DvsC G.Pt) :
    (A.awayC g).pull (A.shift f).functor ≤
      A.awayC (P := P) (Complexif.map (E := Q.Dvs G.Pt) (F := P.Dvs G.Pt) (G.divPull f) g) :=
  fun X => r.awayC_hop (.across f X)

variable {Γ Δ : Type} [Group Γ] [Group Δ] {p : A.Dance P Γ} {q : A.Dance Q Δ}
  {E : Twist Γ} {F : Twist Δ}

/-- Complement of support downstairs. -/
def clear (d : p.Div E) : Off p.site.Test where
  ok X := ∀ l, (A.awayC (d.val l)).ok (p.up X)
  res u h l := by
    rw [← d.prop (p.deck.tag u)]
    exact r.awayC_hop (p.hop u) (h (l.comp _))

lemma clear_iff {ι} (b : Module.Basis ι ℂ (E →L[ℂ] ℂ)) (d : p.Div E) (X) :
    (r.clear d).ok X ↔ ∀ i, (A.awayC (d.val (b i))).ok (p.up X) := by
  refine ⟨fun h i => h _,fun h l => ?_⟩
  have : ⊤ ≤ (r.farC (p.up X)).comap d.val := by
    rw [← b.span_eq]
    exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)
  exact this (show l ∈ (⊤ : Submodule ℂ _) from trivial)

lemma calm_clear [HaveOmega k] (d : p.Div E) : d ∈ p.calm E (r.clear d) :=
  fun l => A.quietC_mono
    (show (r.clear d).pull p.incl.functor ≤ A.awayC (d.val l) from fun _ e => e l)
    (A.quietC_away (d.val l))

lemma clear_div [G.DivPull] {b : p.Step q} {u : F →L[ℂ] E}
    (a : b.Allow u) (d : q.Div F) :
    (r.clear d).pull b.F.functor ≤ r.clear (Dance.Step.div a d) := by
  intro X h l
  rw [Dance.Step.div_val]
  exact r.awayC_hop (b.along X) (h (l.comp _))

end Shade

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
