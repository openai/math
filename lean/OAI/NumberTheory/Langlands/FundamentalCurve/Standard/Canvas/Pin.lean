module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Canvas.Audition
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Overlay.Leveling
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Family.GlobalSections

/-!
# Anchor the comparison to the unquotiented sheets
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

namespace Canvas

open CategoryTheory Sites Forms Via Shape Filter
open scoped Topology

variable {k : Type} [Field k] {C : Canvas k}

abbrev curtain (C : Canvas k) (i : Shape) :=
  (C.deck ⟨i⟩).deck.incl

abbrev unraise (X : C.sheet.total.Test) : C.span.total.Test :=
  (C.span.incl _).obj ((C.curtain _).obj X.data.fiber)

/-- Before taking deck quotients. -/
abbrev backcloth (U : C.Scorebook) : Songbook C.sheet where
  dec X := U.dec (unraise X)
  hom {X Y} f := by
    obtain ⟨g,e⟩ := Overlay.send_surjective C.deck (x := unraise X) (y := unraise Y) f
    erw [← e, Overlay.send_base C.deck g]
    exact U.hom g

abbrev backstage (U : C.Scorebook) (i : Shape) :=
  Songbook.node (backcloth U) (index C.K i)

/-- The comparisons on unquotiented sheets over left and middle;
the main section comparisons with coefficients agree with them componentwise. -/
structure Audition.Unmasked [Points k] {U : C.Scorebook} {L : C.Card}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {p : C.G.Z → H →L[ℂ] H}
    (D : Audition U L p) where
  solo {i} : ok i left → H ≃ₗ[ℂ] Γₘ (backstage U i).O
  converges {i} (hi) x y :
    (backstage U i).Converges (fun n => solo hi (x n)) (solo hi y) ↔ Tendsto x atTop (𝓝 y)
  movement {i j} (hi : ok i left) (hj : ok j left) (f : C.Arrow i j) x :
    (Songbook.mapping (backcloth U) f).gpull (solo hj x) = solo hi (p (C.label f) x)
  pull {i} (hi : ok i left) {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : C.Co ⟨i⟩ ι) (x : Sections U L ρ) (j X) :
    look ((C.curtain i).obj X) x j = (solo hi ((D.forms ρ x).val j)).app X

abbrev Solo (C : Canvas k) := C.sheet.obj (index C.K left)
abbrev spotlight (C : Canvas k) : C.Solo.Test := (C.stage left).origin
abbrev opening (U : C.Scorebook) := backstage U left

variable [Points k] {U : C.Scorebook} {L : C.Card}
    {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] {p : C.G.Z → H →L[ℂ] H}
    {D : Audition U L p}

/-- The same comparison on the left sheet as a given unary one. -/
structure Audition.Unmasked.Pinned (E : D.Unmasked)
    {F : Deco.Family C.Solo} (γ : H → Γₘ F.O) : Prop where
  family : opening U = F
  agrees (x : H) : HEq (E.solo (i := left) trivial x) (γ x)

private theorem omap_eq {R S : CommAlgCat.{0} k} {d : Deco R} {d' : Deco S}
    {f g} (a : d.Hom d' f) (b : d.Hom d' g) (e : f = g) x : a.omap x = b.omap x := by
  subst g; rfl

theorem extendSolo (tags : L.Tags) {i : Shape} (hi : ok i left)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : C.Co ⟨i⟩ ι) (x : Sections U L ρ) (j) (s : Γₘ (backstage U i).O)
    (h : look (C.chart _) x j = s.app (C.stage _).origin) (X) :
    look ((C.curtain i).obj X) x j = s.app X := by
  let f : X ⟶ (C.stage _).origin := Record.Chart.toChart X
  have c := warp_look x ((C.curtain i).map f)
  rw [warp.const _ (b := 1), mix_one] at c
  · rw [← c]
    refine (omap_eq ((Songbook.node U _).hom ((C.curtain i).map f)) ((backstage U i).hom f)
      (congrArg _ ((C.curtain i).base_map f)) _).trans ?_
    exact (congrArg ((backstage U i).hom f).omap h).trans (s.natural f)
  · intro q
    change (ρ ((L.label.T _).trans ((C.curtain i).map f) q)).val = _
    erw [tags.trans (i := ⟨i⟩) hi, (C.deck _).deck.tag_incl]
    simp

end Canvas
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
