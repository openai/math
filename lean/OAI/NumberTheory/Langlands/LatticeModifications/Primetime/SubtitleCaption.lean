module

public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Caption
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Theater
public import OAI.NumberTheory.Langlands.LatticeModifications.Primetime.Blend
public import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Layers
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Accord

/-!
# Caption lemmas at Delta, and Bare clearance transfer

Uses universal realization of Delta over complete ranked limits (just the
CI case).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Primetime

set_option autoImplicit false

open Cuisine PIT Supply Cube Filter
open scoped Ac Topology Wage

class DeltaCI : Prop where
  assemble {I : Type} {U : UFrame I} [U.CI] {M : Machine I}
    [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
    {r : Recipe U p Z} {q : Qty} {a : Batch M.N} {μ : Z → ℝ}
    (h : Revenue (r.k q a) μ) (z : Z) :
    Assembly z (r.k q a) μ (collect z (r.k q a)).β

section

variable {I : Type} {U : UFrame I} {C : Ac.{0}} {D : I → Ac.{0}}
  [Abel C] [Measured C] [∀ i, Abel (D i)] [∀ i, Measured (D i)]
  [Serre.Available.{0}] {p : Screen U C D}

theorem Title.top {X : C} {x : ∀ i, D i} (a : Title p X x) : a.Glyph ⊤ (fun _ => ⊤) := by
  unfold Title.Glyph
  rw [AF.atSub_top, ULPlan.sub_top]

private theorem noGap {n : ℕ} {X : Vtx n → C} {x : Vtx n → ∀ i, D i}
    {f : ∀ v w, Edge v w → Mor (X v) (X w)}
    (a : ∀ v, Title p (X v) (x v))
    (g : ∀ v w, Edge v w → ∀ i, Mor (x v i) (x w i))
    (line : ∀ v w e, (a v).Line (a w) (f v w e) (g v w e))
    (zero : ∀ᶠ i in U.f, NoGap (fun v => x v i) (fun v w e => g v w e i)) :
    NoGap X f := by
  intro k
  refine clears a line (fun v => (a v).top) (fun v => (a v).bot) k
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [zero] with i hi
  exact ((len_faithful _).eq_zero.mpr ((LayerTest.iff_gap k).mp (hi k))).symm

end

section

variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type}
  {V : ∀ j, UFrame (N j)}
  (π : (W.bind V).Reindex U) {M : Machine I} {n : ℕ}
variable [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
  (r : Recipe U p Z)
  (s : ∀ j, Recipe (V j) ((sample π).lamp p j) Z)

namespace Caption

variable {π r s} {q q' : Qty} {a a' : Batch M.N}

abbrev title (h : Caption π r s q a) :
    Title (theater π (fun i => (p i).H)) (meal U p a)
      (fun j => meal (V j) ((sample π).lamp p j) (snippet π a j)) :=
  card π _ h.fits

theorem mask (h : Caption π r s q a) (z : Z) :
    h.title.Glyph (r.k q a z) (fun j => (s j).k q (snippet π a j) z) :=
  (card_glyph_iff π (fun i => (p i).H) h.fits _ _).mpr (h.masks z)

theorem line (h : Caption π r s q a) (k : Caption π r s q' a') (f : Tape M a a') :
    h.title.Line k.title (mealMap U p f)
      (fun j => mealMap (V j) ((sample π).lamp p j) (snipTape π f j)) :=
  card_map π (fun i => (p i).H) (f.map p) h.fits k.fits

variable [DeltaCI] [U.CI]

def blend (h : Caption π r s q a) (z : Z) :
    Blend h.title z (r.k q a) (fun j => (s j).k q (snippet π a j)) :=
  Classical.choice <| by
    obtain ⟨μ, ν, rev, rows, cost⟩ := h.charged
    let := theater_complete π (fun i => (p i).H)
    refine has_blend rev (DeltaCI.assemble rev z) ?_ (cost z) h.mask
    filter_upwards [rows] with j hj
    have : (V j).CI := hj.1
    exact ⟨inferInstance, hj.2, DeltaCI.assemble hj.2 z⟩

end Caption

end

theorem caption_of_delta [DeltaCI] : CaptionAPI := by
  constructor
  intro I J U W N V π M n _ p Z _ r s _ B x b wide wides h g
  constructor
  · intro v w e
    refine ⟨fun z => ?_, le_top⟩
    exact (((h v).line (h w) (B.edge v w e)).push ((h v).mask z)).le ((h w).mask z)
      (g.mono fun _ gj => (gj.edges v w e).sends z)
  intro z
  refine noGap (fun v => ((h v).blend z).delta)
    (fun v w e j => ((s j).wage (wides j)).map z (x v) (b v) (x w) (b w)
      ((snipBox π B j).edge v w e)) ?_ (g.mono fun _ gj => gj.clears z)
  intro v w e
  exact ((h v).blend z).line_act ((h w).blend z)
    ((h v).line (h w) (B.edge v w e))
    (g.mono fun _ gj => (gj.edges v w e).sends)

variable {I J : Type} {U : UFrame I} {W : UFrame J} {N : J → Type}
  {V : ∀ j, UFrame (N j)}
  (π : (W.bind V).Reindex U) {M : Machine I} {n : ℕ}
variable [Serre.Available.{0}] {p : Lamps M} {Z : Type} [GeneralizedBooleanAlgebra Z]
  (r : Recipe U p Z)
  (s : ∀ j, Recipe (V j) ((sample π).lamp p j) Z)
variable [DeltaCI] [U.CI] (z : Z) (x : Qty) (a : Batch M.N)

/-- Spot declaration, for arbitrary specified row cuts on the assembled Delta. -/
def spot (t : ∀ j, Sb ((s j).total z x (snippet π a j)).obj) :
    Sb (r.total z x a).obj :=
  Classical.epsilon fun S => ∀ h : Caption π r s x a, (h.blend z).delta.Glyph S t

theorem spot_spec (inj : Function.Injective π)
    (t : ∀ j, Sb ((s j).total z x (snippet π a j)).obj)
    (h : Caption π r s x a) :
    (h.blend z).delta.Glyph (spot π r s z x a t) t := by
  have ok : ∃ S, ∀ h : Caption π r s x a, (h.blend z).delta.Glyph S t := by
    obtain ⟨S,g⟩ := (h.blend z).delta.choose_glyph
      (theater_saturated π (fun i => (p i).H) inj) t
    exact ⟨S, fun _ => g⟩
  exact Classical.epsilon_spec ok h

variable {π z x a}

theorem spot_covers
    (w : Wage U p Z) (v : ∀ j, Wage (V j) ((sample π).lamp p j) Z)
    (b : ℚ) (h : Caption π w.recipe (fun j => (v j).recipe) x a)
    (g : h.title.Glyph (w.cut x b a) (fun j => (v j).cut x b (snippet π a j)))
    {S : Sb (w.recipe.total z x a).obj}
    (hs : (h.blend z).delta.Glyph S (fun j => (v j).share z x b (snippet π a j))) :
    w.share z x b a ≤ S := by
  obtain ⟨_,_,_,rows,_⟩ := h.charged
  rw [Wage.share_eq, spread]
  refine iSup_le fun i => ?_
  refine (((h.blend z).lines i).push g).le hs ?_
  filter_upwards [rows] with j hj
  have : (V j).CI := hj.1
  rw [Wage.share_eq, spread]
  exact le_iSup (fun i => (((v j).recipe.total z x (snippet π a j)).β i).push
    ((v j).cut x b (snippet π a j))) i

end OAI.NumberTheory.Langlands.LatticeModifications.Primetime
