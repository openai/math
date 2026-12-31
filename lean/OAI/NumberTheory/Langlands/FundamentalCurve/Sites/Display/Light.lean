module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SitesSite
public import OAI.NumberTheory.Langlands.Hyper.Color
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions

/-!
# Connectedness via functions on the display
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display

open CategoryTheory Hyper

variable {k : Type} [Field k] {D : Display k}

/-- Nonempty, with only constant global functions. -/
structure Light (D : Display k) : Prop where
  exists_test : ∃ X : D.Test, Nontrivial X.base.unop
  const (f : ∀ X : D.Test, X.base.unop)
    (nat : ∀ {X Y} (u : X ⟶ Y), coeff (baseMap u) (f Y) = f X) :
    ∃ t : k, ∀ X, f X = algebraMap k _ t

variable [IsSite D]

private lemma function_ext {X : D.Test} {a b : X.base.unop}
    (h : Loc D.J (X := X) fun _ u => coeff (baseMap u) a = coeff (baseMap u) b) : a = b :=
  Locally.eq D.isSheaf_functions (Locally.of_sieve h.choose_spec.1 h.choose_spec.2)

lemma live_iff (X : D.Test) : Live D.J X ↔ Nontrivial X.base.unop := by
  constructor
  · intro h
    by_contra! ne
    have t : Locally X (fun _ _ => False) := .of_empty
    exact h ⟨_, t, fun _ _ => Locally.holds⟩
  · intro h he
    exact zero_ne_one (α := X.base.unop) (function_ext (he.mono (fun _ _ => False.elim)))

variable {B : Type} (d : Coloring D.J (fun _ _ _ => (_root_.id : B → B)))

private lemma fillColor (t : B → k) (X : D.Test) :
    ∃ x : X.base.unop, ∀ {Y} (u : Y ⟶ X) (b), d.color Y b →
      coeff (baseMap u) x = algebraMap k _ (t b) := by
  let S : Sieve X :=
    { arrows := fun Y _ => ∃ b, d.color Y b
      downward_closed := fun {Y _ _} h v => ⟨_, d.restrict v h.choose_spec⟩ }
  have hs : S ∈ D.J X := by
    obtain ⟨_,h,e⟩ := d.seen X
    exact D.J.superset_covering (fun _ u => e u) h
  let b {Y} (u : Y ⟶ X) (h : S u) := h.choose
  let y : Presieve.FamilyOfElements (D.pullBase (functionsBase k)) S.arrows :=
    fun {Y} u h => algebraMap k Y.base.unop (t (b u h))
  have val {Y} (u : Y ⟶ X) hu c (hc : d.color Y c) :
      (y u hu : Y.base.unop) = algebraMap k Y.base.unop (t c) := by
    cases subsingleton_or_nontrivial (Y.base.unop) with
    | inl h => exact h.allEq _ _
    | inr h =>
      rw [d.unique ((live_iff _).mpr h) hc hu.choose_spec]
  have hy : y.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro Y Z u v hu
    exact (val (v ≫ u) (S.downward_closed hu _) _ (d.restrict v hu.choose_spec)).trans
      ((coeff (baseMap v)).commutes _).symm
  obtain ⟨x,hx,-⟩ := (isSheaf_iff_isSheaf_of_type ..).mp D.isSheaf_functions S hs y hy
  exact ⟨x, fun u c hc => (hx u ⟨_,hc⟩).trans (val u ⟨_,hc⟩ _ hc)⟩

lemma Light.whole (h : Light D) : Whole D.J := by
  classical
  obtain ⟨X, hx⟩ := h.exists_test
  rw [← live_iff] at hx
  refine ⟨⟨X,hx⟩, fun {B} d => ?_⟩
  obtain ⟨Y,hy,_,b,hb⟩ := hx.stage (d.seen X)
  let t : B → k := fun c => if c = b then 1 else 0
  choose f hf using fillColor d t
  have nat {X Y} (u : X ⟶ Y) : coeff (baseMap u) (f Y) = f X := by
    refine function_ext ((d.seen X).mono ?_)
    rintro Z v ⟨c,hc⟩
    have e := hf Y (v ≫ u) _ hc
    rw [baseMap_comp] at e
    exact e.trans (hf X v _ hc).symm
  obtain ⟨z,hz⟩ := h.const f nat
  have e {X} (hx : Live D.J X) c (hc : d.color X c) : z = t c := by
    have := (live_iff _).mp hx
    apply (algebraMap k X.base.unop).injective
    rw [← hz]
    have e := hf X (𝟙 X) _ hc
    rw [baseMap_id] at e
    exact e
  refine ⟨b, fun X c hx hc => ?_⟩
  by_contra ne
  simpa [t,ne] using (e hy b hb).symm.trans (e hx _ hc)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Display
