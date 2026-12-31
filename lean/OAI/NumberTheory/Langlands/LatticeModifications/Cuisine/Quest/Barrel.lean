module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.BillCube.Rack
import OAI.NumberTheory.Langlands.ULPlan.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Ops

/-!
# Cube β earnings for bare wages.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Cube PIT Supply
open scoped Ac

section

variable {I : Type} {M : Machine I} [Serre.Available.{0}]
    {p : Lamps M} {n : ℕ} {Z : Type} [GeneralizedBooleanAlgebra Z]

theorem bowl_complete (U : UFrame I) [U.CI] (p : Lamps M) :
    LengthComplete (bowl U p).C :=
  inferInstanceAs (LengthComplete (plank U p).cat)

def HasLadle (U : UFrame I) (p : Lamps M) (Z : Type) [GeneralizedBooleanAlgebra Z] :=
  ∀ (r : Recipe U p Z) (x a μ), Revenue (r.k x a) μ → ∀ Ω,
    Assembly Ω (r.k x a) μ (r.total Ω x a).β

/-- A cube of kernels (bare case). -/
structure Barrel (U : UFrame I) (p : Lamps M) (n : ℕ) (Z : Type) where
  recipe : Recipe U p Z
  box : Box M n
  x : Vtx n → Qty

namespace Barrel

variable {U : UFrame I}
variable (d : Barrel U p n Z)

omit [GeneralizedBooleanAlgebra Z] in
abbrev obj (s : Vtx n) := meal U p (d.box.obj s)
omit [GeneralizedBooleanAlgebra Z] in
abbrev e (s t : Vtx n) (g : Edge s t) : Mor (d.obj s) (d.obj t) :=
  mealMap U p (d.box.edge s t g)
omit [GeneralizedBooleanAlgebra Z] in
abbrev k (s : Vtx n) : Z → Sb (d.obj s) :=
  d.recipe.k (d.x s) (d.box.obj s)

structure Sold (μ : Vtx n → Z → ℝ) : Prop where
  rev (s) : Revenue (d.k s) (μ s)
  sends (s t g m) : (d.e s t g).push (d.k s m) ≤ d.k t m

section
variable (Ω : Z)

abbrev data (s : Vtx n) := d.recipe.total Ω (d.x s) (d.box.obj s)
abbrev fund (s : Vtx n) := (d.data Ω s).obj
abbrev β (s : Vtx n) : Z → Mor (d.obj s) (d.fund Ω s) := (d.data Ω s).β
abbrev map (s t : Vtx n) (g : Edge s t) : Mor (d.fund Ω s) (d.fund Ω t) :=
  act (d.β Ω s) (d.β Ω t) (d.e s t g)

abbrev Clear := NoGap (d.fund Ω) (d.map Ω)
end

variable {d} {μ : Vtx n → Z → ℝ} {wide : Qty → Prop} {b : Vtx n → ℚ}

lemma honors_clear (h : (d.recipe.wage wide).Honors d.box d.x b) (Ω) : d.Clear Ω :=
  h.clears Ω

lemma Sold.honors (h : d.Sold μ) (ok : ∀ Ω, d.Clear Ω) :
    (d.recipe.wage wide).Honors d.box d.x b where
  edges s t g :=
    { sends := h.sends s t g
      carries := show _ ≤ (⊤ : Sb (d.obj t)) from le_top }
  clears := ok

lemma Sold.assembly (h : d.Sold μ) (ladle : HasLadle U p Z) (Ω s) :
    Assembly Ω (d.k s) (μ s) (d.β Ω s) :=
  ladle _ _ _ _ (h.rev s) Ω

lemma Sold.bill [U.CI] (h : d.Sold μ) (ladle : HasLadle U p Z) (Ω) :
    BillCube Ω d.obj d.k d.e (d.fund Ω) (d.map Ω) (d.β Ω) := by
  let := bowl_complete U p
  have a := h.assembly ladle Ω
  exact ⟨fun s => ⟨_, a s⟩,
    fun s t g m => ((a s).comm (a t) (h.sends s t g) m).symm⟩

theorem Sold.len (h : d.Sold μ) (ladle : HasLadle U p Z) (Ω s) :
    Langlands.len _ (d.fund Ω s) = μ s Ω :=
  (h.assembly ladle Ω s).attains

omit [Serre.Available] in
lemma noGap_zero {C : Ac} [Abel C] [Measured C]
    (X : Vtx n → C) (e : ∀ s t, Edge s t → Mor (X s) (X t))
    (zero : ∀ s, len C (X s) = 0) : NoGap X e := by
  intro k
  have st : (fun s => (⊤ : Sb (X s))) = fun _ => ⊥ := by
    funext s
    apply (len_faithful C).sb_eq_zero.mp
    rw [Length.sb_top, zero]
  rw [demand, st]
  apply le_trans inf_le_left
  rw [layerCut, Sb.prodPi_bot]
  exact bot_le

lemma Sold.clear_zero (h : d.Sold μ) (ladle : HasLadle U p Z) (Ω)
    (zero : ∀ s, μ s Ω = 0) : d.Clear Ω :=
  noGap_zero _ _ (fun s => (h.len ladle Ω s).trans (zero s))

end Barrel

/-- A cube of swell, at exact Year widths. -/
structure Swells (s : Station I) (B : Box M n)
    (x : Vtx n → Qty) (c : ℝ) : Prop where
  swell (v) : ∃ mark, Swell M s (x v) (B.obj v) (fun _ => x v) mark c
  mono {v t} (e : Edge v t) : x v ≤ x t

theorem Swells.sold {s : Station I} {B : Box M n} {x : Vtx n → Qty} {c : ℝ}
    {r : Recipe s.U p Z} {wide : Qty → Prop} {fee : Qty → Z → ℝ}
    (h : Swells s B x c) (g : Recipe.Good s r wide fee) (w : ∀ v, wide (x v)) :
    (Barrel.mk r B x).Sold (fun v m => c * fee (x v) m) := by
  choose mark hm using h.swell
  refine ⟨fun v => g.earns (w v) (hm v), fun v t e => ?_⟩
  exact g.sends (w v) (hm v) (w t) (hm t) (h.mono e)
    (Filter.Eventually.of_forall fun _ => h.mono e) (B.edge v t e)

end

/-! ## Sampling with aligned kernels -/

section

open Filter
open scoped Topology

namespace Barrel

variable [Serre.Available.{0}]

-- destination
variable {I : Type} {M : Machine I} {U : UFrame I} {p : Lamps M}
    {n : ℕ} {Z : Type} [GeneralizedBooleanAlgebra Z]

-- index of samples
variable {A : Type} {W : UFrame A}

-- rows
variable {J : A → Type} {N : ∀ a, Machine (J a)}
    {V : ∀ a, UFrame (J a)} {q : ∀ a, Lamps (N a)}

abbrev plan (W : UFrame A) (V : ∀ a, UFrame (J a)) (q : ∀ a, Lamps (N a)) :=
  W.ranked (fun a => (bowl (V a) (q a)).C)

variable (W)
    (d : Barrel U p n Z) (e : ∀ a, Barrel (V a) (q a) n Z)

def Ok (s : Vtx n) := (plan W V q).ok (fun a => (e a).obj s)
abbrev Row (s : Vtx n) (ok : Ok W e s) := (plan W V q).obj _ ok

variable {C : Ac} [Abel C] [Measured C]
    (f : AF (plan W V q).cat C) (g : AF (bowl U p).C C)

def Compares : Prop :=
  ∃ ok : ∀ s, Ok W e s,
  ∃ i : ∀ s, IsoA (f (Row W e s (ok s))) (g (d.obj s)),
  (∀ s m,
    f.atSub (i s) ((plan W V q).sub (Row W e s (ok s)) (fun a => (e a).k s m)) =
      g.sub (d.k s m)) ∧
  ∀ s t (γ : Edge s t),
    f.atMor (i s) (i t)
      ((plan W V q).map (Row W e s (ok s)) (Row W e t (ok t))
        (fun a => (e a).e s t γ)) =
      g.map (d.e s t γ)

variable {W d e f g} [W.CI] [U.CI] [LengthComplete C]
    {μ : Vtx n → Z → ℝ} {ν : A → Vtx n → Z → ℝ}
    {wide : Qty → Prop} {b : Vtx n → ℚ}

theorem Sold.sample (sold : d.Sold μ)
    (ladle : HasLadle U p Z)
    (rows : ∀ᶠ a in W.f,
      (V a).CI ∧ HasLadle (V a) (q a) Z ∧ (e a).Sold (ν a) ∧ ∀ Ω, (e a).Clear Ω)
    (hf : f.Scales 1) (hg : g.Scales 1)
    (cmp : Compares W d e f g)
    (cost : ∀ s Ω, Tendsto (fun a => ν a s Ω) W.f (𝓝 (μ s Ω))) :
    (d.recipe.wage wide).Honors d.box d.x b := by
  apply sold.honors
  intro Ω layer
  obtain ⟨ok, i, kern, comm⟩ := cmp
  let := bowl_complete U p
  refine (sold.bill ladle Ω).clear_of_rows (k := layer)
    (fun s => Row W e s (ok s))
    (fun a => (e a).k) (fun a => (e a).e)
    (fun a => (e a).fund Ω) (fun a => (e a).map Ω) (fun a => (e a).β Ω)
    ?_ sold.rev ?_ hf hg i kern
    (fun s t γ => (f.atMor_eq_iff _ _).mp (comm s t γ)) ?_
  · filter_upwards [rows] with a ha
    obtain ⟨ci,ladle,se,_⟩ := ha
    exact ⟨bowl_complete _ _, fun s => (se.rev s).toResolves, se.bill ladle Ω⟩
  · intro s
    exact (cost s Ω).congr' (rows.mono fun a h => (h.2.2.1.len h.2.1 Ω s).symm)
  · exact rows.mono fun a h => h.2.2.2 Ω layer

end Barrel

end


end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
