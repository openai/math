module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Profile
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Equation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Chart

/-!
# Descent using power-bounded charts

Ordinary presentations equal with same profile modulo D° on every test with
all elements power-bounded. We assume a descent policy: agreements on such
tests suffice for descent after restriction of sites. E.g. ordinary and
double-tube charts have all elements power-bounded, and suffice by the
double-descent criterion.

Thus ordinary presentations from the unrestricted chart descend after
restriction as needed in reduction. Abundance supplies presentations of all
profiles, so this suffices for arbitrary presentations on the restricted
chart as well.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] {D D' : Display k} {X : D.Test}

namespace VSub

variable {V : VP D} (K : VSub V)

/-- Objectwise quotient, as type-valued presheaf. -/
abbrev qType : D.Testᵒᵖ ⥤ Type 1 := K.quotient ⋙ forget _

/-- Objectwise quotient map. -/
abbrev qmk (x : VAt V X) : SAt K.qType X := (K.on X).mkQ x

lemma qmk_res (x : VAt V X) {Y} (f g : Y ⟶ X) :
    rsec K.qType f (K.qmk x) = rsec K.qType g (K.qmk x) ↔
      resm V f x - resm V g x ∈ K.on Y :=
  Submodule.Quotient.eq _

lemma qType_empty [IsSite D] (h : K.IsLocal) (X) [Subsingleton X.base.unop] :
    Subsingleton (SAt K.qType X) := by
  constructor
  intro x y
  obtain ⟨x,rfl⟩ := (K.on X).mkQ_surjective x
  obtain ⟨y,rfl⟩ := (K.on X).mkQ_surjective y
  exact (Submodule.Quotient.eq _).mpr (h _ _ .of_empty)

end VSub

/-- A policy saying agreement on power-bounded tests suffices for descent. -/
structure Policy (U : Deco.Family D) (F : DisplayMap D' D) (Y : D'.Test) : Prop where
  pb : (U.dec (F.obj Y)).pb = ⊤
  reaches (Z) : Nonempty (Z ⟶ Y)
  descends (Q : D.Testᵒᵖ ⥤ Type 1)
    (hempty : ∀ X, [Subsingleton X.base.unop] → Subsingleton (SAt Q X))
    (x : SAt Q (F.obj Y))
    (hx : ∀ Z, (U.dec Z).pb = ⊤ → ∀ f g : Z ⟶ F.obj Y, rsec Q f x = rsec Q g x) :
    Descends (X := Y) (F.functor.op ⋙ Q) x

lemma Policy.of_row (U : Deco.Family D) (hpb : (U.dec X).pb = ⊤)
    {ι : Type*} {r : ι → (X ⟶ X)} (hr : RowChart r) : Policy U (.id D) X where
  pb := hpb
  reaches := hr.reaches
  descends Q _ x hx := by
    change Descends Q x
    exact hr.descends_iff.mpr fun _ => (hx X hpb _ (𝟙 X)).trans (rsec_id ..)

namespace Setup

variable {F : DisplayMap D' D} {Y : D'.Test}
variable [Points k] [HaveOmega k] [IsSite D]
  {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
  {U : Setup D P} [U.Good] {p : P}

/-- Chart for reduction. -/
abbrev RedChart (U : Setup D P) (X : D.Test) := U.ext.Chart U.star X

lemma policy_diff (hp : Policy U.family F Y) {d : VAt U.ds (F.obj Y)} {z}
    (h : U.ext.Presented z p d) {Z} (f g : Z ⟶ Y) :
    resm U.ds (F.map f) d - resm U.ds (F.map g) d ∈ U.family.circle.on (F.obj Z) :=
  let K := U.family.circle
  (K.qmk_res d ..).mp ((hp.descends K.qType (K.qType_empty U.family.circle_local)
    (K.qmk d) (fun _ hpb f g => (K.qmk_res ..).mpr
      (diff_circle hpb (h.res f) (h.res g)))).equal f g)

lemma policy_circle (hp : Policy U.family (.id D) X) : U.ext.Chart U.family.circle X where
  reaches := hp.reaches
  ready h := h.lifted.ready_of_diff hp.reaches fun _ f g => policy_diff hp h f g

theorem redChart (hp : Policy U.family (.id D) X) : U.RedChart X :=
  (policy_circle hp).mono U.family.circle_star

namespace Compare

variable [IsSite D']
  {P' : Type} [AddCommGroup P'] [Module ℝ P'] [Lattice P']
  [IsOrderedAddMonoid P'] [IsOrderedModule ℝ P']
  {V : Setup D' P'} [V.Good] {φ : P →ₗ[ℝ] P'}

lemma chart_circle (m : U.Compare V F φ) (hs : Function.Surjective φ)
    (hp : Policy U.family F Y) (ha : U.Abundant (F.obj Y)) : V.ext.Chart V.family.circle Y := by
  have hb : (V.dec Y).pb = ⊤ := top_unique fun _ hx => (m.mapping Y).pb (hp.pb.symm ▸ hx)
  refine Extension.chart_of_some hp.reaches (fun _ _ => mem_circle hb) fun p => ?_
  obtain ⟨p,rfl⟩ := hs p
  obtain ⟨_,h⟩ := ha.presented p
  refine ⟨_,_,m.presented h, (m.presented h).lifted.ready_of_diff hp.reaches fun _ f g => ?_⟩
  rw [m.d.natural, m.d.natural, ← map_sub]
  exact m.mapping.circle (policy_diff hp h f g)

theorem redChart (m : U.Compare V F φ) (hs : Function.Surjective φ)
    (hp : Policy U.family F Y) (ha : U.Abundant (F.obj Y)) : V.RedChart Y :=
  (m.chart_circle hs hp ha).mono V.family.circle_star

end Compare

end Setup

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
