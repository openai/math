module

public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.CartProof
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Probe
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.Glue

/-! # Enumeration of schemes

Wrapping up the proof of SchAPI. We can test immersions by probes
and local-point tests, and then enumerate schemes using gluing certificates.

-/

@[expose] public section
noncomputable section

open AlgebraicGeometry AlgebraicGeometry.SFT CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective.SchProof

open AGFrame Symbolic


/-! ## Immersion tests -/

open ImmTest

@[scoped effect] lemma monoTest :
    Can (ER R, ESCH R X Y, INPUT f : X ⟶ Y, semi (Mono f.hom)) := by
  eff_intro' R X Y f
  rw [mono_iff]
  eff_change semi (EverySp R fun _ _ _ s => ∀ x y : X.pt s, f.pt x = f.pt y → x = y)
  eff

@[local effect] lemma checkListP :
    Can (SYMB D A δ G, RR R, INPUT L : List R, ALL ρ, kBase G ρ ⟶ₑ
      INPUT b, kP G (checkList L ρ b)) := by
  eff_intro' D A δ G R L ρ b
  eff_cases hb : b
  · eff
  · rw [hb,checkList]; eff
  · rw [Bool.eq_false_iff.mpr hb,checkList]; eff

@[scoped effect] lemma coveredTest :
    Can (ER R, ESCH R Y, INPUT (n : ℕ) (P : Fin n → AP R) (g : ∀ i, (P i).obj ⟶ Y),
      semi (Covered g)) := by
  eff_intro' R Y n P g
  eff_change semi (EverySp R fun _ _ _ s => ∀ y : Y.pt s, ∃ i x, (g i).pt x = y)
  eff


@[local effect] lemma cutOutTest :
    Can (ER R, ESCH R X Y, INPUT (b : Bool) (f : X ⟶ Y) (P : AP R) (g : P.obj ⟶ Y),
      semi (CutOut b f g)) := by
  eff_intro' R X Y b f P g
  eff_change semi (∃ L, EverySp R fun _ _ _ s => ∀ y : P.obj.pt s,
    (∃ x, f.pt x = g.pt y) ↔ checkList L (P.hom y.val) b)
  eff

@[local effect] lemma propTest :
    Can (ERING R, ESCH R X Y, INPUT (b : Bool) (f : X ⟶ Y),
      semi (prop b f.hom)) := by
  simp only [criterion]; eff

@[scoped effect] lemma immTests :
    Can (ERING R, ESCH R X Y, INPUT f : X ⟶ Y,
      semi (IsOpenImmersion f.hom) ∧ₑ semi (IsClosedImmersion f.hom)) := by
  eff_intro' R X Y f
  eff_change semi (prop true f.hom) ∧ₑ semi (prop false f.hom)
  eff


/-! ## Scheme certificates -/

open Glue

section
variable {R : Type} [CommRing R]

abbrev Pack (R : Type) [CommRing R] :=
  Σ (n : ℕ) (m : ℕ) (U : Fin m → AP R) (V : Fin m → Fin m → AP R),
    (∀ i j, (V i j).obj ⟶ (U i).obj) ×
    (∀ i j, (V i j).obj ⟶ (U j).obj) ×
    (∀ i, PP.Expr (U i).eqns.Ring (Fin n))

def pack (c : Code R) : Pack R :=
  ⟨c.n,c.m,c.U,c.V,c.l,c.r,c.tags⟩

def unpack (p : Pack R) : Code R :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1,p.2.2.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2⟩

end

set_option synthInstance.maxSize 1000

local instance {R : Type} [CommRing R] [ERep R] : ERep (Code R) :=
  .via pack

@[local effect] lemma codes :
    Can (ERING R, enumerate (Code R)) := by
  eff_intro' R
  eff_enum unpack
  · exact fun c => ⟨pack c,rfl⟩
  · unfold Pack; eff
  · eff_intro (p,h)
    eff_apply h

@[local effect] lemma codeFields :
    Can (RR R, INPUT c : Code R,
      getE c.n ∧ₑ getE c.m ∧ₑ getE c.U ∧ₑ getE c.V ∧ₑ getE c.l ∧ₑ getE c.r ∧ₑ getE c.tags) := by
  eff_intro' R (c,h)
  eff_apply h


@[local effect] lemma validityTest :
    Can (ERING R, INPUT c : Code R, semi c.Valid) := by
  eff_intro' R c
  eff_change semi ((∀ i j, IsOpenImmersion (c.l i j).hom) ∧
    (∀ i j, IsClosedImmersion (pair (c.l i j) (c.r i j)).hom) ∧
    EverySp R fun _ _ _ s => c.atBase s)
  unfold Code.atBase Code.tag
  eff

@[local effect] lemma prediction :
    Can (ER R, INPUT c : Code R, epp c.predicted) := by
  eff_intro' R c
  eff_symbolic
  unfold Code.predicted Code.tag
  eff

lemma schemes : GoalOf @SchAPI.schemes := by
  eff_intro' R
  eff_enum_rel fun c : {c : Code R // c.Valid} => c.1.Describes
  · exact fun c => c.2.realizable
  · intro X
    obtain ⟨c,h,k⟩ := Code.complete X.obj
    exact ⟨⟨c,h⟩,k⟩
  · eff
  · eff_intro c X h
    rw [← show (getE c.1.n ∧ₑ epp c.1.predicted) = getE X from
      congrArg (fun p : Σ n, PP.Pred R (Fin n ⊕ Fin n) => getE p.1 ∧ₑ epp p.2) h]
    eff


theorem assemblyStep [CatAPI] : SchAPI where
  schemes := schemes
  homs := homs
  comp := compose
  eq := eqTest
  eqHom := eqHom
  isIsoHom := isIsoHom
  mapComp := mapComp
  mapEq := mapEq
  base := by eff
  terminal := terminal
  prod := by eff
  pair := pairing
  prodMap := prodMapRule
  prodIso := prodIsoRule
  bc := bc
  bcf := bcf
  carts := carts
  cartComp := cartComp
  cartMaps := cartMaps
  cartBase := cartBase
  cartIso := cartIso

end OAI.NumberTheory.Transcendence.Effective.SchProof
