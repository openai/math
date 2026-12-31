module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Buoy
public import OAI.NumberTheory.Langlands.LatticeModifications.Stern.Reflection
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Exhibit

/-!
# One exhibit suffices to reflect

Each high parameter of the lamp projects to an Eyed via a witness slot.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stern

open _root_.CategoryTheory DG Lab Probe _root_.Filter
open Supply PIT Emission Oriel
open scoped Ac

section
variable {M : Metal} {C : Type} [Category.{0} C]
  {F G : C ⥤ M.C.Obj} (j : F ≅ G) {X Y Z : C}
  {f : X ⟶ Z} {g : Y ⟶ Z}

include j

private theorem back_ok (h : M.ok (G.obj X)) : M.ok (F.obj X) :=
  ⟨M.price.high_iso h.1 (j.symm.app X), M.price.low_iso h.2 (j.symm.app X)⟩

theorem back_green (h : Green M (G.map f)) : Green M (F.map f) :=
  h.transfer (j.app Z) (Same.of_iso _ _ j f)

private theorem back_leads (h : Leads (G.map f) (G.map g)) : Leads (F.map f) (F.map g) :=
  Leads.cancel (j.app Z).hom
    ((Same.of_iso _ _ j f).leads.trans (h.trans (Same.of_iso _ _ j g).symm.leads))

theorem back_same (h : Same (G.map f) (G.map g)) : Same (F.map f) (F.map g) :=
  Same.cancel (j.app Z).hom
    ((Same.of_iso _ _ j f).trans (h.trans (Same.of_iso _ _ j g).symm))

private theorem back_split {d d' : X ⟶ X} (h : Split M.C.triCat (G.map d) (G.map d')) :
    Split M.C.triCat (F.map d) (F.map d') :=
  split_transport (C := M.C.triCat) (j.app _) (j.app _)
    (j.hom.naturality d) (j.hom.naturality d') h
end

variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {c : Seal.Mode}
  {w : (x.scene U F m).seed.Obj}

variable {Y : Mint (bare x U F m).studio.heart}

abbrev viewer {r} (g : Y.Good r) (S : (bare x U F m).studio.Sightline F.cone c Y)
    {p} (z : WitnessSlot w p) : Eyed U F m c w :=
  ⟨Y,r,g,S,p,z.live,z.ok,_,z.forms⟩

variable {σ : Type} [Fintype σ] {d : σ → ℕ} (D : Exhibit w c Y d)

private theorem project {P : Eyed U F m c w → Prop}
    (slots : ∀ᶠ t in atTop, D.slot t) (h : ∀ᶠ e in high U F m c w, P e) :
    ∀ᶠ t in atTop, ∃ z : D.slot t, P (viewer D.good D.sight z) :=
  (slots.and (D.wide.eventually (high_iff.mp h))).mono fun _ ⟨z,k⟩ => ⟨z,k _ rfl⟩

-- Composite evaluations.
set_option backward.isDefEq.lazyProjDelta false in
theorem reflects [Flight.OrbitAPI] [CanvasLaw]
    (slots : ∀ᶠ t in atTop, D.slot t) (v : Vivid D.lamp)
    (g : ∀ z ∈ Probe.upper, ∃ Q r, Light.Glows D.lamp Q z r) :
    Reflects U F m c w where
  leads h :=
    have p := project D slots h
    v.leads (p.mono fun t ⟨_,u,_⟩ => back_ok (D.through t) u)
      (p.mono fun t ⟨_,_,u,_⟩ => back_green (D.through t) u)
      (p.mono fun t ⟨_,_,_,u⟩ => back_leads (D.through t) u)
  same h :=
    have p := project D slots h
    v.same (p.mono fun t ⟨_,u,_⟩ => back_green (D.through t) u)
      (p.mono fun t ⟨_,_,u⟩ => back_same (D.through t) u)
  split h :=
    split_reflect D.lamp D.good.metal g ((project D slots h).mono fun t ⟨_,u,s⟩ =>
      ⟨back_ok (D.through t) u, back_ok (D.through t) u, back_split (D.through t) s⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Stern
