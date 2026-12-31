module

public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Irradiance
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Playbill.Laser

/-!
# Bonus seed payment commutes with the yaw identification
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT Wall DG _root_.CategoryTheory

variable {I D σ : Type} [AddCommGroup D]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    {b : Berth M D Q} {Y : Mint b.B.reader.heart}
    {v : b.B.PrintFrame Y} {d : Q.E} {g : b.Glint d}
    (w : Shine g (Z := b.B.studio.shadow Y) v)
    {x y : b.B.seeds.Obj} {f : b.B.Multiplier x y}

local notation "Z'" => b.B.studio.shadow Y

abbrev reshift (b : Berth M D Q) (d : Q.E)
    {x y : b.B.seeds.Obj} (f : b.B.Multiplier x y) :
    b.B.Multiplier ((b.shift d).obj x) ((b.shift d).obj y) := f

lemma reshift_ray (h : b.B.Ray f) : b.B.Ray (b.reshift d f) :=
  ⟨h.1,congrArg (· + -b.bill d) h.2.1,h.2.2⟩

private lemma diagram {C : Type} [SmallCategory C] {A A' B B' X Y U V U' V' : C}
    {h : A ⟶ A'} {i : A' ⟶ A} {k : B ⟶ B'} {f : A ⟶ B}
    {s : A ⟶ X} {t : B ⟶ Y} {g : X ⟶ Y}
    {u : X ⟶ U} {v : Y ⟶ V} {u' : A' ⟶ U'} {v' : B' ⟶ V'}
    {e : U ⟶ U'} {l : V ⟶ V'} {a : U ⟶ V} {a' : U' ⟶ V'}
    (ih : i ≫ h = 𝟙 _) (hp : g ≫ v = u ≫ a)
    (st : f ≫ t = s ≫ g)
    (ha : h ≫ u' = (s ≫ u) ≫ e)
    (kb : k ≫ v' = (t ≫ v) ≫ l)
    (e' : a ≫ l = e ≫ a') :
    (i ≫ f ≫ k) ≫ v' = u' ≫ a' := by
  simp only [Category.assoc] at *
  rw [kb, ← Category.assoc f, st, Category.assoc, ← Category.assoc g, hp, Category.assoc,
    e', ← Category.assoc u, ← Category.assoc s, ← ha, Category.assoc, ← Category.assoc,
    ih, Category.id_comp]

-- Avoid costly composite defeqs
set_option backward.isDefEq.lazyProjDelta false

lemma Shine.performs {m : (Z').obj x ⟶ (Z').obj y} (h : b.B.Performs Y v f m) :
    b.B.Performs Y v (b.reshift d f)
      (w.iso.inv.app x ≫ (b.core Y d).h.map m ≫ w.iso.hom.app y) := by
  intro p hx hy
  erw [Functor.map_comp,Functor.map_comp,NatTrans.comp_app,NatTrans.comp_app]
  refine diagram ?_ (h _ (b.shift_live.mp hx) (b.shift_live.mp hy))
    (g.probe.natural m p) (w.glow _ _ (b.shift_live.mp hx))
    (w.glow _ _ (b.shift_live.mp hy)) ?_
  · have e := congrArg (fun z => Graph.Rep.Hom.app z x) w.iso.inv_hom_id
    rw [Graph.Rep.comp_app, Graph.Rep.id_app] at e
    erw [← NatTrans.comp_app, ← Functor.map_comp, e,
      CategoryTheory.Functor.map_id,NatTrans.id_app]
  · erw [← Y.up.map_comp, ← Y.up.map_comp]
    apply congrArg Y.up.map
    exact Glint.through _ (b.shift_plate d x p) (b.shift_plate d y p) HEq.rfl

theorem Shine.ray (k : b.B.Laser Y v) (h : b.B.Ray f) :
    (b.core Y d).h.map (b.B.act Y v f) ≫ w.iso.hom.app y =
      w.iso.hom.app x ≫ b.B.act Y v (b.reshift d f) := by
  have e := congrArg (fun z => Graph.Rep.Hom.app z x) w.iso.hom_inv_id
  rw [Graph.Rep.comp_app, Graph.Rep.id_app] at e
  erw [k.eq_of (reshift_ray h) (w.performs (k.performs h)),
    ← Category.assoc,e,Category.id_comp]
  rfl

variable [Finite σ] {n : ℕ} (l : b.On n) [CastLaw]

include l in
lemma Shine.by_performs [RoofLaw] {m : (Z').obj x ⟶ (Z').obj y} {i}
    (h : b.B.Performs Y v f m) (k : b.B.Performs Y v (b.reshift d f) i) :
    (b.core Y d).h.map m ≫ w.iso.hom.app y =
      w.iso.hom.app x ≫ i := by
  have t : _ = i := Exposure.detects (Z := Z') v l
    ⟨0,fun p _ a c => (w.performs h p a c).trans (k p a c).symm⟩
  have e := congrArg (fun z => Graph.Rep.Hom.app z x) w.iso.hom_inv_id
  rw [Graph.Rep.comp_app, Graph.Rep.id_app] at e
  erw [← t, ← Category.assoc,e,Category.id_comp]
  rfl

include l in
lemma Sunshaft.performs {c : Sun M} (s : b.Sunshaft d c)
    (w : Shine s.glint (Z := Z') v) (x) :
    b.B.Performs Y v (x := (b.shift d).obj x) (y := x)
      (c.glimmer _) ((s.tighten w).hom.app x) := by
  intro p a b'
  refine (s.tighten_reads l w x p a b').trans ?_
  erw [Playbill.pays,Playbill.stampMX,c.wl_glimmer,c.wr_glimmer]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open Supply Emission PIT Wall

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R}
    {y : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {W : y.Wide}
    {Q : Counter S F}
    {D : Deposit (m.station U F) (y.wide W m) Q} [Serre.Available.{0}] {n : ℕ}

local notation "B" => D.berth.B

lemma Served.alive_bonus (h : D.Served n) {x z} (a : (B).Across x z) {p}
    (l : (B).roll.live x p) : (B).roll.live z p := by
  rw [alive] at l ⊢
  rw [a.1] at l
  have g := h.on_.stocked.grown
  exact alive_of_width h.on_.bond.healthy (g x.1).width.supports (g z.1).width.supports a.2 l

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
