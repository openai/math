module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Cabinet
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Kindle
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Fair
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches.Reaping

/-!
# Heart kit for ignition
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches

open _root_.CategoryTheory DG

open scoped Ac
-- For elaboration performance at definitional equalities through stacked diagrams.
set_option backward.isDefEq.lazyProjDelta false

open Filter Stem

variable {I : Type} {U : UFrame I} {A B : I → Heart} [Db.Law]

open Functor Probe Pane

variable {ι : Type} {d : ι → ℕ} {m : ℤ} {r : Run ι m}
variable {S C : Type} [Category.{0} S] [Preadditive S] [Linear ℚ S]
variable [Category.{0} C] [Preadditive C] [Linear ℚ C]

variable [RoofLaw] [BUP.Law] [U.CI] {i : S ⥤ C}
variable {D : DGCat.{0}}

variable {p : Crop d r i}

/-- Data for one tick. -/
structure Match (p : Crop d r i) (τ : Scores U A B d r.patch)
    (X : C ⥤ Month U A) (leaf : S ⥤ Pole d ⥤ Month U A) (n : ℕ) where
  test : Test A B
  tips : Entries A → Prop
  stock : Entries A → Prop
  move : Family A B
  law : Compact U test stock tips move
  sync : dst move = τ.test (r.spot d (n+1))
  fits : ∀ z, stock z → ∃ a, p.cell n a ∧ (X.obj a).val = z
  old : ∀ j, j < n → ∀ a, p.cell j a →
    tips (X.obj a).val ∧ Fed U test (X.obj a).val
  aux : ∀ a x, tips ((leaf.obj a).obj x).val

open DGCat

set_option backward.isDefEq.respectTransparency.types false in
/-- Sufficient monthly data relative to a fixed solo and joint reading. -/
structure Magazine (A : I → Heart) (p : Crop d r i)
    (One : C ⥤ SubLine d r.patch ⥤ (harbor U B).sky.Obj)
    (Two : S ⥤ SubLine d r.patch ⥤ Pole d ⥤ (harbor U B).sky.Obj) where
  X : C ⥤ Month U A
  [add : X.Additive]
  solid n a : p.cell n a → Solid (X.obj a)
  order n a : p.cell n a → ∀ b, ((∃ j, j < n ∧ p.cell j b) ∨ ∃ x, i.obj x = b) →
    BijHom X a b
  τ : Scores U A B d r.patch
  solo : p.Dawn (Cash _) (X ⋙ τ.chart) One
  leaf : S ⥤ Pole d ⥤ Month U A
  [addLeaf : leaf.Additive]
  linear a : (leaf.obj a).Additive
  light a x : Light ((leaf.obj a).obj x)
  long a : Long (leaf.obj a ⋙ night U A)
  pin : Nonempty (leaf.flip.obj (central d) ⋙ night U A ≅ i ⋙ X ⋙ night U A)
  joint : Nonempty (leaf ⋙ turn τ.chart ≅ Two)
  matches_n n : r.Hot n → Nonempty (Match p τ X leaf n)

namespace Magazine

attribute [local instance] add addLeaf

variable {One : C ⥤ SubLine d r.patch ⥤ (harbor U B).sky.Obj}
variable {Two : S ⥤ SubLine d r.patch ⥤ Pole d ⥤ (harbor U B).sky.Obj}
variable (k : Magazine A p One Two)

def net : Trawler S d (harbor U A) where
  net := k.leaf ⋙ act (seed U A) _
  additive a := letI := k.linear a; inferInstanceAs ((k.leaf.obj a ⋙ seed U A).Additive)
  foam a x := (k.light a x).foam
  long := k.long

variable {F : (cpx C ⇉ yard U A).Obj}
variable {g : (harbor U A).Ride (harbor U B) (SubLine.shape d r.patch)}

omit [Db.Law] [RoofLaw] [BUP.Law] in
lemma stable_iso {C : TriCat.{0}} {p} (h : C.Stable p) {X Y} (e : X ≅ Y) (x : p X) : p Y :=
  h.mid ((C.id₁ X).ext.of_iso (.refl _) e (.refl _)) x h.zero

private lemma fuel [RangeLaw.{0}]
    (h : cpx.ι _ ⋙ F.h = k.X ⋙ seed U A) (rings : k.τ.Rings g) :
    Fuel p F g k.net := by
  have stage (a) (m : ℤ) : Nonempty (
      F.ob ((cpx C).triCat.shift ((cpx.ι _).obj a) m) ≅
      (yard U A).triCat.shift (skiff U (k.X.obj a).val) m) := by
    change Nonempty (_ ≅ (yard U A).triCat.shift ((k.X ⋙ seed U A).obj a) _)
    rw [← h]; exact F.exact.shift _ _
  intro N c n hot Z H f s
  obtain ⟨t⟩ := k.matches_n n hot
  refine Venue.spark (N := N.ob Z)
    ⟨_,_,_,_,t.law,?_,?_,?_,(t.sync ▸ rings.sync _)⟩ s
  · intro x hx
    obtain ⟨a,y,rfl⟩ := t.fits x hx
    exact ⟨_,⟨hot,_,y,rfl⟩,stage ..⟩
  · rintro j l _ ⟨_,a,y,rfl⟩
    obtain ⟨u,v⟩ := t.old j l a y
    exact stable_iso (dry_stable ..) (stage a _).some.symm
      (stable_shift (dry_stable ..)
        ⟨chill_tip _ u,v.vol t.law.vac.paid⟩ _)
  · intro x hx
    exact c.pull (.mk _ x hx) (chill_stable ..)
      (fun a => chill_tip _ (t.aux a _)) Z

section
omit [Db.Law] [RoofLaw] [BUP.Law]
private lemma turn_stage {C D E P Q : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
    [Category.{0} P] [Category.{0} Q] {F : C ⥤ P ⥤ E} {G : C ⥤ D} {H : D ⥤ P ⥤ E}
    (e : Nonempty (G ⋙ H ≅ F)) :
    Nonempty (act G Q ⋙ turn H ≅ turn F) :=
  ⟨isoWhiskerRight ((whiskeringRight Q _ _).mapIso e.some) (flipFunctor Q P E)⟩

variable {C D E : Type} [Category.{0} C] [Category.{0} D] [Category.{0} E]
variable {good : C → D → Prop} {X Y Z : C ⥤ D ⥤ E}

def filterIso (i : X ≅ Y) (p : Gauze good Y Z) : Gauze good X Z where
  atPair a x h := (i.app a).app x ≪≫ p.atPair a x h
  row h k f := by
    simp only [Iso.trans_hom, Iso.app_hom]
    rw [NatTrans.naturality_assoc, p.row h k, Category.assoc]
  col h k f := by
    simp only [Iso.trans_hom, Iso.app_hom]
    rw [Category.assoc, ← p.col h k, ← Category.assoc, ← Category.assoc]
    congr 1
    exact congr_app (i.hom.naturality f) _
end

omit [Preadditive S] [Linear ℚ S] [Preadditive C] [Linear ℚ C] in
private lemma changeDawn {X Y : C ⥤ SubLine d r.patch ⥤ (harbor U B).sky.Obj}
    (i : X ≅ Y) (y : p.Dawn (Cash _) Y One) :
    p.Dawn (Cash _) X One :=
  ⟨fun a x h => (y.1 a x h).stays (((i.app a).app x).symm),
   ⟨filterIso i y.2.some⟩⟩

omit [Linear ℚ S] [Linear ℚ C] in
private lemma joint_stage (hs : k.τ.Rings g) :
    Nonempty (k.net.net ⋙ turn (shore g) ≅ Two) := by
  change Nonempty ((k.leaf ⋙ act (seed U A) _) ⋙ turn (shore g) ≅ Two)
  rw [Functor.assoc]
  exact ⟨isoWhiskerLeft k.leaf (turn_stage hs.stage).some ≪≫ k.joint.some⟩

lemma cabinet [RangeLaw.{0}]
    (L : (cpx C).Obj ⥤ D.Obj)
    (Ω : (D ⇉ Probe.cat ℚ d (harbor U B).sea).Obj)
    (J : (D ⇉ Probe.cat ℚ (Sum.elim d d) (harbor U B).sea).Obj)
    (k : Magazine A p (cpx.ι _ ⋙ L ⋙ Ω.h ⋙ facet d r.patch _)
      (i ⋙ cpx.ι _ ⋙ L ⋙ J.h ⋙ Shuttle.duet d r.patch _)) :
    Nonempty (Cabinet (b := harbor U A) p L Ω J) := by
  obtain ⟨F,h⟩ := cpx.enhance (k.X ⋙ seed U A) (fun a b => neg_seed (k.X.obj a) (k.X.obj b))
  obtain ⟨g,hs⟩ := k.τ.fair
  refine ⟨F,?_,g,k.net,?_,?_,?_,k.fuel h hs⟩
  · intro n a x b y
    exact solid_pair h a b (k.solid n a x) (k.order n a x b y)
  · rw [← Functor.assoc (cpx.ι _) F.h, h]; exact k.pin
  · rw [← Functor.assoc (cpx.ι _) F.h, h]
    exact changeDawn (isoWhiskerLeft k.X hs.stage.some) k.solo
  · exact k.joint_stage hs

end Magazine
end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Matches
