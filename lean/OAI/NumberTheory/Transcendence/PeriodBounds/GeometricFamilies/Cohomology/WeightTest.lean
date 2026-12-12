module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology.Cylinder
public import OAI.NumberTheory.Transcendence.Geo.TopSite.Diagram
public import OAI.NumberTheory.Transcendence.Geo.Deligne.LerayTest
public import OAI.NumberTheory.Transcendence.Lefschetz.ProbeRetract
import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
import OAI.NumberTheory.Transcendence.Geo.Deligne.Integration


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway
open CategoryTheory Opposite Deligne Function
open scoped unitInterval

private lemma tower {X Y : WObj} (hx : X.Positive) (hy : Y.Positive)
    (f : X ⟶ Y) (h : ∀ m, (f.W m).Qiso) :
    f.tot.Qiso ∧ ∀ m, (f.dec.W m).Qiso := by
  have hd (m) : (f.gr m).Qiso :=
    ((X.exact m).maps (Y.exact m) _ _ _
      (f.up_comm m).symm (f.π_comm m).symm).right (h _) (h _)
  let g := WDiag.unpack.map ((Functor.const (Discrete Unit)).map f)
  have t := (Integrator.eval (Discrete.mk ())).iso
    (X := WDiag.unpack.obj ((Functor.const (Discrete Unit)).obj X))
    (Y := WDiag.unpack.obj ((Functor.const (Discrete Unit)).obj Y)) (fun _ => hx) (fun _ => hy) g
    (fun m _ => hd m)
  exact ⟨t.tot, t.W⟩

/-- A topological pair, not necessarily injective. -/
abbrev Twin := Arrow TopCat.{0}

abbrev constants : Coeffs (topSites.pre Arrow.leftFunc) := Coeffs.const _ (Cx.single 0 ℂ)
abbrev weight : WDiag Twinᵒᵖ := (topSites.preMap Arrow.leftToRight).weights constants
abbrev test : FilTest constants.Rsections := (topSites.preMap Arrow.leftToRight).weightTest constants

variable {j k : Twin}

lemma weight_positive : weight.Positive :=
  (topSites.preMap Arrow.leftToRight).weights_positive constants (fun _ _ => Cx.single.isGE)

abbrev cyl (j : Twin) : Twin :=
  Arrow.mk (Y := .of (I × j.right)) (X := .of (I × j.left))
    (TopCat.ofHom ((ContinuousMap.id _).prodMap j.hom.hom))

def project (j : Twin) : cyl j ⟶ j :=
  Arrow.homMk (TopCat.ofHom .snd) (TopCat.ofHom .snd) rfl

def now (j : Twin) (t : I) : j ⟶ cyl j :=
  Arrow.homMk
    (TopCat.ofHom ((ContinuousMap.const _ t).prodMk (.id _)))
    (TopCat.ofHom ((ContinuousMap.const _ t).prodMk (.id _))) rfl

lemma now_project (j : Twin) (t : I) :
    now j t ≫ project j = 𝟙 j := rfl

attribute [local irreducible] CxSh.sectionCx CxSh.god CxSh.Arrow.rg
  Geom.pushCx

open TopSite in
private lemma project_level (j : Twin) (w : ℤ) :
    ((weight.map (project j).op).W w).Qiso := by
  let d := (wool (dropTime j.left)).Rpush
    (map j.hom.hom) (map (cyl j).hom.hom) (dropTime j.right) (geom_ext fun _ => rfl)
  have h : d.Qiso := cylinder _ _ (fun _ _ => rfl) _
  exact (compares_projection
      ⟨CxSh.Subcomplex.boundedBelow_cx _ (bounded_sheep.1.Rpush _),
        CxSh.truncLE.isLE.boundedAbove⟩).qiso
    (d.restrict (CxSh.truncLE.mapsTo d w)) rfl
    ((CxSh.truncLE.restrict_qiso d w).mpr (h.qisoLE w))

structure Turns (f : j ⟶ k) : Prop where
  target : (test.target.map f.op).Qiso
  level (w : ℤ) : ((test.level w).map f.op).Qiso

lemma turns_project (j : Twin) : Turns (project j) := by
  have t := tower (weight_positive _) (weight_positive _)
    (weight.map (project j).op) (project_level j)
  exact ⟨t.1,t.2⟩

def Returns (f : j ⟶ k) : Prop :=
  ∃ g : k ⟶ j, f ≫ g = 𝟙 j ∧
    ∃ H : cyl k ⟶ k, now k 0 ≫ H = 𝟙 k ∧ now k 1 ≫ H = g ≫ f

private lemma Returns.qiso {f : j ⟶ k} (h : Returns f)
    (F : Twinᵒᵖ ⥤ Cx) (hk : (F.map (project k).op).Qiso) :
    (F.map f.op).Qiso := by
  obtain ⟨g, fg, H, at0, at1⟩ := h
  intro n
  have comp {i j k : Twin} (u : i ⟶ j) (v : j ⟶ k) (x) :
      (F.map u.op).H n ((F.map v.op).H n x) = (F.map (u ≫ v).op).H n x := by
    rw [op_comp, F.map_comp, Cx.comp_eq, Cx.Hom.comp_H]; rfl
  have at_eq (y) : (F.map (now k 1).op).H n y = (F.map (now k 0).op).H n y := by
    obtain ⟨x,rfl⟩ := (hk n).2 y
    rw [comp, comp, now_project, now_project]
  rw [bijective_iff_has_inverse]
  refine ⟨(F.map g.op).H n, fun x => ?_, fun y => ?_⟩
  · rw [comp, ← at1, ← comp, at_eq, comp, at0]
    simp
  · rw [comp, fg]; simp

lemma Returns.turns {f : j ⟶ k} (h : Returns f) : Turns f where
  target := h.qiso _ (turns_project k).target
  level w := h.qiso _ ((turns_project k).level w)

section
open Set Topology Betti

private lemma twin_ext (hk : Injective k.hom) {f g : j ⟶ k}
    (h : ∀ x, f.right x = g.right x) : f = g := by
  refine Arrow.hom_ext f g ?_ (by ext x; exact h x)
  ext y
  apply hk
  change (f.left ≫ k.hom) y = (g.left ≫ k.hom) y
  rw [Arrow.w, Arrow.w]
  exact h (j.hom y)

-- As for Lefschetz.ProbeRetract.
private lemma into {X Y Z : TopCat.{0}} (f : X ⟶ Z) (g : Y ⟶ Z)
    (hg : IsEmbedding g) (h : ∀ x, f x ∈ range g) :
    ∃ r : X ⟶ Y, ∀ x, g (r x) = f x := by
  choose r e using h
  exact ⟨TopCat.ofHom ⟨r, hg.continuous_iff.mpr
    (f.hom.continuous.congr (fun x => (e x).symm))⟩, e⟩

private lemma square (hk : IsEmbedding k.hom) (u : j.right ⟶ k.right)
    (h : ∀ x, u (j.hom x) ∈ range k.hom) :
    ∃ f : j ⟶ k, ∀ y, f.right y = u y := by
  obtain ⟨v,e⟩ := into (j.hom ≫ u) _ hk h
  exact ⟨Arrow.homMk v u (by ext; exact e _), fun _ => rfl⟩

lemma returns_retract
    (f : j ⟶ k) (hj : IsEmbedding j.hom) (hk : IsEmbedding k.hom)
    (hf : IsEmbedding f.right)
    (pb : ∀ x, f.right x ∈ range k.hom → x ∈ range j.hom)
    (h : RetractsWith (range k.hom) (range f.right)) :
    Returns f := by
  obtain ⟨F, c, f₀, mem, fix, f₁⟩ := h
  let u : (cyl k).right ⟶ k.right := TopCat.ofHom ⟨F,c⟩
  obtain ⟨H,He⟩ := square (j := cyl k) hk u (fun z => (mem ..).mpr ⟨z.2,rfl⟩)
  obtain ⟨r,e⟩ := into ((now k 1).right ≫ u) _ hf f₁
  change ∀ x, f.right (r x) = F (1,x) at e
  obtain ⟨g,ge⟩ := square (j := k) hj r
    (fun x => pb _ (by rw [e, mem]; exact ⟨_,rfl⟩))
  refine ⟨g, twin_ext hj.injective fun x => ?_, H,
    twin_ext hk.injective fun x => (He (0,x)).trans (f₀ x),
    twin_ext hk.injective fun x => ?_⟩
  · change g.right (f.right x) = x
    rw [ge]; exact hf.injective ((e _).trans (fix _ _ ⟨x,rfl⟩))
  · change H.right (1,x) = f.right (g.right x)
    rw [He, ge, e]; rfl

end

lemma qiso_via : test.via.Qiso :=
  (topSites.preMap Arrow.leftToRight).weightTest_qiso constants (fun _ => bounded_sheep.1)

lemma Turns.source {f : j ⟶ k} (hf : Turns f) :
    (constants.Rsections.map f.op).Qiso := by
  apply (qiso_via _).cancel_left
  rw [← test.via.naturality]
  exact hf.target.comp (qiso_via _)

section Change
variable {J : Type*} [Category* J] (A : Cell J) {F G : J ⥤ Twin} (u : F ⟶ G)

abbrev changePair (P : Twinᵒᵖ ⥤ Cx) :
    A.coh (G.op ⋙ P) ⟶ₖ A.coh (F.op ⋙ P) :=
  A.cohNat (.ofNatTrans (Functor.whiskerRight (NatTrans.op u) P))

private lemma qiso_change_of (P : Twinᵒᵖ ⥤ Cx)
    (h : ∀ j, (P.map (u.app j).op).Qiso) :
    (changePair A u P).Qiso :=
  A.qiso_cohNat fun i => h (A.X i)

lemma qiso_change (hu : ∀ j, Turns (u.app j)) :
    (changePair A u constants.Rsections).Qiso :=
  qiso_change_of A u _ fun j => (hu j).source

lemma mem_change (hu : ∀ j, Turns (u.app j)) (n w : ℤ) (x) :
    (changePair A u constants.Rsections).H n x ∈ (test.pre F.op).onCoh A n w ↔
      x ∈ (test.pre G.op).onCoh A n w := by
  have t : (changePair A u test.target).Qiso :=
    qiso_change_of A u _ fun j => (hu j).target
  have l : (changePair A u (test.level w)).Qiso :=
    qiso_change_of A u _ fun j => (hu j).level w
  exact FilTest.through_iff
    (Cell.cohNat_H_whisker (X := A) u test.via)
    (Cell.cohNat_H_whisker (X := A) u (test.inc w))
    (l n).2 (t n).1 x

end Change

lemma Turns.trans {l : Twin} {f : j ⟶ k} {g : k ⟶ l} (hf : Turns f) (hg : Turns g) :
    Turns (f ≫ g) where
  target := by rw [op_comp, Functor.map_comp]; exact hf.target.comp hg.target
  level w := by rw [op_comp, Functor.map_comp]; exact (hf.level w).comp (hg.level w)

lemma turns_homeo (f : j ⟶ k) (hl : IsHomeomorph f.left) (hr : IsHomeomorph f.right) :
    Turns f := by
  have := (TopCat.isIso_iff_isHomeomorph f.left).mpr hl
  have := (TopCat.isIso_iff_isHomeomorph f.right).mpr hr
  let e : j ≅ k := Arrow.isoMk (asIso f.left) (asIso f.right) (Arrow.w f)
  exact ⟨Cx.iso_qiso (test.target.mapIso e.op),
    fun w => Cx.iso_qiso ((test.level w).mapIso e.op)⟩

section
open Betti Set Topology
open SpaceOver

variable {B T : Type} [TopologicalSpace B] [TopologicalSpace T]

abbrev evArrow (p : C(T,B)) (t : T) {b : B} (e : p t = b)
    {P Q : SpaceOver B} (f : P ⟶ Q) :
    Arrow.mk ((fiber b).map f) ⟶ Arrow.mk ((probe p).map f) :=
  ((Functor.mapArrowFunctor _ _).map (SpaceOver.ev p t e)).app (Arrow.mk f)

/-- Cf. OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.Weight.Pairing.probe; now use the full
deformation rather than the resulting retraction. -/
lemma turns_ev [CompactSpace T] [T2Space T]
    (p : C(T,B)) (t : T) {b : B} (e : p t = b) (ht : Collapses t)
    {P Q : SpaceOver B} (f : P ⟶ Q)
    (hi : IsEmbedding f.hom) (proper : IsProperMap Q.π) (sep : IsSeparatedMap Q.π)
    (move : ∀ y, CanMove Q.π (range f.hom) y) :
    Turns (evArrow p t e f) := by
  have c := topCart_fiber_map f b
  have d := topCart_probe_map f p
  refine (returns_retract _ (c.isEmbedding_f hi) (d.isEmbedding_f hi)
    (Q.isEmbedding_ev p t e) (fun x hx => ?_) ?_).turns
  · exact c.range_f.symm.subset (d.range_f.subset hx)
  · change RetractsWith (range ((probe p).map f)) (range ((SpaceOver.ev p t e).app Q))
    rw [d.range_f, Q.range_ev p t e]
    exact Q.probe_retracts proper sep _ p t ht (fun y _ => move y)

end
end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Sway
