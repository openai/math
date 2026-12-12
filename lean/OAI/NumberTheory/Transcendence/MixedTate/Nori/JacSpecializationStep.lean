module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacFamily
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacSpecialization
public import OAI.NumberTheory.Transcendence.MixedTate.Nori.QGeometry
public import OAI.NumberTheory.Transcendence.Geo.Spread.UnifAGp
public import OAI.NumberTheory.Transcendence.Geo.Limit.SnPairSpec
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density
public import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
public import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-! # Specializing maps to algebraic groups -/

public section
open AlgebraicGeometry CategoryTheory Filter
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.MixedTate
namespace Based

open Betti Spread

variable {D X : SchFT qbar} {d : D ⟶ X}

variable {P : AGp (Sp qbar) → Prop}

@[expose] def Descended (d : D ⟶ X) (P : AGp (Sp qbar) → Prop) (i : JacInv (d.an qfiber)) : Prop :=
  ∃ (H : AGp (Sp qbar)) (q : SFT.base _ ⟶ H.alg) (n : X ⟶ H.alg)
    (e : d ≫ n = D.toBase ≫ q),
    (ofMor d q n e).inv = i ∧ Smooth H.alg.π ∧ P H

lemma family_descended [QConnectivity] [StiffGeometry]
    {S : Scheme.{0}} {b : S ⟶ Sp qbar} {G : AGp S}
    {p : SFT.base S ⟶ G.alg} {s : S.pt ℂ}
    (hb : IsSFT b) (hc : ConnectedSpace S)
    (hs : b.pt s = qfiber)
    (m : X.baseChange b ⟶ G.alg)
    (w : d.baseChange b ≫ m = (D.baseChange b).toBase ≫ p)
    (hp : ∀ t, P (G.baseChange t))
    (h : ∃ A : SnPair S, A.U = G.alg) :
    Descended d P (family m w hs).inv := by
  let R : SchFT qbar := ⟨S,b⟩
  have := (QConnectivity.anal R).mp hc
  obtain ⟨r⟩ := (SFT.denseRange_ratPt R).nonempty
  let t := (R.sectionEquiv r).hom
  have ht : t ≫ b = 𝟙 _ := (R.sectionEquiv r).over
  have hk : b.pt (t.pt qfiber) = qfiber := by
    change (t ≫ b).pt qfiber = _
    rw [ht]; rfl
  let f (z : R.pt qfiber) := family m w z.property
  have eq (x y : R.pt qfiber) : (f x).inv = (f y).inv := by
    let a := PathConnectedSpace.somePath x y
    rw [← (show (f (a 0)).inv = (f x).inv by rw [a.source]),
      ← (show (f (a 1)).inv = (f y).inv by rw [a.target])]
    apply family_constant m w ⟨_,continuous_subtype_val.comp a.continuous⟩
      (fun z => (a z).property)

    obtain ⟨A,hA⟩ := h
    rw [← hA]
    exact SFT.rigid_of_sncAt _ A.j (fun z _ => A.snc.sncAt _) (fun p => ∀ i, ¬ p i) A.range
  obtain ⟨q,n,e,he⟩ := family_rational m w t ht hk
  have hsmooth : Smooth G.alg.π := by
    obtain ⟨A,hA⟩ := h
    rw [← hA]; infer_instance
  exact ⟨G.baseChange t,q,n,e,he.trans (eq ⟨_,hk⟩ ⟨_,hs⟩),
    MorphismProperty.of_isPullback (P := @Smooth) (G.alg.cart t).pb hsmooth,
    hp t⟩

noncomputable section

abbrev cTower := (RingTower.fg qbar ℂ).spec

@[expose] def structureMap : ∀ i, cTower.obj i ⟶ Sp qbar
  | ⊤ => cq
  | .some i => Sp.map (algebraMap qbar (Algebra.adjoin qbar (i : Set ℂ)))

lemma structure_fixed {i j} (h : i ≤ j) :
    cTower.map h ≫ structureMap i = structureMap j := by
  induction i using WithTop.recTopCoe with
  | top =>
    obtain rfl := top_unique h
    rw [Tower.map_refl, Category.id_comp]
  | coe i =>
    induction j using WithTop.recTopCoe with
    | top =>
      exact (Sp.map_comp (Algebra.adjoin qbar (i : Set ℂ)).val.toRingHom
        (algebraMap qbar (Algebra.adjoin qbar (i : Set ℂ)))).symm
    | coe j =>
      have h' : Algebra.adjoin qbar (i : Set ℂ) ≤ Algebra.adjoin qbar (j : Set ℂ) :=
        Algebra.adjoin_mono (WithTop.coe_le_coe.mp h : i ≤ j)
      exact (Sp.map_comp (Subalgebra.inclusion h').toRingHom
        (algebraMap qbar (Algebra.adjoin qbar (i : Set ℂ)))).symm

lemma cTower_stage (i : Finset ℂ) :
    IsSFT (structureMap i) ∧ ConnectedSpace (cTower.obj i) := by
  let A := Algebra.adjoin qbar (i : Set ℂ)
  have : LocallyOfFiniteType (Sp.map (algebraMap qbar A)) := by
    apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
    exact RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg ..)
  exact ⟨show IsSFT (Sp.map (algebraMap qbar A)) from ⟨⟩,
    inferInstanceAs (ConnectedSpace (PrimeSpectrum A))⟩

variable {c : Finset ℂ}

lemma cFixed (c : Finset ℂ) :
    FixedBase cTower (fun i : Scope c => structureMap i.idx) :=
  fun _ _ _ => structure_fixed _

abbrev unifX (c : Finset ℂ) (X : SchFT qbar) :=
  (cFixed c).baseChange X (by constructor)

variable [QConnectivity] [StiffGeometry] [BasicFacts.{0}] [SnPairSpread]

omit [BasicFacts.{0}] in
lemma descended_unif {G : ∀ i : Scope c, AGp (cTower.obj i.idx)}
    (U : Unif cTower (fun i => (G i).alg))
    {p : ∀ i, SFT.base _ ⟶ (G i).alg}
    {m : ∀ i, X.baseChange (structureMap i.idx) ⟶ (G i).alg}
    (hp : (Unif.base cTower c).Hom U p) (hm : (unifX c X).Hom U m)
    (w : d.baseChange cq ≫ m ⊤ = (D.baseChange cq).toBase ≫ p ⊤)
    (h : ∃ A : SNC ℂ, A.U = (G ⊤).alg)
    (f : Based d (p ⊤) cfiber)
    (hP : ∀ᶠ i in stages (Scope c), ∀ t, P ((G i).baseChange t))
    (hf : ∀ x, f.map ((X.cart cq).ptEquiv' cq_cfiber x) = (m ⊤).pt x) :
    Descended d P f.inv := by
  have hd : (unifX c D).Hom (unifX c X) (fun i => d.baseChange (structureMap i.idx)) :=
    (cFixed c).hom_baseChange ..
  obtain ⟨i,hi,s⟩ := eventually_stages.mp
    (((hd.comp hm).eq ((unifX c D).hom_toBase.comp hp) w).and
      ((SnPairSpread.eventual U h).and hP))

  obtain ⟨hb,hc⟩ : IsSFT (structureMap i.idx) ∧ ConnectedSpace (cTower.obj i.idx) := by
    obtain ⟨_,_,rfl⟩ := Scope.exists_of hi
    exact cTower_stage _
  obtain ⟨wi,hsn,hpi⟩ := s i le_rfl
  have hs : (structureMap i.idx).pt ((cTower.map le_top).pt cfiber) = qfiber := by
    change (cTower.map le_top ≫ structureMap i.idx).pt cfiber = _
    rw [structure_fixed]
    exact cq_cfiber
  rw [inv_eq_family (m i) wi hs _ _ (hm.comm le_top) (hp.comm le_top) f]
  · exact family_descended hb hc hs _ wi hpi hsn
  · intro x
    have he := (cFixed c).unif_comp (fun i => X.cart (structureMap i.idx))
      (by constructor) (show i ≤ ⊤ from le_top)
    refine (congrArg f.map (Subtype.ext ?_)).trans (hf x)
    have k := congrArg (fun a => Scheme.Hom.pt a x.val) he
    exact k

omit [QConnectivity] [StiffGeometry] [BasicFacts.{0}] [SnPairSpread] in
private lemma pt_comm {S T : Scheme.{0}} {b : S ⟶ T}
    {A B : SFT T} (g : A ⟶ B) {s : S.pt ℂ} {t : T.pt ℂ} (hs : b.pt s = t)
    (x : (A.baseChange b).pt s) :
    (B.cart b).ptEquiv' hs ((g.baseChange b).pt x) =
      g.pt ((A.cart b).ptEquiv' hs x) := by
  subst t
  exact (SFT.comm_baseChange g b).pt x

lemma IsAlg.descended [Resolution] [IsReduced (D.baseChange cq).X]
    {G : AGp (Sp ℂ)} [Smooth G.alg.π] [IsQuasiProjective G.alg.π]
    {p : SFT.base _ ⟶ G.alg} {f : Based d p cfiber} (hf : f.IsAlg)
    (hP : ∀ {c : Finset ℂ} {g : ∀ i : Scope c, AGp (cTower.obj i.idx)},
      UnifAGp cTower g → g ⊤ = G → ∀ᶠ i in stages (Scope c), ∀ t, P ((g i).baseChange t)) :
    Descended d P f.inv := by
  obtain ⟨m,hm⟩ := hf
  have w : d.baseChange cq ≫ m = (D.baseChange cq).toBase ≫ p := by
    apply SFT.Hom.ext_ratPt
    intro x
    rw [SFT.pt_comp, SFT.pt_comp]
    refine (hm _).symm.trans (Eq.trans ?_ (congrArg (p.pt (s := cfiber))
      (SFT.basePt_unique ((D.baseChange cq).toBase.pt x)).symm))
    rw [pt_comm]
    exact f.based _
  obtain ⟨A,hA,_⟩ := SnPair.compactify G.alg
  obtain ⟨c,g,⟨U⟩⟩ := (spread_agp cTower G (show IsFP G.alg.π by constructor)).exists
  obtain ⟨c',h,⟨p',hp'⟩,m',hm'⟩ :=
    (((Unif.base cTower c).spread_hom U.alg p).and
      ((unifX c X).spread_hom U.alg m)).exists
  exact descended_unif (c := c') (m := m'.val) (p := p'.val) (G := fun i => g.val (i.up h)) (U.alg.res h)
    hp' hm' w ⟨A,hA⟩ f (hP (U.res h) rfl) hm

end
end Based

theorem JacSpecialization.assemblyStep [QConnectivity] [Betti.StiffGeometry]
    [Spread.BasicFacts.{0}] [Spread.SnPairSpread] [Resolution] :
    JacSpecialization where
  specialize {D X} _ _ {G} _ _ _ _ hf := by
    obtain ⟨H,q,n,e,h,hs,hp⟩ := hf.descended
      (P := fun H => IsProjective G.alg.π → IsProjective H.alg.π)
      (by
        intro _ g U hg
        subst G
        by_cases pr : IsProjective (g ⊤).alg.π
        · exact (U.alg.spread _ pr).mono fun _ h t _ =>
            MorphismProperty.of_isPullback (P := @IsProjective) (SFT.cart _ t).pb h
        · exact .of_forall fun _ _ hh => (pr hh).elim)
    exact ⟨_,_,_,e, congrArg Betti.JacInv.ker h,
      (congrArg Betti.JacInv.surjective h).mpr, hs,
      (congrArg Betti.JacInv.pathConnected h).mpr, hp⟩

end OAI.NumberTheory.Transcendence.MixedTate
