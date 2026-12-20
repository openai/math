module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli.IdentityComponent
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CoverageProper
public import OAI.NumberTheory.Transcendence.Geo.Resolution.Spec
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Exp
import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Duality.LineBundles
import OAI.NumberTheory.Transcendence.Geo.An.GeomTest
import OAI.NumberTheory.Transcendence.Geo.Proj.AmplePowers
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD

/-!
# Properness

Use a smooth affine dominating the component. Extend its line family
to a smooth compactification. Thus the component is the image of a
proper variety.

We deduce that the component is an abelian variety. We also obtain
the agreement with NS.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
open CategoryTheory Limits AlgebraicGeometry

variable {k : Type} [Field k]

namespace ModuliSpace

open Fam

variable {X : SchFT k} {T U : Base k} [IsAlgClosed k]

omit [IsAlgClosed k] in
private theorem integral_source (T : Base k) [IrreducibleSpace T.left]
    [LocallyOfFiniteType T.hom] :
    ∃ (U : Base k) (_ : LocallyOfFiniteType U.hom) (_ : IsIntegral U.left)
      (f : U ⟶ T), DenseRange f.left := by
  obtain ⟨n⟩ : Nonempty (Nbd T (genericPoint T.left)) := inferInstance
  obtain ⟨x,hx⟩ := n.mem
  let p : PrimeSpectrum n.R := x
  let B := n.R ⧸ p.asIdeal
  have : p.asIdeal.IsPrime := p.isPrime
  let q := Sp.map (Ideal.Quotient.mk p.asIdeal)
  let z : PrimeSpectrum B := ⟨⊥, inferInstance⟩
  have hz : q z = x := PrimeSpectrum.ext
    (show RingHom.ker (Ideal.Quotient.mk p.asIdeal) = p.asIdeal from Ideal.mk_ker)
  let g := q ≫ n.j.left
  have : IsClosedImmersion q :=
    IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨base (g ≫ T.hom), inferInstanceAs (LocallyOfFiniteType (g ≫ T.hom)),
    inferInstanceAs (IsIntegral (Sp B)), Over.homMk g rfl, ?_⟩
  have hd : Dense ({genericPoint T.left} : Set T.left) := dense_iff_closure_eq.mpr (genericPoint_spec _)
  exact hd.mono (Set.singleton_subset_iff.mpr ⟨z,(congrArg n.j.left hz).trans hx⟩)

private theorem affine_source (T : Base k) [IrreducibleSpace T.left]
    [LocallyOfFiniteType T.hom] :
    ∃ (U : Base k) (_ : IsAffine U.left) (_ : Smooth U.hom)
      (_ : IrreducibleSpace U.left) (f : U ⟶ T), DenseRange f.left := by
  obtain ⟨Y,_,_,g,hg⟩ := integral_source T
  obtain ⟨x,hx⟩ := Y.hom.dense_smoothLocus_of_perfectField.nonempty
  obtain ⟨n,hn⟩ := Nbd.small _ hx
  refine ⟨base n.p, inferInstance, ?_, (irreducibleSpace_def _).mpr ?_, n.j ≫ g, ?_⟩
  · rw [← Over.w n.j, ← Scheme.Hom.smoothLocus_eq_top_iff,
      ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique (fun x _ => hn (Set.mem_range_self x))
  · exact ⟨⟨n.mem.choose,trivial⟩, ((preirreducibleSpace_iff _).mp inferInstance).preimage (f:=n.j.left) n.j.left.isOpenEmbedding⟩
  · exact hg.comp (n.j.left.opensRange.isOpen.dense ⟨_,n.mem⟩) g.left.continuous

section
variable (X) [ConnectedSpace X.X] [Smooth X.π] [IsProjective X.π]

omit [IsProjective X.π] in
private theorem integral (T : Base k) [Smooth T.hom] [ConnectedSpace T.left] :
    IsIntegral (prod X T) := by
  have : GeometricallyConnected X.π :=
    X.π.geometricallyConnected_iff_of_algClosed.mpr inferInstance
  have := GeometricallyConnected.connectedSpace (snd X T) (snd X T).isOpenMap
  exact Scheme.Hom.isIntegral_of_smooth (snd X T ≫ T.hom)

theorem pull_surjective (i : T ⟶ U) [IsOpenImmersion i.left]
    [Smooth T.hom] [Smooth U.hom] [ConnectedSpace T.left] [ConnectedSpace U.left]
    [IsAffine T.left] : Function.Surjective (Fam.pull (X:=X) i) := by
  have := integral X T
  have := integral X U

  let f := act X i
  have := LocallyOfFiniteType.isLocallyNoetherian (snd X U ≫ U.hom)
  have := LocallyOfFiniteType.isLocallyNoetherian (snd X T ≫ T.hom)
  have := (quasiCompact_iff_compactSpace (snd X T)).mp inferInstance
  have : IsDominant f := ⟨f.opensRange.isOpen.dense (Set.range_nonempty _)⟩
  have := IsSchemeTheoreticallyDominant.of_isDominant f
  intro a
  obtain ⟨L,rfl⟩ := rep a
  obtain ⟨M,e⟩ := PadicHeights.Duality.line_extend f f.ker_eq_bot
    (fun x => have := Scheme.Hom.isRegularLocalRing (snd X U ≫ U.hom) x
              IsRegularLocalRing.uniqueFactorizationMonoid _)
    (IsProjective.exists_isAmple (snd X T)) L
  exact ⟨ofLine M, of_iso e.symm⟩

variable {X} (S : ModuliSpace X)

private theorem proper_of_cover (f : T ⟶ S.part)
    [IsAffine T.left] [Smooth T.hom] [ConnectedSpace T.left]
    (hf : DenseRange f.left) (i : T ⟶ U) [IsOpenImmersion i.left]
    [IsProper U.hom] [Smooth U.hom] [ConnectedSpace U.left] :
    IsProper S.part.hom := by
  obtain ⟨b,hb⟩ := pull_surjective X i (S.classify (f ≫ S.j))
  obtain ⟨g,rfl⟩ := S.classify.surjective b
  have e : i ≫ g = f ≫ S.j := S.classify.injective (by rw [classify_comp,hb])
  obtain ⟨t,_⟩ := rational (T:=T) isOpen_univ.isLocallyClosed Set.univ_nonempty
  obtain ⟨h,rfl⟩ := (S.in_iff g).mp <| S.in_connected g (t ≫ i) (by
    rw [Category.assoc,e,← Category.assoc]; exact S.in_j.comp _)
  have : IsProper (h.left ≫ S.part.hom) := by rw [Over.w]; infer_instance
  have := IsProper.of_comp h.left S.part.hom
  have : Surjective h.left := by
    have w : i ≫ h = f := cancel_right S.j (by rw [Category.assoc, e])
    exact ⟨fun x => closure_minimal (range_le w)
      h.left.isClosedMap.isClosed_range (hf x)⟩
  have := UniversallyClosed.of_comp_surjective h.left S.part.hom
  exact {}

theorem proper [Resolution] [CharZero k] : IsProper S.part.hom := by
  obtain ⟨T,_,_,_,f,hf⟩ := affine_source S.part
  obtain ⟨M,hM,-⟩ := Resolution.compactifyAffine T.hom inferInstance
  have : IsProper (base M.π).hom := IsProjective.isProper M.π
  have : ConnectedSpace M.Y :=
    connectedSpace_iff_univ.mpr (M.dense.closure_range ▸ (isConnected_range M.j.continuous).closure)
  let i : T ⟶ base M.π := Over.homMk _ M.over
  have : IsOpenImmersion i.left := inferInstanceAs (IsOpenImmersion M.j)
  have : Smooth (base M.π).hom := inferInstanceAs (Smooth M.π)
  exact proper_of_cover S f hf i
end

variable (S : ModuliSpace X)

omit [IsAlgClosed k] in
theorem trivial_family {Y : SchFT k} [ConnectedSpace Y.X]
    (g : base Y.π ⟶ S.P) (t u : Point Y) :
    S.points (t ≫ g) - S.points (u ≫ g) ∈ algTrivial X := by
  obtain ⟨t,rfl⟩ := (basePoint Y).surjective t
  obtain ⟨u,rfl⟩ := (basePoint Y).surjective u
  obtain ⟨L,e⟩ := rep (S.classify g)
  rw [S.fiber_points g e.symm t, S.fiber_points g e.symm u]
  exact trivial_slice L t u

section
variable [IsProper S.part.hom]

def variety : SchFT k :=
  have : IsSFT S.part.hom := {}
  ⟨_, S.part.hom⟩

theorem alg_eq : algTrivial X = S.same := by
  refine le_antisymm S.algTrivial_le ?_
  intro a ha
  obtain ⟨t,rfl⟩ := S.points.surjective a
  obtain ⟨t,rfl⟩ := (S.in_iff t).mp ((S.same_iff t).mp ha)
  obtain ⟨u,hu⟩ := (S.in_iff _).mp S.in_zero
  suffices S.points (t ≫ S.j) - S.points (u ≫ S.j) ∈ algTrivial X by
    rwa [hu,points_zero,sub_zero] at this
  have : ConnectedSpace S.variety.X := inferInstanceAs (ConnectedSpace S.part.left)
  exact trivial_family S (Y:=S.variety) S.j t u

theorem component (t u : star k ⟶ S.P) :
    clNS X (member X S t) = clNS X (member X S u) ↔ cc t = cc u := by
  rw [clNS,clNS,← points_cl,← points_cl, QuotientAddGroup.eq_iff_sub_mem]

  rw [S.alg_eq,← S.label_eq,label_points,label_points]

end

/-- Families in the neutral component. -/
def neutralFam (T : Base k) : AddSubgroup (Fam X T) :=
  AddSubgroup.ofSub {a | S.In (S.classify.symm a)}
    ⟨0,by
      have e : S.classify.symm 0 = toStar T ≫ S.zero :=
        S.classify.injective (by rw [Equiv.apply_symm_apply,classify_comp,classify_zero,map_zero])
      change S.In _
      rw [e]
      exact S.in_zero.comp _⟩
    (by
      intro a ha b hb
      rw [← sub_eq_add_neg]
      change S.In _
      have e : S.classify.symm (a - b) = S.minus (S.classify.symm a) (S.classify.symm b) :=
        S.classify.injective (by rw [Equiv.apply_symm_apply,classify_minus,
          Equiv.apply_symm_apply,Equiv.apply_symm_apply])
      exact e.symm ▸ S.in_minus _ _ ha hb)

theorem mem_neutral (f : T ⟶ S.P) : S.classify f ∈ S.neutralFam T ↔ S.In f := by
  change S.In (S.classify.symm (S.classify f)) ↔ _
  rw [Equiv.symm_apply_apply]

def neutralPull (f : T ⟶ U) : S.neutralFam U →+ S.neutralFam T :=
  ((pull f).comp (S.neutralFam U).subtype).codRestrict _ (by
    rintro ⟨a,ha⟩
    obtain ⟨g,rfl⟩ := S.classify.surjective a
    change pull f (S.classify g) ∈ S.neutralFam T
    rw [← classify_comp,mem_neutral]
    exact ((S.mem_neutral g).mp ha).comp f)

def coord : (T ⟶ S.part) ≃ S.neutralFam T :=
  Equiv.ofBijective (fun f => ⟨S.classify (f ≫ S.j),(S.mem_neutral _).mpr (S.in_j.comp f)⟩) (by
    constructor
    · intro f g h
      exact cancel_right S.j (S.classify.injective (congrArg Subtype.val h))
    · rintro ⟨x,h⟩
      obtain ⟨f,rfl⟩ := S.classify.surjective x
      obtain ⟨g,rfl⟩ := (S.in_iff f).mp ((S.mem_neutral f).mp h)
      exact ⟨_,rfl⟩)

theorem coord_comp (f : T ⟶ U) (g : U ⟶ S.part) :
    S.coord (f ≫ g) = S.neutralPull f (S.coord g) := by
  apply Subtype.ext
  change S.classify ((f ≫ g) ≫ _) = pull _ (S.classify _)
  rw [Category.assoc,classify_comp]

variable [IsProper S.part.hom]

def eval {R : Type} [CommRing R] (s : (Sp k).pt R) :
    S.variety.pt s ≃ (base s.hom ⟶ S.part) :=
  (AGp.evalOverRaw S.part s).symm

def present : AGp.Presentation S.variety where
  fiber s := S.neutralFam (base s.hom)
  coord s := (S.eval s).trans S.coord
  act φ h := S.neutralPull (Over.homMk (Sp.map φ) (congrArg Scheme.pt.hom h))
  naturality {R R'} _ _ {s s'} φ h x := by
    let f : base s'.hom ⟶ base s.hom := Over.homMk (Sp.map φ) (congrArg Scheme.pt.hom h)
    let g : base s.hom ⟶ S.part := S.eval s x
    rw [Equiv.trans_apply, Equiv.trans_apply]
    change _ = S.neutralPull f (S.coord g)
    rw [← S.coord_comp]
    exact congrArg S.coord (show _ = f ≫ g by ext : 1; rfl)

/-- Pic⁰. -/
def jac : AGp (Sp k) := S.present.obj

def jacEquiv {R : Type} [CommRing R] (s : (Sp k).pt R) :
    S.jac.pt s ≃+ S.neutralFam (base s.hom) := S.present.equiv s

theorem jacEquiv_def {R : Type} [CommRing R] (s : (Sp k).pt R) (x : S.jac.pt s) :
    S.jacEquiv s x = S.coord (S.eval s x) := rfl

lemma jac_av [AGp.ExpTheory] [CharZero k] : S.jac.AbVar := by
  have good : S.jac.Good :=
    ⟨AGp.ExpTheory.cartier _,
     S.part.hom.geometricallyConnected_iff_of_algClosed.mpr inferInstance⟩
  exact (S.jac.abVar_iff_of_field).mpr
    ⟨inferInstanceAs (IsProper S.part.hom),(S.jac.good_iff_of_field).mp good⟩

lemma smooth [AGp.ExpTheory] [CharZero k] : Smooth S.part.hom := S.jac_av.smooth

lemma projective [AGp.ExpTheory] [CharZero k] : IsProjective S.part.hom := S.jac_av.projective

end ModuliSpace
end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Moduli
