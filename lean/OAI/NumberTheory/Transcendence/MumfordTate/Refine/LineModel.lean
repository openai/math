module

public import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Aligned
public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleAvoid
import OAI.NumberTheory.Transcendence.Geo.Point.Model
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective

/-!
# Models on which specified line bundles extend

For a projective scheme over an affine base, write each line bundle
as a quotient of pullbacks from projective spaces. Thus when
extending along a flat mono, we can simultaneously extend the
projective diagram and finitely many given lines per vertex, by
tracking these maps. Furthermore we can find aligned affine open
covers trivializing all the bundles.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Transcendence

namespace AlgebraicGeometry.SFT

variable {S T : Scheme.{0}} {X : SFT S}

/-- A line bundle extends (in Pic) along a morphism. -/
def LineExtends {X Y : Scheme.{0}} (g : X ⟶ Y) (L : X.Line) : Prop :=
  ∃ M, (g.lineMap M).Isomorphic L

lemma LineExtends.of_factors {X Y Z : Scheme.{0}}
    {f : X ⟶ Z} {L : X.Line} (h : LineExtends f L)
    {g : X ⟶ Y} (k : Y ⟶ Z) (e : g ≫ k = f) : LineExtends g L := by
  obtain ⟨M,h⟩ := h
  rw [← e, Scheme.Hom.comp_lineMap] at h
  exact ⟨k.lineMap M,h⟩

open CategoryTheory.Limits

private lemma extend_very {Y : SFT T} (hy : IsProjective Y.π)
    (f : X.X ⟶ Y.X) {L : X.X.Line} (h : L.IsVeryAmple X.π) :
    ∃ (Z : SFT T) (g : X.X ⟶ Z.X) (k : Z ⟶ Y),
      g ≫ k.hom = f ∧ IsProjective Z.π ∧ LineExtends g L := by
  obtain ⟨ι,_,m,_,hl⟩ := h
  let p : (Y.X ⨯ PSpace ι) ⟶ T := Limits.prod.fst ≫ Y.π
  have : IsProjective p := IsProjective.comp _ _
  have := IsProjective.isProper p
  have : IsSFT p := {}
  refine ⟨⟨_,p⟩,Limits.prod.lift f m,⟨Limits.prod.fst,rfl⟩,
    Limits.prod.lift_fst ..,(inferInstance : IsProjective p),?_⟩
  exact LineExtends.of_factors ⟨_,hl⟩ _ (Limits.prod.lift_snd ..)

variable [IsAffine S]

private lemma extend_one (hx : IsProjective X.π)
    {Y : SFT T} (hy : IsProjective Y.π)
    (f : X.X ⟶ Y.X) (L : X.X.Line) :
    ∃ (Z : SFT T) (g : X.X ⟶ Z.X) (k : Z ⟶ Y),
      g ≫ k.hom = f ∧ IsProjective Z.π ∧ LineExtends g L := by
  obtain ⟨H,ha⟩ := IsProjective.exists_isAmple X.π
  obtain ⟨n,hn,hL⟩ := ((ha.eventually_isVeryAmple X.π).and
    (ha.eventually_isVeryAmple_mul L X.π)).exists
  obtain ⟨Z,g,k,eg,hz,lg⟩ := extend_very hy f hn
  obtain ⟨W,u,v,eu,hw,M,hM⟩ := extend_very hz g hL
  obtain ⟨N,hN⟩ := lg.of_factors v.hom eu
  refine ⟨W,u,v ≫ k,?_,hw,N⁻¹ * M,?_⟩
  · rw [comp_hom, ← Category.assoc, eu, eg]
  · rw [map_mul, map_inv]
    simpa using hN.inv.mul hM

private lemma extend_many (hx : IsProjective X.π)
    {K : Type*} [Finite K] (L : K → X.X.Line) (u : S ⟶ T) :
    ∃ (Y : SFT T) (f : X.X ⟶ Y.X),
      IsProjective Y.π ∧ f ≫ Y.π = X.π ≫ u ∧
      ∀ k, LineExtends f (L k) := by
  classical
  let := Fintype.ofFinite K
  suffices ∀ s : Finset K, ∃ (Y : SFT T) (f : X.X ⟶ Y.X),
      IsProjective Y.π ∧ f ≫ Y.π = X.π ≫ u ∧
      ∀ k ∈ s, LineExtends f (L k) by simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨base T,X.π ≫ u,MorphismProperty.id_mem _ _, Category.comp_id _, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨Y,f,hy,e,h⟩ := ih
    obtain ⟨Z,g,p,eg,hz,hk⟩ := extend_one hx hy f (L k)
    refine ⟨Z,g,hz,?_,fun _ hi => ?_⟩
    · rw [← p.over, ← Category.assoc, eg, e]
    · rcases Finset.mem_insert.mp hi with rfl|hi
      · exact hk
      · exact (h _ hi).of_factors p.hom eg

/-- Extension simultaneously of a projective diagram and finitely
many line bundles on each vertex. -/
lemma exists_projective_line_model
    {J : Type*} [Category* J] [Finite J] [∀ j k : J, Finite (j ⟶ k)]
    (F : J ⥤ SFT S) (h : ∀ j, IsProjective (F.obj j).π)
    {K : J → Type*} [∀ j, Finite (K j)]
    (L : ∀ j, K j → (F.obj j).X.Line)
    (u : S ⟶ T) [Flat u] [Mono u] [QuasiCompact u] :
    ∃ (M : J ⥤ SFT T) (m : CartNat u F M),
      (∀ j, IsProjective (M.obj j).π) ∧
      (∀ j, IsSchemeTheoreticallyDominant (m.app j).hom) ∧
      ∀ j k, LineExtends (m.app j).hom (L j k) := by
  choose Y f hy e hl using fun j => extend_many (h j) (L j) u
  obtain ⟨M,m,hm,hd,hp⟩ := exists_projective_model_maps F h u Y hy f e
  refine ⟨M,m,hm,hd,fun j k => ?_⟩
  obtain ⟨p,hp⟩ := hp j
  exact (hl j k).of_factors p.hom hp

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X Y : Scheme.{0}}

/-- A bundle trivializes on a subset. -/
def Framed (L : X.Line) (s : Set X) : Prop :=
  ∃ u : X.𝒪.Rawˣ, L.RegOn s u

variable {L M : X.Line} {s t : Set X}

lemma Framed.mono (h : L.Framed s) (i : t ⊆ s) : L.Framed t :=
  let ⟨u,hu⟩ := h
  ⟨u, hu.mono i⟩

lemma Framed.pull (h : L.Framed s) (f : Y ⟶ X) :
    (f.lineMap L).Framed (f ⁻¹' s) :=
  let ⟨u,hu⟩ := h
  ⟨Units.map f.rawMap.toMonoidHom u, hu.pull f⟩

lemma Framed.transfer (h : L.Framed s) (e : L.Isomorphic M) :
    M.Framed s := by
  obtain ⟨v,rfl⟩ := e
  obtain ⟨u,hu⟩ := h
  exact ⟨v*u, ((X.reg_principalLine v).regOn _).mul hu⟩

lemma Framed.mul (h : L.Framed s) (k : M.Framed s) :
    (L * M).Framed s :=
  let ⟨u,hu⟩ := h
  let ⟨v,hv⟩ := k
  ⟨u*v, hu.mul hv⟩

lemma Framed.inv (h : L.Framed s) : L⁻¹.Framed s :=
  let ⟨u,hu⟩ := h
  ⟨u⁻¹, hu.inv⟩

lemma Reg.framed {a : X.Raw} (h : L.Reg a) : L.Framed (X.unitOpen a) :=
  ⟨_, (h.regOn _).unitize (fun _ => Scheme.isUnit_of_mem_unitOpen)⟩

private lemma frame_one (h : L.IsAmple) (M : X.Line) (hs : s.Finite) :
    ∃ U : X.Opens, s ⊆ U ∧ M.Framed U := by
  have hi : s ⊆ (⊤ : X.Opens) := Set.subset_univ _
  obtain ⟨n,⟨a,ha,-,ia,-⟩,b,hb,-,ib,-⟩ :=
    ((h.eventually_avoid hs hi).and
      (h.eventually_avoid_finset M
        (fun _ hx => hi (hs.mem_toFinset.mp hx)))).exists
  let U := X.unitOpen a ⊓ X.unitOpen b
  have fa : (L^n).Framed U := ha.framed.mono (fun _ hx => hx.1)
  have fb : (L^n * M).Framed U := hb.framed.mono (fun _ hx => hx.2)
  exact ⟨U,
    fun _ hx => ⟨ia hx, ib _ (hs.mem_toFinset.mpr hx)⟩,
    by simpa using fa.inv.mul fb⟩

lemma exists_affine_framed [IsAffine Y] (f : X ⟶ Y) (h : IsProjective f)
    {K : Type*} [Finite K] (M : K → X.Line) (hs : s.Finite) :
    ∃ U : X.Opens, s ⊆ U ∧ IsAffineOpen U ∧ ∀ k, (M k).Framed U := by
  obtain ⟨L,hL⟩ := IsProjective.exists_isAmple f
  choose U i e using fun k => frame_one hL (M k) hs
  have hi : s ⊆ ((⨅ k, U k) : X.Opens) := by
    rw [TopologicalSpace.Opens.coe_iInf]
    exact Set.subset_iInter i
  obtain ⟨V,ha,hv,le⟩ := hL.exists_affine_finite hs hi

  exact ⟨V,hv,ha,fun k => (e k).mono (le.trans (iInf_le _ k))⟩

end OAI.NumberTheory.Transcendence.LineBundle

namespace OAI.NumberTheory.Transcendence.Cube.Aligned

variable {S : Scheme.{0}} [IsAffine S]
    {J : Type} [SmallCategory J] [Finite J] [∀ j k : J, Finite (j ⟶ k)]

lemma exists_fine_fin
    (X : J ⥤ SFT S)
    (P : ∀ j, (X.obj j).X.Opens → Prop)
    (localize : ∀ j, ∀ s : Set (X.obj j).X, s.Finite →
      ∃ u : (X.obj j).X.Opens, s ⊆ u ∧ IsAffineOpen u ∧ P j u) :
    ∃ (n : ℕ) (A : Aligned (Fin n) X),
      ∀ j (a : Cube _), a.unop.Nonempty →
        IsAffineOpen (A.on j a) ∧ ∃ u, A.on j a ≤ u ∧ P j u := by
  obtain ⟨ι,_,A,h⟩ := exists_fine X P localize
  let e := (Fintype.equivFin ι).symm
  let B : Aligned (Fin (Fintype.card ι)) X := {
    U j i := A.U j (e i)
    covers j x := by
      obtain ⟨i,hx⟩ := A.covers j x
      exact ⟨e.symm i,by simpa⟩
    aligned f i := A.aligned f (e i)
  }
  refine ⟨_,B,fun j a ha => ?_⟩
  have k (i) : IsAffineOpen (B.U j i) ∧ ∃ u, B.U j i ≤ u ∧ P j u := by
    have eq : B.U j i = A.on j (one (e i)) := by ext x; simp [B,A.mem_on]
    rw [eq]
    exact h _ _ (by simp)

  refine ⟨B.affine_on j (fun i => (k i).1) ha, ?_⟩
  obtain ⟨i,hi⟩ := ha
  obtain ⟨u,le,hu⟩ := (k i).2
  exact ⟨u, iInf_le_of_le ⟨i,hi⟩ le, hu⟩

lemma exists_framed
    (X : J ⥤ SFT S) (h : ∀ j, IsProjective (X.obj j).π)
    {K : J → Type*} [∀ j, Finite (K j)]
    (L : ∀ j, K j → (X.obj j).X.Line) :
    ∃ (n : ℕ) (A : Aligned (Fin n) X),
      ∀ j (a : Cube _), a.unop.Nonempty →
        IsAffineOpen (A.on j a) ∧ ∀ k, (L j k).Framed (A.on j a) := by
  obtain ⟨n,A,hA⟩ := exists_fine_fin X
    (fun j u => ∀ k, (L j k).Framed u)
    (fun j _ hs => LineBundle.exists_affine_framed _ (h j) (L j) hs)
  refine ⟨n,A,fun j a ha => ?_⟩
  obtain ⟨hf,u,le,hu⟩ := hA j a ha
  exact ⟨hf,fun k => (hu k).mono le⟩

end OAI.NumberTheory.Transcendence.Cube.Aligned
