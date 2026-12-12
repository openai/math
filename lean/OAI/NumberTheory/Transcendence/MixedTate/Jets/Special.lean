module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.LevelDatum
import OAI.NumberTheory.Transcendence.Geo.Point.ExtGeom

/-!
# Special subvarieties and their algebraic dimension

Special images are closed subvarieties by the slice-model theorem on
subdomains. The Mumford–Tate subdomain at any point gives the smallest
special subvariety through it.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Matrix Groups Topology Exponential.Siegel CategoryTheory AlgebraicGeometry Analytic
open scoped Matrix.Norms.Elementwise

variable {S : Var}

lemma dimClosed_mono : Monotone (@dimClosed S) :=
  fun _ _ h => (IsEmbedding.inclusion (closure_mono (Set.image_mono h))).topologicalKrullDim_le

lemma dimClosed_range {Z : Var} (i : Z ⟶ S) [IsClosedImmersion i.hom] :
    dimClosed (Set.range (i.pt : pts Z → _)) = topologicalKrullDim Z.X := by
  have e := i.hom.isClosedEmbedding
  have r : (fun s : pts S => s.1.support) '' Set.range i.pt =
      i.hom '' Set.range (fun s : pts Z => s.1.support) := by
    rw [← Set.range_comp, ← Set.range_comp]
    rfl
  rw [dimClosed, r, e.isClosedMap.closure_image_eq_of_continuous e.continuous,
    (Z.denseRange_geom kemb).closure_range, Set.image_univ]
  exact (e.isEmbedding.toHomeomorph.isHomeomorph.topologicalKrullDim_eq _).symm

namespace Adapter

variable {n : Type} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
variable {x : HMap n} {g : ℕ}
variable (A : Adapter G x g) (u : Dom A.D → pts S)

/-- Uniformized image from a subset of domain. -/
def image (D : Set (HMap n)) : Set (pts S) :=
  u '' {τ | (A.ident τ).val ∈ D}

lemma image_mono : Monotone (A.image u) :=
  fun _ _ h => Set.image_mono (fun _ hz => h hz)

/-- Image from the smallest subdomain through τ. -/
def mtImage (τ : Dom A.D) : Set (pts S) :=
  A.image u (domain (mt (A.ident τ).val) (A.ident τ).val)

lemma mem_mtImage (τ) : u τ ∈ A.mtImage u τ :=
  ⟨τ,mem_domain _ _,rfl⟩

lemma special_mtImage [Domains] (τ) : A.Special u (A.mtImage u τ) := by
  have hy := (A.ident τ).prop
  have sd := Domains.mt_subdatum A hy
  exact ⟨_,_,sd, (domain_mono sd.le).trans (domain_eq hy).symm.subset,rfl⟩

variable {Γ : Subgroup G}

lemma image_move (hm : Model A.D (A.level Γ) S u)
    {a : G} (ha : a ∈ Γ) (hr : Γ ≤ subpoints G ℚ)
    (hmov : Set.MapsTo (conjH a.val) (domain G x) (domain G x))
    {D} (hs : D ⊆ domain G x) :
    A.image u (conjH a.val '' D) = A.image u D := by
  have eq {t z} (h : conjH a.val (A.ident t).val = (A.ident z).val) :
      u t = u z := (hm.orbit ..).mpr ((A.level_orbit hr ..).mpr ⟨_,ha,h⟩)
  apply Set.Subset.antisymm
  · rintro _ ⟨z,⟨y,hy,hz⟩,rfl⟩
    exact ⟨A.ident.symm ⟨_,hs hy⟩,by simpa,eq (by simpa)⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨A.ident.symm ⟨_,hmov (A.ident t).prop⟩,
      ⟨_,ht, by simp⟩, (eq (by simp)).symm⟩

lemma through [Domains] (hr : Γ ≤ subpoints G ℚ) (hm : Model A.D (A.level Γ) S u)
    {W} (hW : A.Special u W) {τ} (hτ : u τ ∈ W) :
    ∃ H, Subdatum G x H (A.ident τ).val ∧ W = A.image u (domain H (A.ident τ).val) := by
  obtain ⟨H,y,sd,hs,rfl⟩ := hW
  obtain ⟨t,ht,he⟩ := hτ
  obtain ⟨a,ha,hconj⟩ := (A.level_orbit hr ..).mp ((hm.orbit ..).mp he)
  have hrat := mem_subpoints.mp (hr ha)
  have hb := conjH_bijOn_self a.prop (hrat.of_rat ℝ) (A.ident t).prop
    (hconj.symm ▸ (A.ident τ).prop)
  have eq := A.image_move u hm ha hr hb.mapsTo hs
  rw [domain_eq ht, image_domain (hrat.of_rat ℝ)] at eq
  rw [domain_eq ht, ← hconj]
  exact ⟨_,(sd.change ht).conj a.prop hrat,eq.symm⟩

lemma mtImage_subset [Domains] (hr : Γ ≤ subpoints G ℚ) (hm : Model A.D (A.level Γ) S u)
    {W} (hW : A.Special u W) {τ} (hτ : u τ ∈ W) :
    A.mtImage u τ ⊆ W := by
  obtain ⟨H,sd,rfl⟩ := A.through u hr hm hW hτ
  exact A.image_mono u (domain_mono sd.datum.mt_le)

variable [Models] (hgl : GoodLevel A.D (A.level Γ)) (hm : Model A.D (A.level Γ) S u)

include hgl hm

lemma subdomain_image {B : Set (HMap n)} {D : Loc g} (hp : A.pullback B = loc D)
    (t : Dom D) :
    ∃ (Z : Var) (i : Z ⟶ S),
      IsIntegral Z.X ∧ IsClosedImmersion i.hom ∧ A.image u B = Set.range i.pt ∧
      dimClosed (A.image u B) = topologicalKrullDim Z.X ∧ dimClosed (A.image u B) = cdim t := by
  have hs : loc D ⊆ loc A.D := hp ▸ A.pullback_subset _
  have eq : A.image u B = Set.range (u ∘ Set.inclusion hs) := by
    ext
    refine ⟨?_, ?_⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z.val, hp ▸ (A.mem_pullback ..).mpr hz⟩,rfl⟩
    · rintro ⟨z,rfl⟩
      exact ⟨Set.inclusion hs z,(A.mem_pullback ..).mp (hp.symm ▸ z.prop),rfl⟩
  obtain ⟨Z,i,hz,hi,he,hd⟩ := Models.subdomain _ _ hgl hm _ hs ⟨_,t.prop⟩
  rw [eq, he, dimClosed_range]
  exact ⟨Z,i,hz,hi,rfl,rfl,hd t⟩

variable [Domains]

lemma dim_mtImage (τ) : dimClosed (A.mtImage u τ) = mtDim τ.val := by
  have h := Domains.sym_loc (Domains.sym_mt τ.prop.1)
  obtain ⟨_,_,_,_,_,_,he⟩ := A.subdomain_image u hgl hm (Domains.ident_mt_domain A τ) ⟨_,h⟩
  rw [mtDim, dite_eq_left h]
  exact he

variable (hr : Γ ≤ subpoints G ℚ)
include hr

lemma least (τ) :
    IsLeast {d : WithBot ℕ∞ | ∃ W, A.Special u W ∧ u τ ∈ W ∧ dimClosed W = d}
      (mtDim τ.val) := by
  rw [← A.dim_mtImage u hgl hm τ]
  refine ⟨⟨_, A.special_mtImage u τ, A.mem_mtImage u τ, rfl⟩, ?_⟩
  rintro _ ⟨W,hW,hτ,rfl⟩
  exact dimClosed_mono (A.mtImage_subset u hr hm hW hτ)

lemma minDim_eq (τ) : A.minDim u (u τ) = mtDim τ.val := by
  rw [minDim, (A.least u hgl hm hr τ).csInf_eq]
  simp

theorem specialFacts : SpecialFacts A u where
  algebraic := by
    rintro _ ⟨H,y,sd,hs,rfl⟩
    have hy := hs (mem_domain H y)
    obtain ⟨D,hD⟩ := Domains.ident_subdomain A sd hy
    let t := A.ident.symm ⟨y,hy⟩
    have ht : t.val ∈ loc D := by
      rw [← hD, mem_pullback]
      simpa [t] using mem_domain H y
    obtain ⟨Z,i,hz,hi,he,hd,-⟩ := A.subdomain_image u hgl hm hD ⟨_,ht⟩
    exact ⟨Z,i,hz,hi,he,hd⟩
  least s := by
    obtain ⟨τ,rfl⟩ := hm.surj s
    rw [A.minDim_eq u hgl hm hr]
    exact A.least u hgl hm hr τ
  eq_mt := A.minDim_eq u hgl hm hr

end Adapter

end OAI.NumberTheory.Transcendence.MixedTate.Jets
