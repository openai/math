module

public import OAI.NumberTheory.Transcendence.Geo.Proj.LineScheme
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Affine

/-!
# Total space of line bundles

`Tot L` is a choice of total space of a family of line bundles (tuples of vectors).
Its coordinate functions live in pulled-back lines. This file develops construction and API
from universal properties and identifies total spaces as affine space where all lines have
frames. See `TotalSpaceExists` for availability when the family is finite.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.PeriodRelations

variable {ι : Type} {X Y Z : Scheme.{0}}

/-- A total space of the family `L`. -/
structure Tot (L : ι → X.Line) where
  space : Scheme.{0}
  π : space ⟶ X
  coord (i : ι) : space.Raw
  reg (i : ι) : (π.lineMap (L i)).Reg (coord i)
  universal {Y : Scheme.{0}} (f : Y ⟶ X) (s : ι → Y.Raw)
      (hs : ∀ i, (f.lineMap (L i)).Reg (s i)) :
    ∃ g : Y ⟶ space, g ≫ π = f ∧ ∀ i, g.rawMap (coord i) = s i
  hom_ext {Y : Scheme.{0}} {f g : Y ⟶ space}
      (hπ : f ≫ π = g ≫ π) (hc : ∀ i, f.rawMap (coord i) = g.rawMap (coord i)) : f = g

def TotalSpaceExists : Prop :=
  ∀ {ι : Type} [Finite ι] {X : Scheme.{0}} (L : ι → X.Line), Nonempty (Tot L)

namespace Tot

variable {L : ι → X.Line} (T : Tot L)

section
variable (f : Y ⟶ X) (s : ι → Y.Raw) (hs : ∀ i, (f.lineMap (L i)).Reg (s i))

def lift (hs : ∀ i, (f.lineMap (L i)).Reg (s i)) : Y ⟶ T.space :=
  (T.universal f s hs).choose

@[reassoc (attr := simp)]
theorem lift_π : T.lift f s hs ≫ T.π = f :=
  (T.universal f s hs).choose_spec.1

@[simp] theorem lift_coord (i : ι) : (T.lift f s hs).rawMap (T.coord i) = s i :=
  (T.universal f s hs).choose_spec.2 i

end

/-- Pullback. -/
abbrev pullOfSquare (f : Y ⟶ X) (p : Z ⟶ Y) (q : Z ⟶ T.space)
    (h : IsPullback p q f T.π) : Tot (fun i => f.lineMap (L i)) where
  space := Z
  π := p
  coord i := q.rawMap (T.coord i)
  reg i := by
    rw [← MonoidHom.comp_apply, ← Scheme.Hom.comp_lineMap, h.w]
    simpa using (T.reg i).pull q
  universal g s hs := by
    obtain ⟨l, hl, hl'⟩ := T.universal (g ≫ f) s fun i => by simpa using hs i
    refine ⟨h.lift g l hl.symm, h.lift_fst .., fun i => ?_⟩
    rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, h.lift_snd, hl']
  hom_ext {W a b} hp hc := by
    apply h.hom_ext hp
    apply T.hom_ext
    · rw [Category.assoc, Category.assoc, ← h.w, ← Category.assoc, hp, Category.assoc]
    · simpa using hc

abbrev pull (f : Y ⟶ X) : Tot (fun i => f.lineMap (L i)) :=
  T.pullOfSquare f _ _ (.of_hasPullback _ _)

/-- Canonical isomorphism. -/
def iso (U : Tot L) : T.space ≅ U.space where
  hom := U.lift T.π T.coord T.reg
  inv := T.lift U.π U.coord U.reg
  hom_inv_id := T.hom_ext (by simp) (by simp)
  inv_hom_id := U.hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem iso_hom_π (U : Tot L) : (T.iso U).hom ≫ U.π = T.π :=
  U.lift_π _ _ T.reg

@[reassoc (attr := simp)]
theorem iso_inv_π (U : Tot L) : (T.iso U).inv ≫ T.π = U.π :=
  T.lift_π _ _ U.reg

@[simp]
theorem iso_hom_coord (U : Tot L) (i : ι) :
    (T.iso U).hom.rawMap (U.coord i) = T.coord i :=
  U.lift_coord _ _ T.reg i

@[simp]
theorem iso_inv_coord (U : Tot L) (i : ι) :
    (T.iso U).inv.rawMap (T.coord i) = U.coord i :=
  T.lift_coord _ _ U.reg i

section
variable (a b : X.Raw) (ha : (1 : X.Line).Reg a) (hb : (1 : X.Line).Reg b)

/-- Fiber scaling by a regular function on the base. -/
def scale (ha : (1 : X.Line).Reg a) : T.space ⟶ T.space :=
  T.lift T.π (fun i => T.π.rawMap a * T.coord i)
    fun i => by simpa using (ha.pull T.π).mul (T.reg i)

@[reassoc (attr := simp)]
theorem scale_π : T.scale a ha ≫ T.π = T.π :=
  T.lift_π ..

@[simp] theorem scale_coord (i : ι) :
    (T.scale a ha).rawMap (T.coord i) = T.π.rawMap a * T.coord i :=
  T.lift_coord ..

theorem scale_one (h) : T.scale 1 h = 𝟙 _ :=
  T.hom_ext (by simp) (by simp)

theorem scale_mul : T.scale (a * b) (by simpa using ha.mul hb) = T.scale b hb ≫ T.scale a ha := by
  apply T.hom_ext (by simp)
  intro i
  simp only [Scheme.Hom.comp_rawMap, RingHom.comp_apply, scale_coord, map_mul]
  rw [← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, scale_π, mul_assoc]

end

section
open AffineSpace hiding coord

variable (u : ι → X.Rawˣ) (hu : ∀ i, (L i).Reg (u i).val)

private theorem reg_mul_inv_frame {f : Y ⟶ X} {s : Y.Raw} {i : ι}
    (hu : ∀ i, (L i).Reg (u i).val) (hs : (f.lineMap (L i)).Reg s) :
    Y.RegOn Set.univ (s * f.rawMap ↑((u i)⁻¹)) := by
  have : (1 : Y.Line).Reg (s * f.rawMap ↑((u i)⁻¹)) := by
    simpa using hs.mul ((hu i).inv.pull f)
  exact fun y _ => (this y).scheme

local notation "p" => 𝔸(ι; X) ↘ X

/-- If frames are given, affine space realizes a total space version. -/
abbrev ofFrames (hu : ∀ i, (L i).Reg (u i).val) : Tot L where
  space := 𝔸(ι; X)
  π := p
  coord i := raw X i * (p).rawMap (u i)
  reg i := ((hu i).pull p).left_mul' (regAt_raw i)
  universal f s hs := by
    obtain ⟨g, hg, hg'⟩ := exists_hom_raw f _ fun i => reg_mul_inv_frame u hu (hs i)
    refine ⟨g, hg, fun i => ?_⟩
    rw [map_mul, hg', ← RingHom.comp_apply _ (p).rawMap, ← Scheme.Hom.comp_rawMap, hg,
      mul_assoc, ← map_mul]
    simp
  hom_ext {Y f g} hp hc := by
    refine hom_ext_raw hp fun i => ?_
    specialize hc i
    rw [map_mul, map_mul,
      ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap,
      ← RingHom.comp_apply g.rawMap, ← Scheme.Hom.comp_rawMap, hp] at hc
    exact ((u i).isUnit.map _).mul_right_cancel hc

/-- Frames identify a total space with affine space. -/
def triv (hu : ∀ i, (L i).Reg (u i).val) : T.space ≅ 𝔸(ι; X) :=
  T.iso (ofFrames u hu)

@[reassoc (attr := simp)]
theorem triv_hom_over : (T.triv u hu).hom ≫ p = T.π :=
  T.iso_hom_π (ofFrames u hu)

@[reassoc (attr := simp)]
theorem triv_inv_π : (T.triv u hu).inv ≫ T.π = p :=
  T.iso_inv_π (ofFrames u hu)

@[simp]
theorem triv_inv_coord (i : ι) :
    (T.triv u hu).inv.rawMap (T.coord i) = raw X i * (p).rawMap (u i) :=
  T.iso_inv_coord (ofFrames u hu) i

@[simp]
theorem triv_hom_raw (i : ι) :
    (T.triv u hu).hom.rawMap (raw X i) = T.coord i * T.π.rawMap ↑((u i)⁻¹) := by
  have he : (T.triv u hu).hom.rawMap (raw X i * (p).rawMap (u i)) = T.coord i :=
    T.iso_hom_coord (ofFrames u hu) i
  rw [map_mul, ← RingHom.comp_apply, ← Scheme.Hom.comp_rawMap, triv_hom_over] at he
  rw [← he, mul_assoc, ← map_mul]
  simp

end

section

variable (f : Y ⟶ X) (u : ι → Y.Rawˣ)
  (hu : ∀ i, (f.lineMap (L i)).Reg (u i).val)

/-- Affine space parametrization after base change. -/
def chart (hu : ∀ i, (f.lineMap (L i)).Reg (u i).val) : 𝔸(ι; Y) ⟶ T.space :=
  ((T.pull f).triv u hu).inv ≫ pullback.snd _ _

theorem isPullback_chart : IsPullback (𝔸(ι; Y) ↘ Y) (T.chart f u hu) f T.π :=
  (IsPullback.of_hasPullback f T.π).of_iso ((T.pull f).triv u hu)
    (.refl _) (.refl _) (.refl _) (by simp) (by simp [chart]) (by simp) (by simp)

@[reassoc (attr := simp)]
theorem chart_π : T.chart f u hu ≫ T.π = 𝔸(ι; Y) ↘ Y ≫ f :=
  (T.isPullback_chart ..).w.symm

@[simp]
theorem chart_coord (i : ι) :
    (T.chart f u hu).rawMap (T.coord i) =
      AffineSpace.raw Y i * (𝔸(ι; Y) ↘ Y).rawMap (u i) := by
  rw [chart, Scheme.Hom.comp_rawMap, RingHom.comp_apply]
  exact (T.pull f).triv_inv_coord u hu i

instance [IsOpenImmersion f] : IsOpenImmersion (T.chart f u hu) := by
  unfold chart
  infer_instance

end

variable [Finite ι]

theorem exists_frames (L : ι → X.Line) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ u : ι → U.toScheme.Rawˣ, ∀ i, (U.ι.lineMap (L i)).Reg (u i).val := by
  choose v hv using fun i => (L i).exists_frame' x
  have : ∀ᶠ y in nhds x, ∀ i, (L i).RegAt y (v i).val :=
    Filter.eventually_all.mpr fun i => (hv i).eventually
  obtain ⟨U, hU, hopen, hx⟩ := mem_nhds_iff.mp this
  let V : X.Opens := ⟨U, hopen⟩
  exact ⟨V, hx, fun i => Units.map V.ι.rawMap.toMonoidHom (v i),
    fun i => (LineBundle.reg_pull_ι (s := (v i).val) V).mpr (fun _ hy => hU hy i)⟩

theorem locally_triv (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      ∃ e : (T.π ⁻¹ᵁ U).toScheme ≅ 𝔸(ι; U.toScheme),
        e.hom ≫ 𝔸(ι; U.toScheme) ↘ U.toScheme = T.π ∣_ U := by
  obtain ⟨U, hx, u, hu⟩ := exists_frames L x
  let T' := T.pullOfSquare _ _ _ (isPullback_morphismRestrict T.π U)
  exact ⟨U, hx, T'.triv u hu, T'.triv_hom_over u hu⟩

set_option backward.isDefEq.respectTransparency false in
instance : Smooth T.π := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @Smooth) fun x => ?_
  obtain ⟨U, hx, e, he⟩ := T.locally_triv x
  refine ⟨U, hx, ?_⟩
  rw [← he]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
instance : IsAffineHom T.π := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsAffineHom) fun x => ?_
  obtain ⟨U, hx, e, he⟩ := T.locally_triv x
  refine ⟨U, hx, ?_⟩
  rw [← he]
  infer_instance

end Tot
end OAI.NumberTheory.Transcendence.PeriodRelations
