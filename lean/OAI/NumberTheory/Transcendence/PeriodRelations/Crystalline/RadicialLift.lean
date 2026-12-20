module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.LogAxes
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Radicial power maps of axes, and lifting

An affine family with axes in characteristic p has its
relative Frobenius controlled by the power map on the axes.
It even lifts, cartesian on the polynomial coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline

open CategoryTheory AlgebraicGeometry Limits

set_option maxHeartbeats 18000

section

private lemma iso_surj_open {X Y : Scheme} (f : X ⟶ Y) [IsOpenImmersion f]
    (s : Function.Surjective f) : IsIso f :=
  have : Epi f.base := ConcreteCategory.epi_of_surjective _ s
  IsOpenImmersion.isIso f

variable (p : ℕ) [Fact p.Prime] {X Y : Scheme}

private lemma iso_etale_power (f : X ⟶ Y) [Etale f] (g : Y ⟶ X)
    (hx : (p : Γ(X, ⊤)) = 0) (hy : (p : Γ(Y, ⊤)) = 0)
    (e : f ≫ g = X.frobenius p hx) (e' : g ≫ f = Y.frobenius p hy) :
    IsIso f := by
  have h := (pullback.fst f f).natCast_zero p hx
  have d : (pullback.fst f f ≫ X.frobenius p hx) ≫ pullback.diagonal f = (pullback f f).frobenius p h := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.diagonal_fst, Category.comp_id, Scheme.frobenius_naturality p h]
    rw [Category.assoc, pullback.diagonal_snd, Category.comp_id, ← Scheme.frobenius_naturality p h hx,
      ← e, pullback.condition_assoc]
  have : Mono f := (pullback.isIso_diagonal_iff f).mp (iso_surj_open _ (fun x =>
    ⟨_, congr($(d) x)⟩))
  have := IsOpenImmersion.of_flat_of_mono f
  exact iso_surj_open f (fun y => ⟨_, congr($(e') y)⟩)

lemma etale_power (f : X ⟶ Y) [Etale f] (hx : (p : Γ(X, ⊤)) = 0)
    (hy : (p : Γ(Y, ⊤)) = 0) :
    IsPullback (X.frobenius p hx) f f (Y.frobenius p hy) := by
  have e := (Scheme.frobenius_naturality p hx hy f).symm
  let t := pullback.lift _ _ e
  have : Etale (t ≫ pullback.snd _ _) := by unfold t; rw [pullback.lift_snd]; infer_instance
  have := Etale.of_comp t (pullback.snd _ _)
  have : IsIso t := by
    refine iso_etale_power p t (pullback.fst _ _) hx
      ((pullback.fst f _).natCast_zero p hx) (pullback.lift_fst ..) ?_
    apply pullback.hom_ext
    · rw [Category.assoc, ← Scheme.frobenius_naturality p _ hx]
      unfold t
      rw [pullback.lift_fst]
    rw [Category.assoc, ← Scheme.frobenius_naturality p _ hy]
    unfold t
    rw [pullback.lift_snd, pullback.condition]
  exact .of_iso_pullback ⟨e⟩ (asIso t) (pullback.lift_fst ..) (pullback.lift_snd ..)

end

variable {R S ι : Type} [CommRing R] [CommRing S] {X Y : Fam R} {U V : Fam S}

lemma Across.over_power {σ : R →+* S} (f : Across σ U X) :
    f.hom.hom ≫ X.π.hom = U.π.hom ≫ Sp.map σ :=
  congrArg LogSch.Hom.hom f.w

lemma Across.over_id (f : Across (.id _) X Y) :
    f.hom.hom ≫ Y.π.hom = X.π.hom := by
  rw [over_power, Sp.map_id]
  exact Category.comp_id _

variable (p : ℕ) {z : ι → X.log.Raw} {w : ι → Y.log.Raw} (hx : Axes X z) (hy : Axes Y w)

namespace Axes

abbrev stretch := Sp.map (MvPolynomial.expand (σ := ι) (R := R) p).toRingHom

lemma stretch_comm (σ : R →+* S) :
    Sp.map (MvPolynomial.map σ (σ := ι)) ≫ stretch p =
      stretch p ≫ Sp.map (MvPolynomial.map σ) := by
  rw [stretch, stretch, ← Sp.map_comp, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (MvPolynomial.map_expand p σ))

lemma stretch_over :
    stretch (R := R) (ι := ι) p ≫ Sp.map MvPolynomial.C = Sp.map MvPolynomial.C := by
  rw [stretch, ← Sp.map_comp]
  exact congrArg Sp.map (RingHom.ext (MvPolynomial.expand_C p))

lemma stretch_coord (i : ι) :
    (hx.projection ≫ stretch p).spCoord (MvPolynomial.X i) =
      X.log.raw (z i ^ p) := by
  rw [stretch, Scheme.Hom.spCoord_comp_map, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, MvPolynomial.expand_X, map_pow, proj_X, map_pow]

lemma stretch_right {f : Across (.id _) X Y}
    (e : ∀ i, f.hom.rawMap (w i) = z i ^ p) :
    f.hom.hom ≫ hy.projection = hx.projection ≫ stretch p := by
  apply poly_ext
  · rw [Category.assoc, Category.assoc, stretch_over, proj_over, proj_over, Across.over_id]
  intro i
  rw [stretch_coord, Scheme.Hom.comp_spCoord, proj_X, ← LogSch.Hom.comm_raw, e]

lemma projection_bc {σ : R →+* S} {j : Across σ U X} (c : j.IsBC)
    {u : ι → U.log.Raw} (hu : Axes U u)
    (e : ∀ i, j.hom.rawMap (z i) = u i) :
    IsPullback j.hom.hom hu.projection hx.projection (Sp.map (MvPolynomial.map σ)) := by
  refine .of_bot ?_ (poly_ext ?_ ?_) (polynomial_square σ)
  · rw [proj_over, proj_over]
    exact c.sq
  · rw [Category.assoc, Category.assoc, (polynomial_square σ).w, ← Category.assoc _ _ (Sp.map σ),
      proj_over, proj_over, Across.over_power]
  intro i
  rw [Scheme.Hom.comp_spCoord, proj_X, ← LogSch.Hom.comm_raw, e,
    Scheme.Hom.spCoord_comp_map, MvPolynomial.map_X, proj_X]

structure Power (f : Across (.id _) X Y) : Prop where
  coord (i : ι) : f.hom.rawMap (w i) = z i ^ p
  sq : IsPullback f.hom.hom hx.projection hy.projection (stretch p)

namespace Power

include hx in
private lemma reg_pow (i) (x : X.X) : X.log.RegAt x (z i ^ p) := by
  induction p with
  | zero => rw [pow_zero]; exact Sheets.regAt_one _ _
  | succ _ ih => rw [pow_succ]; exact ih.mul ((hx x).reg i)

lemma create_aux {f : X.X ⟶ Y.X}
    (sq : IsPullback f hx.projection hy.projection (stretch p)) :
    ∃ g : Across (.id _) X Y, g.hom.hom = f ∧ Power p hx hy g := by
  have e : ∀ i, f.rawMap (Y.log.raw (w i)) = X.log.raw (z i ^ p) := fun i => by
    rw [← hy.proj_X, ← Scheme.Hom.comp_spCoord, sq.w, stretch_coord]
  obtain ⟨g, rfl, eg⟩ := hy.lift f (fun i => z i ^ p) (fun i x _ => reg_pow p hx i x) e
  refine ⟨⟨g, LogSch.toUnits_ext ?_⟩, rfl, eg, sq⟩
  change g.hom ≫ Y.π.hom = X.π.hom ≫ Sp.map (.id _)
  rw [← hy.proj_over, ← Category.assoc, sq.w, Category.assoc,
    stretch_over, proj_over, Sp.map_id]
  exact (Category.comp_id _).symm

lemma create [Finite ι] [IsAffine Y.X] :
    ∃ (X : Fam R) (z : ι → X.log.Raw) (hx : Axes X z) (f : Across (.id _) X Y),
      IsAffine X.X ∧ Power p hx hy f := by
  have := hy.proj_etale
  obtain ⟨T, j, i, sq⟩ : ∃ (T : Scheme) (j : T ⟶ _) (i : T ⟶ _), IsPullback i j hy.projection (stretch p) :=
    ⟨_, _, _, .of_hasPullback ..⟩
  have et : Etale j :=
    MorphismProperty.of_isPullback (P := @Etale) sq inferInstance
  revert i
  refine Axes.induction T j et ?_
  intro X z hx i sq
  obtain ⟨f, -, h⟩ := create_aux p hx hy sq
  have : IsAffineHom i :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) sq.flip inferInstance
  exact ⟨_, _, _, _, isAffine_of_isAffineHom i, h⟩

variable {p hx hy} {f : Across (.id _) X Y}
  {t : ι → U.log.Raw} {s : ι → V.log.Raw} {hu : Axes U t} {hv : Axes V s}
  {g : Across (.id _) U V}
  {σ : R →+* S} {j : Across σ U X} {k : Across σ V Y}

lemma bc (m : Power p hx hy f) (cj : j.IsBC) (ck : k.IsBC)
    (e : j.hom ≫ f.hom = g.hom ≫ k.hom) :
    Power p (hx.bc cj) (hy.bc ck) g := by
  have a (i) : g.hom.rawMap (k.hom.rawMap (w i)) = j.hom.rawMap (z i) ^ p := by
    rw [← map_pow, ← m.coord]
    exact congr($(e).rawMap (w i)).symm
  refine ⟨a, .of_right ?_ (stretch_right p _ _ a) (hy.projection_bc ck _ (fun _ => rfl))⟩
  rw [← stretch_comm, ← (show j.hom.hom ≫ f.hom.hom = g.hom.hom ≫ k.hom.hom from congr($(e).hom))]
  exact (hx.projection_bc cj _ (fun _ => rfl)).paste_horiz m.sq

lemma descend (m : Power p hx hy f) (n : Power p hu hv g) (ck : k.IsBC)
    (c : ∀ i, k.hom.rawMap (w i) = s i) :
    ∃ j : Across σ U X, j.IsBC ∧ j.hom ≫ f.hom = g.hom ≫ k.hom := by
  have net := n.sq.paste_horiz (hy.projection_bc ck hv c)
  rw [← stretch_comm] at net
  obtain ⟨i, d, q⟩ : ∃ i : U.X ⟶ X.X, i ≫ f.hom.hom = g.hom.hom ≫ k.hom.hom ∧
      i ≫ hx.projection = hu.projection ≫ Sp.map (MvPolynomial.map σ) :=
    ⟨m.sq.lift _ _ (net.w.trans (Category.assoc ..).symm), m.sq.lift_fst .., m.sq.lift_snd ..⟩
  obtain ⟨j, cj, rfl, a⟩ := hx.bc_lift hu (.of_right (by rw [d]; exact net) q m.sq)
  refine ⟨j, cj, hy.hom_ext d (fun r => ?_)⟩
  change j.hom.rawMap (f.hom.rawMap (w r)) = g.hom.rawMap (k.hom.rawMap (w r))
  rw [c, m.coord, n.coord, map_pow, a]

lemma raise [Finite ι] (n : Power p hu hv g) [IsAffine V.X] (surj : Function.Surjective σ) :
    ∃ (X Y : Fam R) (z : ι → X.log.Raw) (w : ι → Y.log.Raw)
      (hx : Axes X z) (hy : Axes Y w) (f : Across (.id _) X Y)
      (j : Across σ U X) (k : Across σ V Y),
      IsAffine X.X ∧ IsAffine Y.X ∧ Power p hx hy f ∧ j.IsBC ∧ k.IsBC ∧
      j.hom ≫ f.hom = g.hom ≫ k.hom := by
  obtain ⟨Y, w, k, ay, hy, ck, c⟩ := hv.raise surj
  obtain ⟨X, z, hx, f, ax, m⟩ := create p hy
  obtain ⟨j, cj, e⟩ := m.descend n ck c
  exact ⟨_, _, _, _, _, _, _, _, _, ax, ay, m, cj, ck, e⟩

end Power
end Axes

section

variable [Fact p.Prime] [CharP R p]

omit [Fact p.Prime] in
lemma modFam (X : Fam R) : X.total.IsMod p :=
  X.π.hom.natCast_zero p (Diagram.base_mod p)

lemma Axes.stretch_frob : stretch p ≫ Sp.map (MvPolynomial.map (frobenius R p)) =
    (Sp (MvPolynomial ι R)).frobenius p (Scheme.natCast_zero_Sp p (CharP.cast_eq_zero _ _)) := by
  rw [Scheme.frobenius_Sp, stretch, ← Sp.map_comp]
  congr 1
  apply MvPolynomial.ringHom_ext <;> simp [frobenius_def]

lemma Axes.power_frob [Finite ι]
    {j : Across (frobenius R p) Y X} (c : j.IsBC)
    {f : Across (.id _) X Y} (e : f.hom ≫ j.hom = LogSch.frob p (modFam p X)) :
    Power p hx (hx.bc c) f := by
  have a (i) : f.hom.rawMap (j.hom.rawMap (z i)) = z i ^ p := by
    change (f.hom ≫ j.hom).rawMap _ = _
    rw [e, LogSch.frob_rawMap]
  refine ⟨a, .of_right ?_ (stretch_right p _ _ a) (hx.projection_bc c _ fun _ => rfl)⟩
  have eq : f.hom.hom ≫ j.hom.hom = X.X.frobenius p (modFam p X) :=
    congrArg LogSch.Hom.hom e
  rw [eq, stretch_frob]
  have := hx.proj_etale
  exact etale_power ..

end

end OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline
