module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Nilpotents
public import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

/-!
# Tangents and integral parameters

For a smooth group at a complete local base: use the panel's
coordinates to produce a basis of its Lie module, extending
canonically over local algebras.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar DualNumber

variable {S : Scheme.{0}} {O R T : Type} [CommRing O] [CommRing R] [CommRing T]
  [IsLocalRing R] [IsLocalRing T]
  {ι : Type}

/-- Trivialization of a Lie module. -/
structure Staff (X : AGp S) (ι : Type) where
  b {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : Module.Basis ι R (X.Lie s)
  natural {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} {t : S.pt T} (φ : R →+* T) (e : s.map φ = t) (i) :
    X.lieMap φ e (b s i) = b t i

namespace Panel

variable [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
  [IsTopologicalRing O] [CompactSpace O] [T2Space O]
  {X : AGp (Sp O)} {s : (Sp O).pt R} {t : (Sp O).pt T}
  (P : Panel (stock O) X ι)

def rod (i : ι) := (P.j.rawMap_surjective (P.e.rawMap (AffineSpace.raw _ i))).choose

lemma rod_pull (i : ι) :
    P.j.rawMap (P.rod i) = P.e.rawMap (AffineSpace.raw _ i) :=
  (P.j.rawMap_surjective _).choose_spec

lemma zero_in (s : (Sp O).pt R) : (0 : X.pt s).val.support ∈ Set.range P.j := by
  let u := P.peek (𝟙 _) 0
  have h : P.j.pt (u.map s.toRingHom) = (0 : X.pt s).val := by
    unfold u
    rw [Scheme.pt.pt_map,j_peek,AddSubgroup.coe_zero,X.map_zero_val _ (stock_map s)]
  rw [← h,Scheme.pt.support_pt]
  exact Set.mem_range_self _

lemma rod_reg (x) (h : x ∈ Set.range P.j) (i) : X.alg.X.RegAt x (P.rod i) := by
  obtain ⟨y,rfl⟩ := h
  rw [← P.j.regAt_rawMap_iff, rod_pull]
  apply Scheme.RegAt.map; exact AffineSpace.regAt_raw ..

lemma rod_chart [Finite ι] (x) (h : x ∈ Set.range P.j) :
    X.alg.π.Chart x (fun i => P.rod i x) :=
  let ⟨_,h⟩ := h
  h ▸ (Scheme.Hom.chart_iff_affineSpace P.j P.e P.over
    (fun i => (P.rod_pull i).symm) _).mpr (P.e.etaleAt _)

lemma pos_eval {a : Jar (Sp O)} (f : stock O ⟶ a) (x) (i) :
    P.pos f x i = x.val.val.eval (P.rod i) := by
  rw [← P.j_peek f x,Scheme.pt.eval_pt,rod_pull,← Scheme.pt.eval_pt,AffineSpace.eval_raw]
  rfl

variable [Finite ι]

omit [Finite ι] in
lemma palette_eval {a : Jar (Sp O)} (f : stock O ⟶ a) (x) (i) :
    (P.palette.showAt f x i : a) =
      x.val.val.eval (P.rod i) - (0 : X.pt a.s).val.eval (P.rod i) := by
  rw [P.coord]
  exact congrArg₂ (· - ·) (P.pos_eval f x i) (P.pos_eval f 0 i)

def speed (s : (Sp O).pt R) : X.Lie s ≃ₗ[R] (ι → R) :=
  (Lie.tanEquiv X s).trans <|
    LinearEquiv.ofBijective _ (P.rod_chart _ (P.zero_in s)).bijective_tangentEval

lemma speed_apply (v : X.Lie s) (i) : P.speed s v i = v.tan.raw (P.rod i) := rfl

lemma speed_lie (φ : R →+* T) (e : s.map φ = t) (v) (i) :
    P.speed t (X.lieMap φ e v) i = φ (P.speed s v i) :=
  lieMap_raw_of_reg φ e _ _ (P.rod_reg _ (P.zero_in s) i)

lemma palette_bud {a : Jar (Sp O)} (f : stock O ⟶ a.dual) (v) (i) :
    (P.palette.showAt f (bud X a v) i : a.dual) = ⟨0,P.speed a.s v i⟩ := by
  rw [palette_eval, show (0 : X.pt a.dual.s) = (0 : X.Lie a.s).dualPt from (dualPt_zero ..).symm,
    show (bud X a v).val = v.dualPt from rfl,eval_dualPt,eval_dualPt]
  change ((_,_) : a.R[ε]) - _ = _
  ext <;> simp [speed_apply]

def staff : Staff X ι where
  b s := Module.Basis.ofEquivFun (P.speed s)
  natural := by
    classical
    intro R T _ _ _ _ s t φ e i
    apply (P.speed t).injective
    funext j
    rw [speed_lie]
    simp [Pi.single_apply]

lemma staff_equiv (s : (Sp O).pt R) : (P.staff.b s).equivFun = P.speed s := by simp [staff]

end Panel

lemma exists_staff [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    (X : AGp (Sp O)) [Smooth X.alg.π] :
    ∃ (ι : Type) (_ : Finite ι), Nonempty (Staff X ι) :=
  let ⟨ι,_,⟨P⟩⟩ := exists_panel (stock O) X
  ⟨ι,‹_›,⟨P.staff⟩⟩

section Staff

variable {X Y : AGp S} {a b c : Jar S} {s : S.pt R} {t : S.pt T}

namespace Staff
variable (P : Staff X ι)

include P in
lemma span (φ : R →+* T) (e : s.map φ = t) :
    Submodule.span T (Set.range (X.lieMap φ e)) = ⊤ := by
  apply top_unique
  rw [← (P.b t).span_eq]
  exact Submodule.span_mono (Set.range_subset_iff.mpr fun i => ⟨_, P.natural φ e i⟩)

lemma natural_ext (φ : R →+* T) (e : s.map φ = t)
    (u : X.Lie s →ₗ[R] Y.Lie s) (v : X.Lie t →ₗ[T] Y.Lie t)
    (h : ∀ i, Y.lieMap φ e (u (P.b s i)) = v (P.b t i))
    (w) : Y.lieMap φ e (u w) = v (X.lieMap φ e w) := by
  have : (Y.lieMap φ e).comp u = v.comp (X.lieMap φ e) :=
    (P.b s).ext (by simp [h,P.natural])
  exact DFunLike.congr_fun this w

variable {S' : Scheme.{0}} {X' : AGp S'} {u : S' ⟶ S}

def pull (α : Cart u X' X) : Staff X' ι where
  b t := (P.b _).map (α.d rfl).symm
  natural φ e i := (α.d rfl).injective (by
    rw [α.d_lieMap rfl rfl φ e (by rw [← Scheme.pt.pt_map,e])]
    simp [P.natural])

lemma pull_b (α : Cart u X' X) {s' : S'.pt R} (e : u.pt s' = s) (i) :
    α.d e ((P.pull α).b s' i) = P.b s i := by
  subst s; simp [pull]

end Staff

/-- A natural linear family. -/
structure Rod (X Y : AGp S) where
  atPt {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) : X.Lie s →ₗ[R] Y.Lie s
  natural {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : S.pt R} {t : S.pt T} (φ : R →+* T) (e : s.map φ = t) (v) :
    atPt t (X.lieMap φ e v) = Y.lieMap φ e (atPt s v)

def Rod.pull {S' : Scheme.{0}} {X' Y' : AGp S'} {u : S' ⟶ S}
    (r : Rod X Y) (α : Cart u X' X) (β : Cart u Y' Y) : Rod X' Y' where
  atPt _ := (β.d rfl).symm.toLinearMap ∘ₗ r.atPt _ ∘ₗ (α.d rfl).toLinearMap
  natural φ e v := (β.d rfl).injective (by
    rw [β.d_lieMap rfl rfl φ e (by rw [← Scheme.pt.pt_map,e])]
    simp [α.d_lieMap rfl rfl φ e (by rw [← Scheme.pt.pt_map,e]),r.natural])

lemma Rod.pull_apply {S' : Scheme.{0}} {X' Y' : AGp S'} {u : S' ⟶ S}
    (r : Rod X Y) (α : Cart u X' X) (β : Cart u Y' Y) {s' : S'.pt R} (e : u.pt s' = s) (v) :
    β.d e ((r.pull α β).atPt s' v) = r.atPt s (α.d e v) := by subst s; simp [pull]

def Jar.dPour (f : a ⟶ b) : a.dual ⟶ b.dual := ⟨mapCoeff f.val,thick_map _ f.along⟩

lemma up_dPour (f : a ⟶ b) : a.up ≫ dPour f = f ≫ b.up :=
  Pour.ext (mapCoeff_comp_algebraMap _)

lemma bud_lieMap (f : a ⟶ b) (v) :
    bud X b (X.lieMap f.val f.along v) = relay X (dPour f) (bud X a v) :=
  Subtype.ext (dualPt_lieMap ..)

lemma Glyph.Adds.d_natural {g : Glyph a X Y} (h : g.Adds)
    (f : a ⟶ b) (e : b ⟶ c) (v) :
    h.d (f ≫ e) (X.lieMap e.val e.along v) = Y.lieMap e.val e.along (h.d f v) :=
  bud_injective Y c (by
    rw [h.bud_d,bud_lieMap,bud_lieMap,h.bud_d,g.moves,
      Category.assoc,Category.assoc,up_dPour])

end Staff

variable [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
    [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    {X Y : AGp (Sp O)} {s : (Sp O).pt R} {a : Jar (Sp O)}

lemma Staff.exists_rod (P : Staff X ι)
    (u : X.Lie (stock O).s →ₗ[O] Y.Lie (stock O).s) :
    ∃ r : Rod X Y, r.atPt (stock O).s = u := by
  let r : Rod X Y := {
    atPt {R} _ _ t := (P.b t).constr R (fun i => Y.lieMap _ (stock_map t) (u (P.b _ i)))
    natural := by
      intro R T _ _ _ _ s t φ e v; symm; apply P.natural_ext
      intro i; rw [Module.Basis.constr_basis,Module.Basis.constr_basis,lieMap_lieMap]
      exact lieMap_congr (by rw [← e];simp) _ }
  refine ⟨r,(P.b _).ext fun i => ?_⟩
  simp only [r,Module.Basis.constr_basis]
  exact (lieMap_congr (from_stock (stock O).s.map_id).symm _).trans (lieMap_id _)

lemma span_of_smooth [Smooth X.alg.π] {t : (Sp O).pt T}
    (φ : R →+* T) (e : s.map φ = t) :
    Submodule.span T (Set.range (X.lieMap φ e)) = ⊤ :=
  let ⟨_,_,⟨P⟩⟩ := exists_staff X
  P.span φ e

namespace Glyph

def HasRod (g : Glyph (stock O) X Y) (r : Rod X Y) : Prop :=
  ∀ ⦃b : Jar (Sp O)⦄ (f : stock O ⟶ b) (v),
    bud Y b (r.atPt b.s v) = g.send (f ≫ b.up) (bud X b v)

variable {g : Glyph (stock O) X Y} {r : Rod X Y}

lemma HasRod.bud (h : g.HasRod r) (v : X.Lie a.s) :
    PadicHeights.bud Y a (r.atPt a.s v) = g.send a.dual.take (PadicHeights.bud X a v) := by
  rw [h a.take,take_comp]

lemma Adds.exists_rod [Smooth X.alg.π] (h : g.Adds) :
    ∃ r, g.HasRod r := by
  obtain ⟨_,_,⟨P⟩⟩ := exists_staff X
  obtain ⟨r,e⟩ := P.exists_rod (h.d (𝟙 _))
  refine ⟨r,fun b f v => ?_⟩
  have eq : r.atPt b.s = h.d (𝟙 _ ≫ f) :=
    LinearMap.ext_on_range (P.span _ f.along) (by intro; rw [r.natural,h.d_natural,e])
  rw [eq,h.bud_d,Category.id_comp]

def see (g : Glyph (stock O) X Y) (x : Bulb X a) : Bulb Y a :=
  g.send a.take x

lemma see_eq (g : Glyph (stock O) X Y) (f : stock O ⟶ a) :
    g.send f = g.see := congrArg _ (from_stock_eq f)

lemma moves_see (g : Glyph (stock O) X Y) {b : Jar (Sp O)} (f : a ⟶ b) (x) :
    relay Y f (g.see x) = g.see (relay X f x) :=
  (g.moves a.take f x).trans (congrFun (see_eq ..) _)

lemma HasRod.see_bud (h : g.HasRod r) (v : X.Lie a.s) :
    PadicHeights.bud Y a (r.atPt a.s v) = g.see (PadicHeights.bud X a v) :=
  h.bud v

lemma HasRod.section [Smooth X.alg.π] (h : g.HasRod r) (p : Y ⟶ X)
    (hs : ∀ ⦃b : Jar (Sp O)⦄ (x), lamp p b (g.see x) = x)
    (v : X.Lie s) : p.d s (r.atPt s v) = v := by
  have e (w) : p.d (stock O).s (r.atPt _ w) = w :=
    bud_injective X _ (by rw [← lamp_bud,h.see_bud,hs])
  have k : p.d s ∘ₗ r.atPt s = LinearMap.id :=
    LinearMap.ext_on_range (span_of_smooth _ (stock_map s))
      (fun _ => by rw [LinearMap.comp_apply,r.natural,d_lieMap,e]; rfl)
  exact DFunLike.congr_fun k v

end Glyph

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
