module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.LocalSystem
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellArch
public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Rescaling
import all OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-!
# Sweep on scenes

Path action inducing Betti monodromy. Constructed via the étale local
system at all finite levels. Fits the spellbook of the earlier
`Deep/Lisse/CellMatrices`, `Deep/Lisse/CellArch`; code adapted from there.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement

open CategoryTheory AlgebraicGeometry Cell Site Matrix Module

/-! ## Between two frames -/
section

variable [EtCellPBC.{0}]
variable {S : Scheme.{0}} {A : Cell (SFT S)} {x y z : S.GeomPt}
variable {l : A.Leg x} {m : A.Leg y} {n : A.Leg z}
  {i : ℤ} {I : Type} [DecidableEq I] [Fintype I]
variable (P : Pal l i I) (Q : Pal m i I) (R : Pal n i I)

lemma combined_exists (g : EtPath x y) :
    ∃ c : Matrix I I ZHat, ∀ p : Nat.Primes, c.map (ZHat.localMap p) =
      (LinearEquiv.toGL (P.b p) (Q.b p) ((P.adic p).trET l m g)).val := by
  choose C hC using fun (p : Nat.Primes) =>
    (P.int p).exists_matrix (Q.int p) ((P.adic p).trETZ l m g)
      ((P.adic p).trET l m g).toLinearMap
      (fun a => ((P.adic p).trET_toRat l m g a).symm)
  exact ⟨Matrix.of (fun j k p => C p j k), hC⟩

def combined (g : EtPath x y) := (combined_exists P Q g).choose

lemma map_combined (g : EtPath x y) (p : Nat.Primes) :
    (combined P Q g).map (ZHat.localMap p) =
      (LinearEquiv.toGL (P.b p) (Q.b p) ((P.adic p).trET l m g)).val :=
  (combined_exists P Q g).choose_spec p

lemma combined_trans (g : EtPath x y) (h : EtPath y z) :
    combined P R (g.trans h) = combined Q R h * combined P Q g :=
  Pal.matrix_ext fun p => by
    have e : (P.adic p).trET l n (g.trans h) =
        ((P.adic p).trET l m g).trans ((Q.adic p).trET m n h) :=
      LinearEquiv.ext ((P.adic p).trET_trans l m n g h)
    rw [Matrix.map_mul, map_combined, map_combined, map_combined, e,
      LinearEquiv.toGL_trans _ (Q.b p)]
    rfl

lemma combined_refl : combined P P (.refl _) = 1 :=
  Pal.matrix_ext fun p => by rw [map_combined]; simp

/-- Sweep matrix on an étale path. -/
def wave (g : EtPath x y) : GL I ZHat :=
  ⟨combined P Q g, combined Q P g.symm,
    by rw [← combined_trans, FPath.symm_trans, combined_refl],
    by rw [← combined_trans, FPath.trans_symm, combined_refl]⟩

lemma wave_rho (g : EtPath x x) : wave P P g = P.rho g := by
  apply Units.ext
  refine Pal.matrix_ext fun p => ?_
  rw [show (wave P P g).val = combined P P g from rfl, map_combined]
  exact congrArg Units.val (P.map_rho p g).symm

lemma coords_wave (p : ℕ) [Fact p.Prime] (g : EtPath x y) (a) :
    (Q.int p).coords ((P.adic p).trETZ l m g a) =
      (GeneralLinearGroup.map (ZHat.proj ⟨p, Fact.out⟩) (wave P Q g)).val *ᵥ
        (P.int p).coords a :=
  ((P.int p).mulVec_coords (Q.int p) ((P.adic p).trET l m g).toLinearMap
    (map_combined P Q g ⟨p, Fact.out⟩) ((P.adic p).trET_toRat l m g a).symm).symm

variable {M : ℕ} [NeZero M]

lemma word_wave {a : l.cell.Het (ZMod M) i} {v} (hv : P.Word a v) (g : EtPath x y) :
    Q.Word ((P.ready M).trHet l m g a)
      ((wave P Q g).val.map (ZHat.mod M) *ᵥ v) := by
  intro p _ k hk d
  obtain ⟨b, eb, hb⟩ := hv p k hk d
  refine ⟨(P.adic p).trETZ l m g b, ?_, ?_⟩
  · rw [(P.ready M).postEX_trHet l m (P.ready (p^k)), eb]
    rfl
  · have e : (GeneralLinearGroup.map (ZHat.proj ⟨p, Fact.out⟩)
          (wave P Q g)).val.map (PadicInt.toZModPow k) =
        ((wave P Q g).val.map (ZHat.mod M)).map (ZMod.castHom d _) :=
      Matrix.ext fun _ _ =>
        (ZHat.mod_prime_pow ⟨p, Fact.out⟩ k _).symm.trans (ZHat.cast_mod d _).symm
    funext j
    rw [Function.comp_apply, Function.comp_apply, coords_wave P Q,
      RingHom.map_mulVec, RingHom.map_mulVec, e, hb]

lemma label_wave (a : l.cell.Het (ZMod M) i) (g : EtPath x y) :
    Q.label ((P.ready M).trHet l m g a) =
      (wave P Q g).val.map (ZHat.mod M) *ᵥ P.label a := by
  by_cases h : ∃ v, P.Word a v
  · obtain ⟨v,hv⟩ := h
    rw [P.label_eq hv, Q.label_eq (word_wave P Q hv g)]
  · have h' : ¬ ∃ v, Q.Word ((P.ready M).trHet l m g a) v := by
      rintro ⟨v, hv⟩
      have := word_wave Q P hv g.symm
      rw [← EtReady.trHet_trans_apply, FPath.trans_symm, EtReady.trHet_refl] at this
      exact h ⟨_, this⟩
    simp [Pal.label, h', h]

end

/-! ## Ordinary side -/

open Premeasurement Curves Betti
open scoped Polynomial

variable {k : Type} [Field k] {n r : ℕ}
variable (S : Scene n r k)

abbrev OrdCube := SFT.baseChangeDiag S.F (gate S)
abbrev OrdCell := Cube.cell (OrdCube S)
abbrev cart := SFT.cartNat S.F (gate S)
abbrev back : Along (OrdCell S) S.cell (gate S) :=
  Cube.along (cart S)

lemma cart_back : (back S).IsCart := Cube.isCart_along _

lemma ord_proper (i) : IsProper ((OrdCell S).X i).π :=
  have : IsProjective ((OrdCell S).X i).π :=
    IsProjective.of_isPullback ((cart S).app i).pb (S.projective i)
  IsProjective.isProper _

lemma ord_smooth (i) : Smooth ((OrdCell S).X i).π := by
  rw [Scheme.Hom.smooth_iff_forall_smoothAt]
  intro x
  refine Scheme.Hom.SmoothAt.baseChange ((cart S).app i).pb (S.smoothAt i _ ?_)
  rw [← Scheme.Hom.comp_apply, SFT.Cart.over, Scheme.Hom.comp_apply]
  intro h
  change algebraMap _ _ S.d ∈ (((OrdCell S).X i).π x).asIdeal at h
  exact (((OrdCell S).X i).π x).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h S.line.d_unit)

lemma gate_pt (s : k →+* ℂ) (z) :
    (gate S).pt (pano S s z) = probe s (S.plane s) z :=
  coord_gate ..

lemma ord_stiff [StiffGeometry] (s) :
    (OrdCell S).Stiff (SFT.anOver _) (pano S s) :=
  Cell.stiff_of_smooth _ _ (ord_proper _) (ord_smooth _)

abbrev stdC := Sp.pt (RingHom.id ℂ)

variable (s : k →+* ℂ) (z : S.plane s)

abbrev foot := Arch.toGeomPt (pano S s z)
abbrev Leg : (OrdCell S).Leg (foot S s z) :=
  ⟨_, _, (OrdCell S).isCart_bc _⟩
abbrev here := (Leg S s z).cell

def toOrd (R : Type) [CommRing R] :
    S.B s z R ≃ₗ[R] (OrdCell S).HB (pano S s z) R r :=
  (cart_back S).pullBEquiv R r (gate_pt S s z)

/-- Betti comparison with complex fiber on ordinary side. -/
def toLeg (R : Type) [CommRing R] :
    S.B s z R ≃ₗ[R] (here S s z).HB stdC R r :=
  (toOrd S s z R).trans ((Leg S s z).cart.pullBEquiv R r (pt_idC (pano S s z)))

lemma coeff_toLeg (R T : Type) [CommRing R] [CommRing T] [Algebra R T] (v) :
    (here S s z).castB stdC r R T (toLeg S s z R v) =
      toLeg S s z T (S.coeff s z R T v) := by
  change (here S s z).castB stdC r R T
    ((Leg S s z).arrow.pullB R r (pt_idC (pano S s z))
      ((back S).pullB R r (gate_pt S s z) v)) = _
  erw [Cell.castB_apply, Along.postS_pullB, Along.postS_pullB]
  rfl

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg CxSh.sectionCx Along.pullHet

variable [EtCellPBC.{0}] [ArtinKit]

section
variable [StiffGeometry] {w : S.plane s}
variable (R : Type) [CommRing R]

omit [EtCellPBC] [StiffGeometry] in
lemma eb_leg_iff (a) (v) :
    (here S s z).EB stdC R r a = toLeg S s z R v ↔
    (OrdCell S).relEB R r (pano S s z) ((Leg S s z).cart.stalkHet R r a)
      = toOrd S s z R v := by
  rw [← (Leg S s z).cart.relEB_stalk (s := pano S s z)]
  exact ((Leg S s z).cart.bijective_pullB ..).injective.eq_iff

lemma eb_walk (h : (OrdCell S).EtReady R r) (p : πpath z w) (a) (v)
    (ha : (here S s z).EB stdC R r a = toLeg S s z R v) :
    (here S s w).EB stdC R r
      (h.trHet (Leg S s z) (Leg S s w) (Arch.path (pano S s) p) a) =
        toLeg S s w R (S.tr s R p v) := by
  rw [eb_leg_iff] at ha ⊢
  have : LocallyOfFiniteType (Sp.map (algebraMap k S.line.R)) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  erw [← h.tr_stalk,
    h.relEB_tr (Sp.map (algebraMap k _)) _ (Sp.pt s)
      (fun z => by rw [Sp.map_pt, show pano S s z = Sp.pt (coord S s z) from rfl,
        Sp.toRingHom_pt, coord_base]) (ord_stiff S s),
    ha]
  exact ((back S).pullB_tr R r _ _ (gate_pt S s) p v).symm

lemma betz_walk (ℓ : ℕ) [Fact ℓ.Prime] (h : (OrdCell S).AdicReady ℓ r)
    (p : πpath z w) (v) :
    h.trETZ (Leg S s z) (Leg S s w) (Arch.path (pano S s) p)
      ((here S s z).BETZ stdC ℓ r (toLeg S s z ℤ v)) =
        (here S s w).BETZ stdC ℓ r (toLeg S s w ℤ (S.tr s ℤ p v)) := by
  symm
  rw [Cell.BETZ_eq]
  intro n
  rw [coeff_toLeg, AdicReady.trETZ_apply, S.coeff_tr]
  apply eb_walk
  rw [Cell.EB_BETZ, coeff_toLeg]
end

include z in
lemma ord_ready [CharZero k] [SmoothGeneric] :
    (OrdCell S).FullReady r where
  ready m _ :=
    ready_of_smooth (ord_proper S) (ord_smooth S) m
      (by simpa using ((show (m : k) ≠ 0 from Nat.cast_ne_zero.mpr (NeZero.ne m)).isUnit.map
        (algebraMap k S.line.R))) r (Leg S s z)
      (by
        have : Finite ((here S s z).HB stdC (ZMod m) r) :=
          Module.finite_of_finite (ZMod m)
        exact Finite.of_injective _ (ArtinKit.EB (here S s z) stdC m r).1)

variable {S} {P : Shape}

/-! ## Frames -/
namespace Port

variable (x : Port S P)

abbrev leg := Leg S x.s x.z
abbrev X := here S x.s x.z

section
omit [EtCellPBC] [ArtinKit]

def legBasis : Basis P.I ℚ (x.X.HB stdC ℚ r) :=
  x.seat.basis.map (toLeg S x.s x.z ℚ)

lemma legBasis_apply (j) :
    x.legBasis j = toLeg S x.s x.z ℚ (x.seat.basis j) :=
  x.seat.basis.map_apply ..

lemma legBasis_int :
    x.X.IntegralBasis stdC r x.legBasis := by
  refine Seat.transportBasis x.seat.integral _ ((toLeg S x.s x.z ℚ).toLinearMap.restrictScalars ℤ)
    (coeff_toLeg S x.s x.z ℤ ℚ) ?_ x.legBasis_apply
  rw [(toLeg S x.s x.z ℤ).surjective.range_eq, Submodule.span_univ]

lemma legBasis_coord (v) :
    x.legBasis_int.coords (toLeg S x.s x.z ℤ v) = x.seat.coords v :=
  Seat.mapCoords x.seat.integral _ _ ((toLeg S x.s x.z ℚ).toLinearMap.restrictScalars ℤ)
    (coeff_toLeg S x.s x.z ℤ ℚ) x.legBasis_apply v

end

def ebasis (p : ℕ) [Fact p.Prime] :=
  (x.legBasis.baseChange ℚ_[p]).map (x.X.isBaseChange_BET stdC p r).equiv

omit [EtCellPBC] in
lemma ebasis_apply (p : ℕ) [Fact p.Prime] (j) :
    x.ebasis p j = x.X.BET stdC p r (x.legBasis j) := by
  rw [ebasis, Basis.map_apply, Basis.baseChange_apply,
    IsBaseChange.equiv_tmul, one_smul]

omit [EtCellPBC] in
lemma pal_strict (p : ℕ) [Fact p.Prime] :
    (x.X.etTower p r).Strict :=
  (ArtinKit.integral_and_strict x.X stdC p r).2

variable [CharZero k] [SmoothGeneric]

def pal : Pal x.leg r P.I where
  toFullReady := ord_ready S x.s x.z
  b := x.ebasis
  strict := x.pal_strict
  int p _ := by
    refine IntegralBasis.transport x.legBasis_int
      _ ((x.X.BET stdC p r).restrictScalars ℤ)
      (fun v => (x.X.BET_castB stdC p r v).symm) ?_ (x.ebasis_apply p)
    rw [eq_top_iff]
    rintro a -
    induction a using (x.X.isBaseChange_BETZ stdC p r).inductionOn with
    | tmul y => exact Submodule.subset_span (Set.mem_range_self y)
    | add _ _ h₁ h₂ => exact Submodule.add_mem _ h₁ h₂
    | smul _ _ h => exact Submodule.smul_mem _ _ h

lemma pal_coords (p : ℕ) [Fact p.Prime] (v) :
    (x.pal.int p).coords (x.X.BETZ stdC p r (toLeg S x.s x.z ℤ v)) =
      algebraMap ℤ ℤ_[p] ∘ x.seat.coords v := by
  rw [← x.legBasis_coord]
  exact x.legBasis_int.coords_map (x.pal.int p)
    _ ((x.X.BET stdC p r).restrictScalars ℤ)
    (fun v => (x.X.BET_castB stdC p r v).symm) (x.ebasis_apply p) _

lemma pal_label {m : ℕ} [NeZero m] (v) (a)
    (ha : x.X.EB stdC (ZMod m) r a =
      x.X.castB stdC r ℤ (ZMod m) (toLeg S x.s x.z ℤ v)) :
    x.pal.label a = algebraMap ℤ (ZMod m) ∘ x.seat.coords v := by
  apply Pal.label_eq
  intro p _ k _ d
  refine ⟨x.X.BETZ stdC p r (toLeg S x.s x.z ℤ v), ?_, ?_⟩
  · apply (ArtinKit.EB x.X stdC _ r).1
    rw [Cell.EB_post, ha, Cell.EB_BETZ, Cell.castB_apply, Cell.castB_apply,
      ← Cell.postS_comp_apply]
    congr 2
    ext; simp
    exact map_one (ZMod.castHom d (ZMod (p^k)))
  · rw [x.pal_coords]
    funext i
    simp

variable [StiffGeometry]

lemma wave_mon (g : πpath x.z x.z) :
    wave x.pal x.pal (Arch.path (pano S x.s) g) =
      GeneralLinearGroup.map (algebraMap ℤ ZHat) (x.mon g) := by
  ext i j p
  obtain ⟨p,hp⟩ := p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := x.seat.integral.coords_surjective (Pi.single j 1)
  have eq := coords_wave x.pal x.pal p (Arch.path (pano S x.s) g)
    (x.X.BETZ stdC p r (toLeg S x.s x.z ℤ v))
  erw [betz_walk, x.pal_coords, x.pal_coords, x.seat.coords_mon, hv] at eq
  have s : algebraMap ℤ ℤ_[p] ∘ Pi.single j 1 = Pi.single j 1 := by
    ext k : 1
    by_cases j = k <;> simp [*, eq_comm]
  rw [s] at eq
  simpa [ZHat.proj] using! congrFun eq.symm i

lemma wave_ride {w} (g : πpath x.z w) :
    wave x.pal (x.ride g).pal (Arch.path (pano S x.s) g) = 1 := by
  ext i j p
  obtain ⟨p,hp⟩ := p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨v,hv⟩ := x.seat.integral.coords_surjective (Pi.single j 1)
  have eq := coords_wave x.pal (x.ride g).pal p (Arch.path (pano S x.s) g)
    (x.X.BETZ stdC p r (toLeg S x.s x.z ℤ v))
  erw [betz_walk, (x.ride g).pal_coords, x.pal_coords, x.seat.coords_tr, hv] at eq
  have s : algebraMap ℤ ℤ_[p] ∘ Pi.single j 1 = Pi.single j 1 := by
    ext k : 1
    by_cases j = k <;> simp [*, eq_comm]
  rw [s] at eq
  by_cases hij : i = j <;>
    simpa [ZHat.proj, Matrix.one_apply, Pi.single_apply, hij] using! congrFun eq.symm i

end Port

variable [CharZero k] [SmoothGeneric] [StiffGeometry]

def sweep (S : Scene n r k) (P : Shape) : Sweep S P where
  ρ x y := wave x.pal y.pal
  refl x := Units.ext (combined_refl x.pal)
  trans _ _ := Units.ext (combined_trans ..)
  cont x := x.pal.continuous_rho.congr (fun _ => (wave_rho ..).symm)
  ride x := x.wave_ride
  mon x := x.wave_mon

lemma sweep_extend {R : Type} [CommRing R] [Algebra ℚ R] [IsNoetherianRing R]
    (ι : R →+* S.line.R) (hinj : Function.Injective ι) (h : Extends ι)
    (x : Port S P) (g : Scan x x) (hg : (siteOver ι).sendPath g = 1) :
    (sweep S P).ρ x x g = 1 := by
  obtain ⟨F,c,hs,hp⟩ := h
  have : IsDomain R := hinj.isDomain ι
  change wave x.pal x.pal g = _
  erw [wave_rho]
  ext i j p
  have had : (Cube.cell F).AdicReady p r :=
    adic_of_smooth hp hs
      (by simpa using ((show (p.val : ℚ) ≠ 0 from Nat.cast_ne_zero.mpr p.prop.ne_zero).isUnit.map
        (algebraMap ℚ R)))
      (Cube.isCart_along c) (x.pal.adic p) x.leg
  have he := x.pal.proj_eq_one p (Cube.isCart_along c) had g hg
  rw [← map_one (GeneralLinearGroup.map (ZHat.proj p))] at he
  exact congrArg (fun a => a.val i j) he

end OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement
