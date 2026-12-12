module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellPath
public import OAI.NumberTheory.Transcendence.Deep.ATower.Finite
public import OAI.NumberTheory.Transcendence.Geo.Betti.IntegralGL
public import OAI.NumberTheory.Transcendence.Torsion.Components
public import Mathlib.Topology.Instances.Matrix
import OAI.NumberTheory.Transcendence.Torsion.Realize
import OAI.NumberTheory.Transcendence.Shared.PadicMod
public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamSpreadSpec
public import OAI.NumberTheory.Transcendence.Deep.Lisse.CellEtLisse
public import OAI.NumberTheory.Transcendence.Deep.Lisse.ArithKit
public import OAI.NumberTheory.Transcendence.Deep.Lisse.BaseTransport

/-!
# Adelic matrices of étale transport

A frame at one anchor fiber, integral for the ℓ-adic towers, gives:
* bases and coordinates at all endpoints, depending on the path;
* adelic matrix representation of the fundamental group;
* equivariant "label" on every finite-coefficient group at
  the anchor, agreeing with coordinates of integral lifts.

Also gives a finite étale algebra representing the classes at a fixed
level, functorially over arbitrary bases receiving the affine parameter
ring; this is the cover whose functions will be marked.

Finally, instantiation on measuring stages (giving `BaseTransport`)
and good reduction of the action there (using spreading).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open AlgebraicGeometry Site Matrix Module

variable {S : Scheme.{0}} {A : Cell (SFT S)} {x y z : S.GeomPt}
  [EtCellPBC.{0}]

/-- Anchored integral frame. -/
structure Pal (l : A.Leg x) (i : ℤ) (I : Type) extends A.FullReady i where
  b (p : ℕ) [Fact p.Prime] : Basis I ℚ_[p] (l.cell.ET p i)
  int (p : ℕ) [Fact p.Prime] : IntegralBasis (l.cell.etTower p i).toRat (b p)
  strict (p : ℕ) [Fact p.Prime] : (l.cell.etTower p i).Strict

namespace Pal

variable {l : A.Leg x} {i : ℤ} {I : Type}
variable (P : Pal l i I) (p : ℕ) [Fact p.Prime] (m : A.Leg y) (n : A.Leg z)

def basis (g : EtPath x y) : Basis I ℚ_[p] (m.cell.ET p i) :=
  (P.b p).map ((P.adic p).trET l m g)

theorem basis_apply (g : EtPath x y) (j) :
    P.basis p m g j = (P.adic p).trET l m g (P.b p j) :=
  Basis.map_apply ..

@[simp] theorem basis_refl : P.basis p l (.refl _) = P.b p := by
  ext; simp [basis_apply]

theorem basis_trans (g : EtPath x y) (h : EtPath y z) (j) :
    P.basis p n (g.trans h) j = (P.adic p).trET m n h (P.basis p m g j) := by
  rw [basis_apply, basis_apply]; exact (P.adic p).trET_trans l m n g h _

theorem integral (g : EtPath x y) :
    IntegralBasis (m.cell.etTower p i).toRat (P.basis p m g) :=
  (P.int p).transport _ (((P.adic p).trET l m g).toLinearMap.restrictScalars ℤ_[p])
    (fun a => ((P.adic p).trET_toRat l m g a).symm)
    (by rw [((P.adic p).trETZ l m g).surjective.range_eq, Submodule.span_univ])
    (P.basis_apply p m g)

variable [Fintype I]

theorem equivFun_trET (g : EtPath x y) (a) :
    (P.basis p m g).equivFun ((P.adic p).trET l m g a) = (P.b p).equivFun a := by
  funext j
  simp [Basis.equivFun_apply, basis]

theorem equivFun_trans (g : EtPath x y) (h : EtPath y z) (a) :
    (P.basis p n (g.trans h)).equivFun ((P.adic p).trET m n h a) =
      (P.basis p m g).equivFun a := by
  obtain ⟨a, rfl⟩ := ((P.adic p).trET l m g).surjective a
  rw [← AdicReady.trET_trans, equivFun_trET, equivFun_trET]

theorem coords_trETZ (g : EtPath x y) (a) :
    (P.integral p m g).coords ((P.adic p).trETZ l m g a) =
      (P.int p).coords a :=
  (P.int p).coords_map (P.integral p m g) _
    (((P.adic p).trET l m g).toLinearMap.restrictScalars ℤ_[p])
    (fun a => ((P.adic p).trET_toRat l m g a).symm)
    (P.basis_apply p m g) a

theorem coords_trans (g : EtPath x y) (h : EtPath y z) (a) :
    (P.integral p n (g.trans h)).coords ((P.adic p).trETZ m n h a) =
      (P.integral p m g).coords a := by
  obtain ⟨a, rfl⟩ := ((P.adic p).trETZ l m g).surjective a
  rw [← AdicReady.trETZ_trans, coords_trETZ, coords_trETZ]

omit [EtCellPBC] [Fintype I] in
theorem matrix_ext {A B : Matrix I I ZHat}
    (h : ∀ p, A.map (ZHat.localMap p) = B.map (ZHat.localMap p)) : A = B :=
  Matrix.ext fun j k => funext fun p =>
    Subtype.ext (congrArg (fun M => M j k) (h p))

variable [DecidableEq I]

theorem exists_rho :
    ∃ ρ : EtPath x x →* GL I ZHat, ∀ (p : Nat.Primes) g,
      GeneralLinearGroup.map (ZHat.localMap p) (ρ g) =
        LinearEquiv.toGL (P.b p) (P.b p) ((P.adic p).trET l l g) := by
  choose C hC using fun (p : Nat.Primes) (g : EtPath x x) =>
    (P.int p).exists_matrix (P.int p) ((P.adic p).trETZ l l g)
      ((P.adic p).trET l l g).toLinearMap
      (fun a => ((P.adic p).trET_toRat l l g a).symm)
  let D (g) : Matrix I I ZHat := Matrix.of fun j k p => C p g j k
  have hD p g : (D g).map (ZHat.localMap p) =
      (LinearEquiv.toGL (P.b p) (P.b p) ((P.adic p).trET l l g)).val := hC p g
  have h1 : D 1 = 1 :=
    matrix_ext fun p => by rw [hD]; simp [FPath.one_def]
  have hm g k : D (g * k) = D g * D k :=
    matrix_ext fun p => by
      have e : (P.adic p).trET l l (g * k) =
          ((P.adic p).trET l l k).trans ((P.adic p).trET l l g) :=
        LinearEquiv.ext ((P.adic p).trET_trans l l l k g)
      rw [Matrix.map_mul, hD, hD, hD, e, LinearEquiv.toGL_trans _ (P.b p)]
      rfl
  exact ⟨MonoidHom.toHomUnits ⟨⟨D, h1⟩, hm⟩, fun p g => Units.ext (hD p g)⟩

/-- The adelic matrix of loop transport. -/
def rho : EtPath x x →* GL I ZHat := P.exists_rho.choose

theorem map_rho (g) :
    GeneralLinearGroup.map (ZHat.localMap ⟨p, Fact.out⟩) (P.rho g) =
      LinearEquiv.toGL (P.b p) (P.b p) ((P.adic p).trET l l g) :=
  P.exists_rho.choose_spec ⟨p, Fact.out⟩ g

theorem equivFun_loop (g) (a) :
    (P.b p).equivFun ((P.adic p).trET l l g a) =
      (GeneralLinearGroup.map (ZHat.localMap ⟨p, Fact.out⟩) (P.rho g)).val *ᵥ
        (P.b p).equivFun a := by
  rw [map_rho, LinearEquiv.val_toGL, LinearMap.toMatrix_mulVec_equivFun]
  rfl

theorem equivFun_pre (g : EtPath x y) (k) (a) :
    (P.basis p m g).equivFun a =
      (GeneralLinearGroup.map (ZHat.localMap ⟨p, Fact.out⟩) (P.rho k)).val *ᵥ
        (P.basis p m (k.trans g)).equivFun a := by
  obtain ⟨a, rfl⟩ := ((P.adic p).trET l m (k.trans g)).surjective a
  rw [equivFun_trET, (P.adic p).trET_trans l l, equivFun_trET, equivFun_loop]

theorem coords_loop (g) (a) :
    (P.int p).coords ((P.adic p).trETZ l l g a) =
      (GeneralLinearGroup.map (ZHat.proj ⟨p, Fact.out⟩) (P.rho g)).val *ᵥ
        (P.int p).coords a :=
  ((P.int p).mulVec_coords (P.int p) ((P.adic p).trET l l g).toLinearMap
    (congrArg Units.val (P.map_rho p g)) ((P.adic p).trET_toRat l l g a).symm).symm

/-- If extending allows trivializing the loop. -/
theorem proj_eq_one {T : Scheme.{0}} {B : Cell (SFT T)} {u : S ⟶ T}
    {f : Along A B u} (hf : f.IsCart) (h : B.AdicReady p i)
    (g : EtPath x x) (hg : (EtSite.map u).sendPath g = .refl _) :
    GeneralLinearGroup.map (ZHat.proj ⟨p, Fact.out⟩) (P.rho g) = 1 := by
  have e := P.map_rho p g
  rw [h.trET_eq_of_extend hf _ l g hg, LinearEquiv.toGL_refl,
    ← map_one (GeneralLinearGroup.map (algebraMap ℤ_[p] ℚ_[p]))] at e
  exact Units.ext (Matrix.ext fun j k => Subtype.ext
    (congrArg (fun a => a.val j k) e))

omit [Fintype I] [DecidableEq I] in
/-- If two lifts agree at one finite level their coordinates
agree modulo that level. -/
theorem coords_congr (k : ℕ) (a b : l.cell.ETZ p i) (e : a k = b k) (j : I) :
    PadicInt.toZModPow k ((P.int p).coords a j) =
      PadicInt.toZModPow k ((P.int p).coords b j) := by
  obtain ⟨c, hc⟩ := P.strict p k (a-b) (sub_eq_zero (G := l.cell.Het (ZMod (p^k)) i) |>.mpr e)
  rw [← sub_eq_zero, ← map_sub, ← Pi.sub_apply, ← map_sub, ← hc]
  rw [map_nsmul, Pi.smul_apply, map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

theorem continuous_rho : Continuous P.rho := by
  refine ZHat.continuous_gl_iff'.mpr fun j k => continuous_pi fun ⟨p, hp⟩ => ?_
  have : Fact p.Prime := ⟨hp⟩
  have emb : Topology.IsEmbedding
      (fun x : ℤ_[p] => fun s : ℕ => PadicInt.toZModPow s x) :=
    ((continuous_pi (fun s => PadicInt.continuous_toZModPow s)).isClosedEmbedding
      (fun _ _ e => PadicInt.ext_of_toZModPow.mp (congrFun e))).isEmbedding
  refine emb.continuous_iff.mpr (continuous_pi fun s => IsLocallyConstant.continuous ?_)
  obtain ⟨a, ha⟩ := (P.int p).coords_surjective (Pi.single k 1)
  have h g : (P.int p).coords ((P.adic p).trETZ l l g a) j =
      (P.rho g).val j k ⟨p, hp⟩ := by
    rw [coords_loop, ha]
    simp [ZHat.proj]; rfl
  rw [IsLocallyConstant.iff_eventually_eq]
  intro g
  filter_upwards [(((P.adic p).ready s).locallyConstant_trHet l l).eventually_eq g] with g' e
  simp only [Function.comp_apply, ← h]
  apply P.coords_congr
  rw [AdicReady.trETZ_apply, AdicReady.trETZ_apply, e]

variable {M : ℕ} [NeZero M]

/-- Integral lifts everywhere, producing the coordinates v. -/
def Word (a : l.cell.Het (ZMod M) i) (v : I → ZMod M) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : ℕ), 0 < k → ∀ d : p^k ∣ M,
    ∃ b : l.cell.ETZ p i,
      l.cell.postEX (SFT.forget _) i (ZMod.castHom d _).toAddMonoidHom a = b k ∧
      PadicInt.toZModPow k ∘ (P.int p).coords b = ZMod.castHom d _ ∘ v

omit [Fintype I] [DecidableEq I] in
theorem Word.unique {a : l.cell.Het (ZMod M) i} {v w}
    (hv : P.Word a v) (hw : P.Word a w) : v = w := by
  funext j
  rw [← sub_eq_zero, ← ZMod.natCast_zmod_val (v j - w j), ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_prime_pow_dvd_dvd]
  intro p k hp d
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨b, eb, hb⟩ := hv p k hk d
  obtain ⟨c, ec, hc⟩ := hw p k hk d
  rw [← ZMod.natCast_eq_zero_iff, ← map_natCast (ZMod.castHom d (ZMod (p^k))),
    ZMod.natCast_zmod_val, map_sub, sub_eq_zero]
  exact (congrFun hb.symm j).trans
    ((P.coords_congr p k b c (eb.symm.trans ec) j).trans (congrFun hc j))

def delta (M : ℕ) [NeZero M] (g : EtPath x x) : GL I (ZMod M) :=
  GeneralLinearGroup.map (ZHat.mod M) (P.rho g)

theorem Word.loop {a : l.cell.Het (ZMod M) i} {v} (hv : P.Word a v) (g) :
    P.Word ((P.ready M).trHet l l g a) ((P.delta M g).val *ᵥ v) := by
  intro p _ k hk d
  obtain ⟨b, eb, hb⟩ := hv p k hk d
  refine ⟨(P.adic p).trETZ l l g b, ?_, ?_⟩
  · rw [(P.ready M).postEX_trHet l l (P.ready (p^k)), eb]
    rfl
  · have e : (GeneralLinearGroup.map (ZHat.proj ⟨p, Fact.out⟩)
          (P.rho g)).val.map (PadicInt.toZModPow k) =
        (P.delta M g).val.map (ZMod.castHom d _) :=
      Matrix.ext fun _ _ =>
        (ZHat.mod_prime_pow ⟨p, Fact.out⟩ k _).symm.trans (ZHat.cast_mod d _).symm
    funext j
    rw [Function.comp_apply, Function.comp_apply, coords_loop,
      RingHom.map_mulVec, RingHom.map_mulVec, e, hb]

open Classical in
/-- Equivariant projection (not necessarily linear). -/
def label (a : l.cell.Het (ZMod M) i) : I → ZMod M :=
  if h : ∃ v, P.Word a v then h.choose else 0

theorem label_eq {a : l.cell.Het (ZMod M) i} {v} (hv : P.Word a v) :
    P.label a = v := by
  have h : ∃ v, P.Word a v := ⟨v, hv⟩
  rw [label, dite_eq_left h]
  exact h.choose_spec.unique P hv

theorem label_loop (a : l.cell.Het (ZMod M) i) (g) :
    P.label ((P.ready M).trHet l l g a) = (P.delta M g).val *ᵥ P.label a := by
  by_cases h : ∃ v, P.Word a v
  · obtain ⟨v, hv⟩ := h
    rw [P.label_eq hv, P.label_eq (hv.loop P g)]
  · have h' : ¬ ∃ v, P.Word ((P.ready M).trHet l l g a) v := by
      rintro ⟨v, hv⟩
      have := hv.loop P g.symm
      rw [← EtReady.trHet_trans_apply, FPath.trans_symm, EtReady.trHet_refl] at this
      exact h ⟨_, this⟩
    simp [label, h', h]

theorem label_prime_pow (s : ℕ) (b : l.cell.ETZ p i) :
    P.label (M := p^s) (b s) = PadicInt.toZModPow s ∘ (P.int p).coords b := by
  apply P.label_eq
  intro q _ k hk d
  have : q = p :=
    (Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((Fact.out : q.Prime).dvd_of_dvd_pow ((dvd_pow_self q hk.ne').trans d))
  subst q
  have le : k ≤ s := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp d
  refine ⟨b, b.compat le, ?_⟩
  exact funext fun _ => (PadicInt.cast_toZModPow k s le _).symm

theorem label_prime_pow_transport (g : EtPath x y) (s : ℕ)
    (a : l.cell.Het (ZMod (p^s)) i) (b : m.cell.ETZ p i)
    (hb : (P.ready (p^s)).trHet l m g a = b s) :
    P.label a = PadicInt.toZModPow s ∘ (P.integral p m g).coords b := by
  obtain ⟨b, rfl⟩ := ((P.adic p).trETZ l m g).surjective b
  rw [((P.ready (p^s)).trHet l m g).injective (show _ = (P.ready (p^s)).trHet l m g (b s) from hb),
    coords_trETZ]
  exact P.label_prime_pow p s b

end Pal
end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence.Cell.EtReady

open AlgebraicGeometry CategoryTheory EtSite

universe u

variable [EtCellPBC.{u}]
  {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
  {C : Type u} [Ring C] {i : ℤ}
  {F : Cell (SFT (Sp R))}

/-- Model of the sheaf. -/
structure Plate (h : F.EtReady C i)
    (M : Type) [CommRing M] [Algebra R M] [Algebra.Etale R M] where
  symbol (x : (Sp R).GeomPt) : F.relHet C i x ≃ Sol x.rv M
  map : (h.sheets i).Map (sol R M) (fun x => symbol x)

theorem plate [ConnectedSpace (PrimeSpectrum R)] (h : F.EtReady C i) :
    ∃ (M : Type) (_ : CommRing M) (_ : Algebra R M) (_ : Algebra.Etale R M)
      (_ : Module.Finite R M), Nonempty (Plate h M) := by
  obtain ⟨M, _, _, _, _, s, hs⟩ := h.lisse.represent
  exact ⟨M, _, _, inferInstance, inferInstance, ⟨⟨s, hs⟩⟩⟩

namespace Plate

variable {h : F.EtReady C i} {M : Type} [CommRing M] [Algebra R M] [Algebra.Etale R M]
  (w : Plate h M) {x y : (Sp R).GeomPt}

/-- Symbol on a leg. -/
def sol (l : F.Leg x) : l.cell.Het C i ≃ Sol x.rv M :=
  (l.stalk C i).toEquiv.trans (w.symbol x)

theorem trSol [ConnectedSpace (PrimeSpectrum R)] [Module.Finite R M]
    (l : F.Leg x) (m : F.Leg y) (g : EtPath x y) (a) :
    g.trSol (w.sol l a) = w.sol m (h.trHet l m g a) :=
  (g.tr_map h.lisse lisse_sol w.map _).trans (congrArg (w.symbol y) (h.tr_stalk l m g a))

variable {D : Cell (SFT (Sp A))} {E : Cell (SFT (Sp B))}
  {σ : R →+* A} {τ : R →+* B}
  {f : Along D F (Sp.map σ)} {g : Along E F (Sp.map τ)}

theorem exists_sol (hf : f.IsCart) (a) :
    ∃ s : Sol σ M, ∀ z, EtSite.ev z s = w.symbol _ (hf.germHet C i (z.taut (Sp.map σ)) a) :=
  of_global (((spMap σ).pull_map w.map).global (hf.global_germHet h.toEtProper a))

/-- Cohomology classes over rings give sections. -/
def sectionSol (hf : f.IsCart) (a : D.Het C i) : Sol σ M :=
  (w.exists_sol hf a).choose

theorem ev_sectionSol (hf : f.IsCart) (a) (t : x.Lift (Sp.map σ)) :
    t.ev (w.sectionSol hf a) = w.symbol x (hf.germHet C i t a) := by
  induction x, t using OverPoint.Lift.induction with
  | taut z => exact (w.exists_sol hf a).choose_spec z

theorem sectionSol_pull (hf : f.IsCart) (hg : g.IsCart)
    (u : A →+* B) (e : u.comp σ = τ)
    (k : Along E D (Sp.map u)) (hk : k.base ≫ f.base = g.base)
    (a) (r : M) :
    w.sectionSol hg (k.pullHet C i a) r = u (w.sectionSol hf a r) := by
  suffices w.sectionSol hg (k.pullHet C i a) = ((w.sectionSol hf a).map u).ofEq e from
    DFunLike.congr_fun this r
  refine ev_ext _ _ (fun z => ?_)
  let t := z.taut (Sp.map τ)
  let d := t.post (Sp.map u) (i := Sp.map σ) (by rw [← Sp.map_comp, e])
  change t.ev _ = _
  rw [ev_sectionSol, hf.germHet_step C i hg k hk t d rfl, ← w.ev_sectionSol hf a d]
  exact Sol.ext (fun _ => DFunLike.congr_fun (z.rv_push u) _)

theorem sectionSol_leg (hf : f.IsCart) (t : x.Lift (Sp.map σ))
    (l : F.Leg x) (k : Along l.cell D t.hom) (hk : k.base ≫ f.base = l.arrow.base)
    (a) :
    t.ev (w.sectionSol hf a) = w.sol l (k.pullHet C i a) := by
  rw [ev_sectionSol, ← l.stalk_pull C i hf t k hk]; rfl

/-- Over a field composing a geometric point, the solution and the
symbol agree. -/
theorem sectionSol_geo {K : Type} [Field K] [IsAlgClosed K] (u : R →+* K)
    (l : F.Leg (OverPoint.ofRing u)) (a) (r : M) :
    w.sectionSol (σ := u) l.cart a r = w.sol l a r := by
  let x : (Sp R).GeomPt := .ofRing u
  let t : x.Lift (Sp.map u) := ⟨𝟙 _, Category.id_comp _⟩
  have e := w.sectionSol_leg l.cart t l (.id _) (by simp) a
  rw [Along.pullHet_id, LinearMap.id_apply] at e
  rw [← e]
  change _ = Sp.pre (𝟙 (Sp K)) _
  rw [← Sp.map_id, Sp.pre_map]; rfl

end Plate
end OAI.NumberTheory.Transcendence.Cell.EtReady

namespace OAI.NumberTheory.Transcendence.MeasureET

open MumfordTate.M Cell ArithKit CategoryTheory AlgebraicGeometry

/-- Legs of the ordinary locus. -/
abbrev leg (S : Stage) (y : TracePt S.base.line) :
    S.atOrdinary.Leg y.geo :=
  ⟨_, _, S.isCart_ptOrd y.x y.ok.isUnit⟩

variable {S : Stage} {y z : TracePt S.base.line}

theorem change_leg {A : Type} [CommRing A] [Algebra ℚ A] {x : A}
    (f : A →+* y.Ω) (e : f x = y.x) (hx : S.On x) :
    (S.change f e).base ≫ (S.ptOrd x hx).base = (leg S y).arrow.base := by
  simpa using! congrArg Along.base (S.change_ord f e hx y.ok.isUnit)

variable [EtCellPBC.{0}]

/-- Anchored frame on a measuring stage. -/
abbrev Frame (S : Stage) (I : Type) :=
  Pal (leg S (base S.base)) S.r I

theorem trHet_change {R : Type} [Ring R] {i : ℤ}
    (h : S.atOrdinary.EtReady R i) (f : y.Hom z) (a) :
    h.trHet (leg S y) (leg S z) f.embedding.path a =
      (S.change f.f f.map_x).pullHet R i a :=
  h.trHet_embedding _ _ _ _ (change_leg f.f f.map_x y.ok.isUnit) a

theorem trET_change {p : ℕ} [Fact p.Prime] {i : ℤ}
    (h : S.atOrdinary.AdicReady p i) (f : y.Hom z) (a) :
    h.trET (leg S y) (leg S z) f.embedding.path a =
      (S.change f.f f.map_x).pullET p i a :=
  h.trET_embedding _ _ _ _ (change_leg f.f f.map_x y.ok.isUnit) a

namespace Frame

variable {I : Type} [Fintype I] [DecidableEq I] (P : Frame S I)

def transport : BaseTransport S I (kit S.base) where
  rhoC := P.rho
  basis {y} p _ := P.basis p (leg S y)
  integral {y} p _ := P.integral p (leg S y)
  equivFun_pre {y} p _ := P.equivFun_pre p (leg S y)
  equivFun_change {y z} p _ f g β := by
    rw [← trET_change (P.adic p) f]
    exact P.equivFun_trans p (leg S y) (leg S z) g _ β
  connect := by
    intro y z A _ _ _ x hx i j hi hj g
    let t := y.lift (S.ev x hx) i (by rw [Stage.ev_t]; exact hi)
    let u := z.lift (S.ev x hx) j (by rw [Stage.ev_t]; exact hj)
    obtain ⟨k⟩ := Site.FPath.nonempty (EtSite.preconnected _) t.up u.up
    refine ⟨extend S.base g t u k, ?_, ?_⟩
    · intro n _ b hb ζ e
      have et : t.up.rv = i := y.rv_lift ..
      have eu : u.up.rv = j := z.rv_lift ..
      exact (extend_mu S.base g t u k n ζ b hb (by rw [et]; exact e)).trans
        (DFunLike.congr_fun eu b)
    · intro p _ n β a e
      refine ⟨(P.adic p).trETZ (leg S y) (leg S z) (t.pushPath u k) β,
        P.coords_trans p (leg S y) (leg S z) g (t.pushPath u k) β, ?_⟩
      rw [AdicReady.trETZ_apply, ← e]
      exact ((P.ready (p^n)).trHet_pushPath (leg S y) (leg S z) (S.isCart_ptOrd x hx) t u k
        (S.change i hi) (change_leg (y := y) i hi hx)
        (S.change j hj) (change_leg (y := z) j hj hx) a).symm

theorem basis_start (p : ℕ) [Fact p.Prime] :
    P.transport.basis p (kit S.base).start = P.b p :=
  P.basis_refl p

end Frame
end OAI.NumberTheory.Transcendence.MeasureET

/-! ### Smooth proper families; extending the model -/

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry CategoryTheory

namespace Cell

variable [EtCellPBC.{0}] [SmoothGeneric]
variable {R : Type} [CommRing R] [IsNoetherianRing R] [IsDomain R]
  {A : Cell (SFT (Sp R))}

theorem ready_of_smooth (hp : ∀ j, IsProper (A.X j).π)
    (hs : ∀ j, Smooth (A.X j).π)
    (n : ℕ) [NeZero n] (hn : IsUnit (n : R)) (i : ℤ)
    {x : (Sp R).GeomPt} (l : A.Leg x) (fin : Finite (l.cell.Het (ZMod n) i)) :
    A.EtReady (ZMod n) i where
  toEtProper := etProper_zmod hp n
  lisse := (etProper_zmod hp n).lisse_of_one hs
    (by simpa using hn.map (Sp.global (R := R))) i x
    (Finite.of_equiv _ (l.stalk (ZMod n) i).toEquiv)

theorem adic_of_smooth {T : Scheme.{0}} {B : Cell (SFT T)}
    (hp : ∀ j, IsProper (A.X j).π) (hs : ∀ j, Smooth (A.X j).π)
    {p : ℕ} [Fact p.Prime] (hu : IsUnit (p : R)) {i : ℤ}
    {u : T ⟶ Sp R} {f : Along B A u} (hf : f.IsCart) (h : B.AdicReady p i)
    {x : T.GeomPt} (l : B.Leg x) :
    A.AdicReady p i where
  ready k :=
    ready_of_smooth hp hs _ (by simpa using hu.pow k) i
      (x := x.push u) ⟨_, _, l.cart.comp hf⟩ ((h.ready k).finite l)

end Cell

namespace MeasureET

open ArithKit MumfordTate.M Cell

section
variable [EtCellPBC.{0}] [SmoothGeneric]

theorem ordinary_ready (S : Stage) (y : TracePt S.base.line)
    (fin : ∀ n [NeZero n], Finite ((S.atPt y.x).Het (ZMod n) S.r)) :
    S.atOrdinary.FullReady S.r where
  ready n _ :=
    have : IsNoetherianRing S.R := IsLocalization.isNoetherianRing
      (Submonoid.powers S.C.d) S.R inferInstance
    ready_of_smooth (fun j => @IsProjective.isProper _ _ _ (S.projective_atOrdinary j))
      S.smooth_atOrdinary n
      (by simpa using ((show (n : ℚ) ≠ 0 by simp [NeZero.ne]).isUnit.map (algebraMap ℚ S.R)))
      S.r (leg S y) (fin n)

end

private theorem noeth_subring (O : Subring ℚ) : IsNoetherianRing O := by
  let M : Submonoid ℤ := (IsUnit.submonoid O).comap (algebraMap ℤ O)
  have : IsLocalization M O := by
    use fun i => i.property
    · intro x
      let q : ℚ := x
      let f := algebraMap ℤ O
      have e : x * f q.den = f q.num := Subtype.ext (by simp [f, q])
      exact ⟨(q.num, ⟨q.den, (q.isCoprime_num_den.map f).isUnit_of_dvd'
        (dvd_of_mul_left_eq x e) dvd_rfl⟩), e⟩
    · intro i j e
      have : i = j := by simpa using e
      exact ⟨1, by rw [this]⟩
  exact IsLocalization.isNoetherianRing M O inferInstance

open Filter
open Polynomial hiding coeff

def coordRatMap (B : MumfordTate.L.Base) (q : Nat.Primes) :=
  algebraMap (coord B q) B.line.R

theorem ordinary_spread (S : Stage) [BeaconSpread] :
    ∀ᶠ q in cofinite,
      ∃ (A : Cell (SFT (Sp (coord S.base q))))
        (f : Along S.atOrdinary A (Sp.map (coordRatMap S.base q))),
        f.IsCart ∧ (∀ j, IsProper (A.X j).π) ∧ (∀ j, Smooth (A.X j).π) := by
  obtain ⟨N, hN, R, _, _, g, C, _, a, -⟩ := BeaconSpread.spread S.C S.beacon
  filter_upwards [eventually_coeff_unit hN] with q hq
  let e : R →+* coeff q := IsLocalization.Away.lift N
    (g := algebraMap ℤ (coeff q)) hq
  let v := (algebraMap (coeff q) (coord S.base q)).comp e
  have hd : C.d.map e = S.base.dOver (coeff q) := by
    have eg : (coeff q).subtype.comp e = g :=
      IsLocalization.ringHom_ext (Submonoid.powers N) (Subsingleton.elim ..)
    apply Polynomial.map_injective (coeff q).subtype Subtype.val_injective
    rw [Polynomial.map_map, eg, S.base.map_dOver, S.base.dOver_rat]
    exact a.aff.d_map
  let t := S.base.t (coeff q)
  have hu : IsUnit (C.d.eval₂ v t) := by
    have := (S.base.ordinary_iff_eval₂ (algebraMap (coeff q) _) t).mp
      (S.base.ordinary_t _)
    rwa [← hd, eval₂_map] at this
  let u := coordRatMap S.base q
  have eu : u.comp v = (algebraMap ℚ _).comp g :=
    IsLocalization.ringHom_ext (Submonoid.powers N) (Subsingleton.elim ..)
  have fac : Sp.map u ≫ C.aff.place v t = S.C.ord ≫ a.hom := by
    rw [MeasuringChart.map_place, eu, S.C.ord_eq_place, a.aff.place,
      show u t = _ from MumfordTate.F.algebraMap_coord_t ..]
  let c := (S.C.ordinaryCart.comp a.cart).factor (C.fiberCart v t) _ fac
  exact ⟨Cube.cell (C.fiber v t), Cube.along c, Cube.isCart_along _,
    (fun j => @IsProjective.isProper _ _ _ (C.projective_fiber v t j)),
    (fun j => C.smooth_fiber v t hu j)⟩

open Matrix

variable [EtCellPBC.{0}] [SmoothGeneric] [BeaconSpread]

/-- Good reduction away from finitely many primes. The action at p is
trivial on loops trivial over the model localized at q ≠ p. -/
theorem Frame.quiet {S : Stage} {I : Type} [Fintype I] [DecidableEq I]
    (P : Frame S I) :
    ∀ᶠ q in cofinite, ∀ (g : ArithKit.Γ S.base), bad S.base q g →
      ∀ p ≠ q, GeneralLinearGroup.map (ZHat.proj p) (P.rho g) = 1 := by
  filter_upwards [ordinary_spread S]
  rintro q ⟨A, f, hf, proper, smooth⟩ g hg p ne
  have up : IsUnit (p.val : coeff q) := by
    rw [coeff_unit, Nat.coprime_primes q.2 p.2]
    exact fun e => ne (Subtype.ext e.symm)
  have hu : IsUnit (p.val : coord S.base q) := by
    simpa using up.map (algebraMap (coeff q) (coord S.base q))
  have := coord_domain S.base (coeff q)
  have := noeth_subring (coeff q)
  have : IsNoetherianRing (coord S.base q) :=
    IsLocalization.isNoetherianRing (Submonoid.powers (S.base.dOver (coeff q))) _ inferInstance
  exact P.proj_eq_one p hf (adic_of_smooth proper smooth hu hf (P.adic p)
    (leg S (base S.base))) g hg

end MeasureET
end OAI.NumberTheory.Transcendence
