module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.FiniteTransport
import OAI.NumberTheory.Transcendence.MumfordTate.A.RoundIntegral
import OAI.NumberTheory.Transcendence.Arith.Local.CycBridge
import OAI.NumberTheory.Transcendence.Shared.PadicMod
import OAI.NumberTheory.Transcendence.Torsion.Realize
import OAI.NumberTheory.Transcendence.Deep.Artin.IntegralProof

/-!
# Integral adelic sweep matrices

Transport in marking bases. Like `CellMatrices` but here we are on a
groupoid of complex points, not using full `EtProper` or an anchor.
Includes the Tate spin on the arithmetic paths.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport

open AlgebraicGeometry CategoryTheory
open Cell Curves Arch Site Matrix Deep Groups MumfordTate
open scoped Topology

variable {A : Type} [CommRing A] {X : Cell (SchFT A)} {d : ℤ}
variable {x y z : Pt A} {σ : GalC}
variable {n : Type}

section

open EtEmbedding Arith.Local

variable [Algebra ℚ A]

private lemma conjugate_paths {S : Site} {a b c o : S.pt}
    (i : S.FPath o a) (j : S.FPath o b) (k : S.FPath o c)
    (u : S.FPath a b) (v : S.FPath b c) :
    (i.trans (u.trans v)).trans k.symm =
      ((j.trans v).trans k.symm) * ((i.trans u).trans j.symm) := by
  simp only [FPath.mul_def, FPath.trans_assoc, FPath.symm_trans_assoc]

lemma continuous_arithmetic : Continuous (arithmetic (x := x) (y := y)) :=
  (continuous_fundamental omega).comp (FPath.continuous_trans.comp
    ((FPath.continuous_trans.comp
      (continuous_const.prodMk (EtSite.map prime).continuous_sendPath)).prodMk continuous_const))

lemma arithmetic_refl (x : Pt A) : arithmetic (x := x) (.refl _) = 1 := by
  simp only [arithmetic, Geom.sendPath_refl, FPath.trans_refl, FPath.trans_symm]
  exact map_one (fundamental omega)

lemma arithmetic_trans (v : Wire x y) (w : Wire y z) :
    arithmetic (v.trans w) = arithmetic w * arithmetic v := by
  unfold arithmetic
  refine Eq.trans (congrArg (fundamental omega) ?_) (map_mul (fundamental omega) _ _)
  rw [Geom.sendPath_trans]
  exact conjugate_paths ..

lemma arithmetic_walk [EtaleAnFacts] (q : πpath x y) :
    arithmetic (walkWire q) = 1 := by
  have e : (EtSite.map prime).sendPath (walkWire q) = (rat (RingHom.id ℂ)).path :=
    (Arch.sendPath_path (.id _) q prime).trans (path_rat _ q)
  rw [arithmetic, e, ← comp_path]
  have : (rat (RingHom.id ℂ)).comp (enter x) = enter y := by
    ext; rfl
  rw [this, FPath.trans_symm]
  exact map_one (fundamental omega)

lemma arithmetic_wire (h : Changes σ x y) :
    arithmetic h.wire = galCRes σ := by
  have e : (h.emb.push prime).comp (enter x) =
      (enter y).comp (ofGal omega (galCRes σ)) := by
    ext a
    exact (galCRes_coe σ a).symm
  rw [arithmetic, Changes.wire, EtEmbedding.sendPath_path, ← comp_path, e, comp_path,
    FPath.trans_assoc, FPath.trans_symm, FPath.trans_refl, fundamental_path]

def rotor (t : ℤ) (w : Wire x y) : ZHatˣ :=
  cycHat (arithmetic w) ^ t

lemma continuous_rotor (t : ℤ) :
    Continuous (rotor (x := x) (y := y) t) :=
  (continuous_cycHat.comp continuous_arithmetic).zpow t

lemma rotor_refl (t : ℤ) (x : Pt A) : rotor t (x := x) (.refl _) = 1 := by
  rw [rotor, arithmetic_refl, map_one, one_zpow]

lemma rotor_walk [EtaleAnFacts] (t : ℤ) (q : πpath x y) : rotor t (walkWire q) = 1 := by
  rw [rotor, arithmetic_walk, map_one, one_zpow]

lemma rotor_trans (t : ℤ) (v : Wire x y) (w : Wire y z) :
    rotor t (v.trans w) = rotor t w * rotor t v := by
  rw [rotor, arithmetic_trans, map_mul, mul_zpow]
  rfl

lemma local_cyc (p : Nat.Primes) (w : Wire x y) :
    (Units.map (ZHat.localMap p).toMonoidHom (cycHat (arithmetic w))).val =
      spin p w :=
  congrArg (fun x : ℤ_[p] => (x : ℚ_[p])) (cycHat_apply _ _)

lemma spin_ne (p : Nat.Primes) (w : Wire x y) :
    spin p w ≠ 0 := by
  rw [← local_cyc]
  exact Units.ne_zero _

lemma local_rotor (p : Nat.Primes) (t : ℤ) (w : Wire x y) :
    ZHat.localMap p (rotor t w) = spin p w ^ t := by
  change (Units.map (ZHat.localMap p).toMonoidHom (_ ^ t)).val = _
  rw [map_zpow, Units.val_zpow_eq_zpow_val, local_cyc]

lemma spin_wire (p : Nat.Primes) (h : Changes σ x y) :
    spin p h.wire = chi p σ := by
  rw [spin, arithmetic_wire]
  rfl

end

section

variable (s : Scale n X d) (L : Legs X) (p : Nat.Primes)

abbrev rods (x : Pt A) :=
  (L x).arrow.etLift p d (pt_idC x) ∘ s.b x

variable [ArtinKit]

lemma rods_basis (x : Pt A) : FormsBasis ℚ_[p] (rods s L p x) :=
  (s.b x).formsBasis.map_bc ((L x).cart.isBC_etLift _ _ _)

abbrev axes (x : Pt A) := (rods_basis s L p x).basis

lemma axes_eq (x : Pt A) : (axes s L p x : n → _) = rods s L p x :=
  (rods_basis s L p x).coe_basis

lemma axes_integral (x : Pt A) :
    OAI.NumberTheory.Transcendence.IntegralBasis ((L x).cell.etTower p d).toRat (axes s L p x) :=
  (L x).cart.etLift_integral p _ _ (s.integral x) _ (congrFun (axes_eq s L p x))

end

namespace Reel

variable [ArtinKit] [DecidableEq n] [Fintype n] {L : Legs X} (s : Scale n X d)
variable {solid : Solid X} (r : Reel L solid d)

lemma exists_base (w : Wire x y) :
    ∃ M : Matrix n n ZHat, ∀ p : Nat.Primes,
      M.map (ZHat.localMap p) =
        LinearMap.toMatrix (axes s L p x) (axes s L p y) (r.ride p w).rat := by
  choose M h using fun p : Nat.Primes =>
    (axes_integral s L p x).exists_matrix (axes_integral s L p y)
      (r.ride p w).lim (r.ride p w).rat (fun a => ((r.ride p w).rat_toRat a).symm)
  exact ⟨.of (fun i j p => M p i j),h⟩

def base (w : Wire x y) := (r.exists_base s w).choose

lemma map_base (w : Wire x y) (p : Nat.Primes) :
    (r.base s w).map (ZHat.localMap p) =
      LinearMap.toMatrix (axes s L p x) (axes s L p y) (r.ride p w).rat :=
  (r.exists_base s w).choose_spec p

lemma expresses_base (w : Wire x y) (p : Nat.Primes) :
    Expresses ((r.base s w).map (ZHat.localMap p))
      ((r.ride p w).rat ∘ rods s L p x) (rods s L p y) := by
  rw [map_base, ← axes_eq, ← axes_eq]
  exact .toMatrix ..

lemma base_refl (x : Pt A) : r.base s (x := x) (.refl _) = 1 := by
  refine Pal.matrix_ext fun p => ?_
  rw [map_base, ride_refl, ATower.Hom.id_rat, LinearMap.toMatrix_id, Matrix.map_one]
  · exact map_zero _
  · exact map_one _

lemma base_trans (v : Wire x y) (w : Wire y z) :
    r.base s (v.trans w) = r.base s w * r.base s v := by
  refine Pal.matrix_ext fun p => ?_
  rw [Matrix.map_mul, map_base, map_base, map_base, ride_trans,
    ATower.Hom.comp_rat, LinearMap.toMatrix_comp _ (axes s L p y)]

/- Same finite-stage continuity criterion as Deep/Lisse/CellMatrices. -/
omit [ArtinKit] in
private lemma compact_continuity {p : ℕ} [Fact p.Prime] {T : ATower p}
    (ht : T.Strict) {U : Type*} [TopologicalSpace U] (v : U → T.Lim)
    (hv : ∀ k, IsLocallyConstant (fun u => v u k)) (f : T.Lim →ₗ[ℤ_[p]] ℤ_[p]) :
    Continuous (f ∘ v) := by
  have emb : Topology.IsEmbedding (fun x : ℤ_[p] => fun k : ℕ => PadicInt.toZModPow k x) :=
    ((continuous_pi (fun k => PadicInt.continuous_toZModPow k)).isClosedEmbedding
      (fun _ _ e => PadicInt.ext_of_toZModPow.mp (congrFun e))).isEmbedding
  refine emb.continuous_iff.mpr (continuous_pi fun k => IsLocallyConstant.continuous ?_)
  rw [IsLocallyConstant.iff_eventually_eq]
  intro u
  filter_upwards [(hv k).eventually_eq u] with z hz
  obtain ⟨c, e⟩ := ht k (v z - v u) (sub_eq_zero (G := T k) |>.mpr hz)
  simp only [Function.comp_apply]
  rw [← sub_eq_zero, ← map_sub, ← map_sub, ← e, map_nsmul, map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

lemma continuous_base (i j : n) :
    Continuous (fun w : Wire x y => r.base s w i j) := by
  refine continuous_pi fun p => ?_
  have hx := axes_integral s L p x
  have hy := axes_integral s L p y
  obtain ⟨v,hv⟩ := hx.coords_surjective (Pi.single j 1)
  have ht := (ArtinKit.integral_and_strict (L y).cell (Sp.pt (RingHom.id ℂ)) p d).2
  refine (compact_continuity ht (fun w => (r.ride p w).lim v)
    (fun k => (r.lc (p.val^k) x y).comp (fun e => e (v k)))
    (LinearMap.proj i ∘ₗ hy.coords)).congr ?_
  intro w
  have e := hx.mulVec_coords hy (r.ride p w).rat
    (A := (r.base s w).map (ZHat.proj p)) (r.map_base s w p)
    ((r.ride p w).rat_toRat v).symm
  change hy.coords _ i = _
  rw [← e, hv]
  simp

variable [Algebra ℚ A] (t : ℤ)

def twisted (w : Wire x y) : Matrix n n ZHat :=
  (rotor t w).val • r.base s w

lemma twisted_refl (x : Pt A) : r.twisted s t (x := x) (.refl _) = 1 := by
  rw [twisted, rotor_refl, Units.val_one, one_smul, base_refl]

lemma twisted_trans (v : Wire x y) (w : Wire y z) :
    r.twisted s t (v.trans w) = r.twisted s t w * r.twisted s t v := by
  unfold twisted
  rw [base_trans, rotor_trans, Units.val_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

def matrix (w : Wire x y) : GL n ZHat :=
  ⟨r.twisted s t w, r.twisted s t w.symm,
    by rw [← twisted_trans, FPath.symm_trans, twisted_refl],
    by rw [← twisted_trans, FPath.trans_symm, twisted_refl]⟩

lemma matrix_refl (x : Pt A) : r.matrix s t (x := x) (.refl _) = 1 :=
  Units.ext (r.twisted_refl s t x)

lemma matrix_trans (v : Wire x y) (w : Wire y z) :
    r.matrix s t (v.trans w) = r.matrix s t w * r.matrix s t v :=
  Units.ext (r.twisted_trans s t v w)

lemma continuous_matrix :
    Continuous (r.matrix s t (x := x) (y := y)) :=
  ZHat.continuous_gl_iff'.mpr fun i j =>
    (Units.continuous_val.comp (continuous_rotor t)).mul (r.continuous_base s i j)

lemma expresses_matrix (w : Wire x y) (p : Nat.Primes) :
    Expresses (spin p w ^ (-t) • (r.matrix s t w).val.map (ZHat.localMap p))
      ((r.ride p w).rat ∘ rods s L p x) (rods s L p y) := by
  change Expresses (_ • (r.twisted s t w).map _) _ _
  rw [twisted, Matrix.map_smulₛₗ _ (ZHat.localMap p) _ (fun _ => map_mul ..),
    local_rotor, smul_smul, ← zpow_add₀ (spin_ne p w), neg_add_cancel, zpow_zero, one_smul]
  exact r.expresses_base s w p

lemma walks (q : πpath x y) (M : GL n ℤ) (e : s.Transports q M) :
    r.matrix s t (walkWire q) = inc ZHat M := by
  refine Units.ext ?_
  change r.twisted s t _ = _
  rw [twisted, rotor_walk, Units.val_one, one_smul]
  refine Pal.matrix_ext fun p => ?_
  let f := (L y).arrow.etLift p d (pt_idC y)
  have h := Expresses.mapₛₗ e f
  have me : ((inc ℚ) M).val.map (algebraMap ℚ ℚ_[p]) =
      (inc ZHat M).val.map (ZHat.localMap p) :=
    Matrix.ext fun i j =>
      DFunLike.congr_fun
        (Subsingleton.elim ((algebraMap ℚ ℚ_[p]).comp (algebraMap ℤ ℚ))
          ((ZHat.localMap p).comp (algebraMap ℤ ZHat))) (M.val i j)
  rw [me] at h
  exact (r.expresses_base s _ p).unique
    (h.congr_left fun j => (r.ride_etLift p q (s.b x j)).symm)
    (rods_basis s L p y).linearIndependent

end Reel

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport
