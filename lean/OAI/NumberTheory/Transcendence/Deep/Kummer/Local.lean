module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Kummer
import OAI.NumberTheory.Transcendence.Deep.Kummer.Torsor
import OAI.NumberTheory.Transcendence.Deep.Lisse.Affine

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence
namespace KummerRoot

variable {X : Scheme.{0}} {n : ℕ}

public lemma kummer_eq_zero_iff (z : On n X) (u : Γ(X, ⊤)ˣ) :
    z.kummer u = 0 ↔ ∃ v : Γ(X, ⊤)ˣ, v ^ n = u := by
  have hk : z.HasKummer u 0 ↔ 0 = z.kummer u := by
    simpa using z.hasKummer_iff_kummer u 0
  rw [eq_comm, ← hk]
  constructor
  · intro h
    obtain ⟨s, hpow, h⟩ := (hasKummer_iff ..).mp h
    rw [map_zero, @eq_comm _ 0, neg_eq_zero, AbSh.δ0_zero_iff] at h
    obtain ⟨v, hv⟩ := (EtO.global_iff (X := X)
      (fun x => (@Additive.toMul x.Oˣ (s x)).val)).mp h
    have e : v ^ n = u.val := by
      apply (EtO.globalEquiv X).injective
      ext x t
      rw [EtO.globalEquiv_apply, EtO.globalEquiv_apply, map_pow, ← hv]
      exact congrArg (fun s => (@Additive.toMul x.Oˣ s).val) (congrFun hpow x)
    have is : IsUnit v := (isUnit_pow_iff z.pos.ne').mp (by rw [e]; exact u.isUnit)
    exact ⟨is.unit, Units.ext e⟩
  · rintro ⟨v, rfl⟩
    exact z.hasKummer_pow v

private abbrev T (k : (Const n X).D1) (hk : (Const n X).δ1 k = 0) :
    Sheets (S := EtSite X) (fun _ => ZMod n) :=
  (Const n X).torsor k hk

section
variable (z : On n X)

private lemma realizes {k : (Const n X).D1} {hk : (Const n X).δ1 k = 0}
    (F : ∀ x : X.GeomPt, ZMod n → x.O)
    (hF : (T k hk).Map (EtO X).sheets F)
    (heig : ∀ x t, F x t = (z.map x.germ).exp t * F x 0)
    (u : Γ(X, ⊤)ˣ)
    (hu : ∀ x : X.GeomPt, x.germ u.val = (F x 0) ^ n) :
    z.HasKummer u k := by
  have is (x : X.GeomPt) : IsUnit (F x 0) :=
    (isUnit_pow_iff z.pos.ne').mp (by rw [← hu]; exact u.isUnit.map _)
  let s : (UnitsSh X).D0 := fun x => Additive.ofMul (is x).unit
  rw [hasKummer_iff]
  refine ⟨s, funext fun x => ?_, ?_⟩
  · apply Additive.toMul.injective
    apply Units.ext
    exact (hu x).symm
  · rw [← AbSh.torsor_map_iff k hk]
    change (T k hk).Map (EtO X).sheets
      (fun x t => (@Additive.toMul x.Oˣ (z.expSh.app x t + s x)).val)
    convert hF using 1
    funext x t
    rw [expSh_app]
    exact (heig x t).symm

private lemma global_power {k : (Const n X).D1} {hk : (Const n X).δ1 k = 0}
    (F : ∀ x : X.GeomPt, ZMod n → x.O)
    (hF : (T k hk).Map (EtO X).sheets F)
    (heig : ∀ x t, F x t = (z.map x.germ).exp t * F x 0) :
    ∃ u : Γ(X, ⊤), ∀ x : X.GeomPt, (F x 0) ^ n = x.germ u := by
  have hm (m : ℕ) : (T k hk).Map (EtO X).sheets (fun x t => (F x t) ^ m) := by
    intro U s hs
    obtain ⟨v, hv⟩ := hF hs
    exact ⟨v ^ m, fun x t => by simpa [map_pow] using congrArg (· ^ m) (hv x t)⟩
  refine (EtO.global_iff ..).mp ?_
  rw [Sheets.global_iff_coact]
  intro x
  rw [(hm n).coact x 0]
  induction (T k hk).coact x 0 using Site.G.inductionOn with
  | _ U s t =>
    rw [Site.G.map_germ, Site.G.global_eq_germ _ t]
    refine congrArg (fun s => Site.G.germ s t) (funext fun y => funext fun v => ?_)
    rw [heig y (s y v), mul_pow, ← Units.val_pow_eq_pow_val, exp_pow, Units.val_one, one_mul]

variable [NeZero n]

private def resolve (G : ∀ x : X.GeomPt, ZMod n → x.O) (x : X.GeomPt)
    (t : ZMod n) : x.O :=
  ∑ i : ZMod n, (z.map x.germ).exp (-i) * G x (i + t)

private lemma resolve_eig (G : ∀ x : X.GeomPt, ZMod n → x.O) (x : X.GeomPt) (t : ZMod n) :
    z.resolve G x t = (z.map x.germ).exp t * z.resolve G x 0 := by
  rw [resolve, resolve, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun i => ?_
  rw [add_zero, Equiv.coe_addRight, ← mul_assoc, ← Units.val_mul, ← exp_add,
    neg_add_rev, ← add_assoc, add_neg_cancel, zero_add]

private lemma map_resolve {k : (Const n X).D1} {hk : (Const n X).δ1 k = 0}
    (G : ∀ x : X.GeomPt, ZMod n → x.O) (hG : (T k hk).Map (EtO X).sheets G) :
    (T k hk).Map (EtO X).sheets (z.resolve G) := by
  intro U s hs
  have hi (i : ZMod n) := hG ((Const n X).torsor_translate k hk (s := fun _ => i)
    (Sheets.global_const (EtSite X) i) hs)
  choose v hv using hi
  refine ⟨∑ i : ZMod n, U.hom.appTop (z.exp (-i)).val * v i, fun x t => ?_⟩
  change z.resolve G x (s x t) = _
  rw [resolve, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, ← hv i x t, OverPoint.Lift.germ_appTop, exp_map]
  rfl

end

variable {R : Type} [CommRing R]

section
variable {B : Type} [CommRing B] [Algebra R B] [Algebra.Etale R B]

private lemma sol_eval (b : B) :
    ∃ G, (EtSite.sol R B).Map (EtO (Sp R)).sheets G ∧
      ∀ (x : (Sp R).GeomPt) (u : Sol x.rv B), x.val (G x u) = u b := by
  have : Etale (Sp.map (algebraMap R B)) := EtSite.sp_etale ..
  let G (x : (Sp R).GeomPt) (u : Sol x.rv B) :=
    (x.liftSol.symm u).germ (Sp.global b)
  refine ⟨G, EtSite.map_sol_iff.mpr ?_, fun x u => ?_⟩
  · refine ⟨Sp.global b, fun x t => ?_⟩
    exact congrArg (fun v => OverPoint.Lift.germ v _) (x.liftSol.symm_apply_apply t)
  · obtain ⟨t, rfl⟩ := x.liftSol.surjective u
    dsimp only [G]
    rw [Equiv.symm_apply_apply, OverPoint.Lift.germ_val, Scheme.pt.evalΓ_global]
    rfl

end

section
variable [ConnectedSpace (PrimeSpectrum R)]

private lemma nonvanishing
    (z : On n (Sp R)) [NeZero n] {k : (Const n (Sp R)).D1}
    (hk : (Const n (Sp R)).δ1 k = 0)
    (x : (Sp R).GeomPt) :
    ∃ G, (T k hk).Map (EtO (Sp R)).sheets G ∧
      x.val (z.resolve G x 0) ≠ 0 := by
  have hl : (T k hk).Lisse := (Const n (Sp R)).torsor_lisse k hk (Sheets.lisse_const _ _)
  obtain ⟨B, _, _, _, _, e, he⟩ := hl.represent
  let m (i : ZMod n) : B →* x.Ω := (e x i).toRingHom.toMonoidHom
  have hi : Function.Injective m :=
    fun _ _ h => (e x).injective (Sol.ext (by have := DFunLike.congr_fun h; exact this))
  let c (i : ZMod n) := x.val ((z.map x.germ).exp (-i))
  by_contra! h
  have rel : ∑ i, c i • (m i : B → x.Ω) = 0 := by
    funext b
    obtain ⟨G, hm, hv⟩ := sol_eval (R := R) b
    have := h _ (hm.comp he)
    simp only [resolve, add_zero, map_sum, map_mul, hv, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at this ⊢
    exact this
  have := Fintype.linearIndependent_iff.mp
    ((linearIndependent_monoidHom ..).comp m hi) c rel 0
  simp [c] at this

end

public lemma kummer_surjective_local [IsLocalRing R] (z : On n (Sp R)) :
    Function.Surjective z.kummer := by
  have : ConnectedSpace (PrimeSpectrum R) := by
    refine { isPreconnected_univ := ?_, toNonempty := ⟨IsLocalRing.closedPoint R⟩ }
    rintro U V hu hv h ⟨u, _, hu'⟩ ⟨v, _, hv'⟩
    rcases h (Set.mem_univ (IsLocalRing.closedPoint R)) with hx | hx
    · exact ⟨v, Set.mem_univ _, (IsLocalRing.specializes_closedPoint v).mem_open hu hx, hv'⟩
    · exact ⟨u, Set.mem_univ _, hu', (IsLocalRing.specializes_closedPoint u).mem_open hv hx⟩
  let t := (algebraMap (IsLocalRing.ResidueField R)
    (AlgebraicClosure (IsLocalRing.ResidueField R))).comp (IsLocalRing.residue R)
  let x := OverPoint.ofRing t
  have : NeZero n := ⟨z.pos.ne'⟩
  intro α
  obtain ⟨k, hk, rfl⟩ := Cx.cl_surj α
  obtain ⟨G, hm, hv⟩ := nonvanishing z ((AbSh.cycle_iff_constantE1 k).mp hk) x
  obtain ⟨u, hu⟩ := global_power z _ (map_resolve z G hm) (resolve_eig z G)
  have hunit : IsUnit u := by
    obtain ⟨a, rfl⟩ := Sp.global.surjective u
    have hpow := congrArg x.val (hu x)
    rw [map_pow, OverPoint.val_germ, Scheme.pt.evalΓ_global] at hpow
    have e : x.pt.toRingHom = t := OverPoint.rv_ofRing t
    exact ((isUnit_map_iff t a).mp (by rw [← e, ← hpow]; exact (isUnit_iff_ne_zero.mpr hv).pow n)).map _
  exact ⟨_, ((hasKummer_iff_kummer ..).mp (
    realizes z _ (map_resolve z G hm) (resolve_eig z G) hunit.unit fun x => (hu x).symm)).2.symm⟩

public section

variable {S : Type} [CommRing S]

private abbrev ug : Rˣ ≃* Γ(Sp R, ⊤)ˣ := Units.mapEquiv Sp.global.toMulEquiv

/-- Kummer symbol of a unit. -/
def symbol (z : KummerRoot n R) (u : Rˣ) : Et.cohom (ZMod n) (Sp R) 1 :=
  z.sp.kummer (ug u)

lemma symbol_mul (z : KummerRoot n R) (u v : Rˣ) :
    z.symbol (u * v) = z.symbol u + z.symbol v := by
  simp only [symbol, map_mul, kummer_mul]

@[simp] lemma symbol_one (z : KummerRoot n R) : z.symbol 1 = 0 := by simp [symbol]

lemma symbol_inv (z : KummerRoot n R) (u : Rˣ) :
    z.symbol u⁻¹ = -z.symbol u := by
  simp only [symbol, map_inv, kummer_inv]

lemma symbol_div (z : KummerRoot n R) (u v : Rˣ) :
    z.symbol (u / v) = z.symbol u - z.symbol v := by
  rw [div_eq_mul_inv, symbol_mul, symbol_inv, sub_eq_add_neg]

lemma symbol_pow (z : KummerRoot n R) (u : Rˣ) (a : ℕ) :
    z.symbol (u ^ a) = a • z.symbol u := by
  simp only [symbol, map_pow, kummer_pow]

lemma symbol_eq_zero (z : KummerRoot n R) (u : Rˣ) :
    z.symbol u = 0 ↔ ∃ v : Rˣ, v ^ n = u := by
  rw [symbol, kummer_eq_zero_iff, ug.surjective.exists]
  exact exists_congr fun v => by rw [← map_pow, EmbeddingLike.apply_eq_iff_eq]

lemma symbol_surjective_local [IsLocalRing R] (z : KummerRoot n R) :
    Function.Surjective z.symbol :=
  (kummer_surjective_local z.sp).comp ug.surjective

lemma pull_symbol (z : KummerRoot n R) (u : Rˣ) (f : R →+* S) :
    (Et.pull _ (Sp.map f)).H 1 (z.symbol u) =
      (z.map f).symbol (Units.map f.toMonoidHom u) := by
  rw [symbol, symbol, pull_kummer, pull_sp]
  exact congrArg _ (Units.ext (Sp.appTop_map_global f u))

lemma pull_kummer_pt (z : On n X) (u : Γ(X, ⊤)ˣ) (x : X.pt R) :
    (Et.pull _ x.hom).H 1 (z.kummer u) =
      (z.map x.evalΓ).symbol (x.evalUnit u) := by
  have e : (z.map x.evalΓ).sp = z.pull x.hom :=
    KummerRoot.ext (Sp.global.apply_symm_apply _)
  rw [pull_kummer, symbol, e]
  exact congrArg _ (Units.ext (Sp.global.apply_symm_apply _).symm)

end

end KummerRoot
end OAI.NumberTheory.Transcendence
