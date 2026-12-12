module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete
public import Mathlib.RingTheory.Etale.Basic

/-! Formal étaleness for the basic trays. -/

public section

namespace OAI.NumberTheory.Transcendence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

namespace CDGA


variable (R) in
lemma d_formallyUnramified [Algebra.FormallyUnramified R S]
    (T : CDGA) (f : S →+* T.deg0) (h : ∀ r, T.d (f (algebraMap R S r)) = 0)
    (s : S) : T.d (f s) = 0 := by
  let : Module S T := Module.compHom T f
  let : Module R T := Module.compHom T (algebraMap R S)
  have : IsScalarTower R S T := ⟨fun r a m => by
    rw [Algebra.smul_def, mul_smul]; rfl⟩
  let d₀ : S →ₗ[R] T :=
    { toFun := fun s => T.d (f s)
      map_add' := by simp
      map_smul' := fun r a => by
        rw [Algebra.smul_def, map_mul, GA.Piece.val_mul, T.d_mul,
          T.sign_deg0, h, zero_mul, zero_add]
        rfl }
  let D : Derivation R S T := Derivation.mk' d₀ fun a b => by
    change T.d (f (a * b)) = _
    rw [map_mul, GA.Piece.val_mul, T.d_mul, T.sign_deg0, ← T.comm_deg0, add_comm]
    rfl
  change D s = _
  rw [← D.liftKaehlerDifferential_comp_D s, Subsingleton.elim (KaehlerDifferential.D R S s) 0,
    map_zero]

end CDGA

namespace Tray

variable {T : Tray}

lemma basic_red (g : (basic R).Hom T) (x : R) :
    g.res.ring (basicRing R x) = T.red0 (g.f0 (basicEquiv R x)) :=
  g.res_red_ring _

lemma basicEtale_ext (R : Type*) [CommRing R] [Algebra R S] [Algebra.FormallyUnramified R S]
    (hn : IsNilpotent T.J) (φ ψ : (basic S).Hom T)
    (h : φ.comp (basicMap (algebraMap R S)) = ψ.comp (basicMap (algebraMap R S)))
    (h' : φ.res = ψ.res) : φ = ψ := by
  let : Algebra R T.deg0 :=
    (φ.f0.comp ((basicEquiv S).toRingHom.comp (algebraMap R S))).toAlgebra
  let F : S →ₐ[R] T.deg0 := ⟨φ.f0.comp (basicEquiv S).toRingHom, fun _ => rfl⟩
  let G : S →ₐ[R] T.deg0 :=
    ⟨ψ.f0.comp (basicEquiv S).toRingHom,
      fun r => congrArg (fun v => v.f0 (basicEquiv R r)) h.symm⟩
  have : F = G := Algebra.FormallyUnramified.ext _ hn fun x =>
    T.quotEquiv.injective (by
      rw [quotEquiv_mk, quotEquiv_mk]
      exact (basic_red φ x).symm.trans (by rw [h']; exact basic_red ψ x))
  exact basic_ext fun x => congrArg GA.Piece.val (AlgHom.congr_fun this x)

lemma basicEtale_lift [Algebra.FormallyEtale R S] (hn : IsNilpotent T.J)
    (b : (basic R).Hom T) (c : (basic S).res.Hom T.res)
    (h : c.comp (basicMap (algebraMap R S)).res = b.res) :
    ∃ g : (basic S).Hom T, g.comp (basicMap (algebraMap R S)) = b ∧ g.res = c := by
  let : Algebra R T.deg0 := (b.f0.comp (basicEquiv R).toRingHom).toAlgebra
  let C : S →ₐ[R] T.deg0 ⧸ T.J :=
    { T.quotEquiv.symm.toRingHom.comp (c.ring.comp (basicRing S).toRingHom) with
      commutes' := fun r => by
        change T.quotEquiv.symm (c.ring (basicRing S _)) = _
        rw [← basicMap_ring]
        change T.quotEquiv.symm ((c.comp _).ring _) = _
        rw [h, basic_red, quotEquiv_symm_red]
        rfl }
  obtain ⟨f,hf⟩ := Algebra.FormallySmooth.exists_lift _ hn C
  have hd : ∀ x : S, T.d (f x) = 0 := CDGA.d_formallyUnramified R T.toCDGA f.toRingHom fun r => by
    change T.d (f _) = 0
    rw [AlgHom.commutes]
    exact (b.basicConstants r).prop
  refine ⟨basicLift f.toRingHom hd, basic_ext (fun r => ?_), basicRes_ext T.res_isLog fun s => ?_⟩
  · exact congrArg GA.Piece.val (f.commutes r)
  · rw [basic_red, basicLift_equiv]
    apply T.quotEquiv.symm.injective
    rw [quotEquiv_symm_red]
    exact AlgHom.congr_fun hf s

lemma Frame.At.isNilpotent_J {D : Frame} {L : ℕ∞} (h : D.At L) (hL : L ≠ ⊤) :
    IsNilpotent D.J := by
  have hp (n : ℕ) : D.J ^ n ≤ (D.F n).deg0 := by
    induction n with
    | zero => rw [D.F_zero]; exact fun _ _ => trivial
    | succ n ih =>
      rw [pow_succ]
      exact Ideal.mul_le.mpr fun _ hx _ hy => D.F_mul (ih hx) hy
  exact ⟨L.toNat, bot_unique fun _ hx =>
    GA.Piece.val_eq_zero.mp (h.eq_zero (ENat.natCast_toNat hL).ge (hp _ hx))⟩

end Tray
end OAI.NumberTheory.Transcendence
