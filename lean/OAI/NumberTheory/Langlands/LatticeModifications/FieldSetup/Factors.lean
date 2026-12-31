module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Height
public import OAI.NumberTheory.Langlands.LatticeModifications.RepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.Shear

/-!
# Period factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix MGL Digit Period Multiplicative Real

def swell (ι : Type) [Fintype ι] [DecidableEq ι] :
    Multiplicative ℝ →* GL ι ℝ :=
  (GeneralLinearGroup.scalar ι).comp {
    toFun := fun r => Units.mk0 _ (exp_ne_zero r.toAdd)
    map_one' := Units.ext exp_zero
    map_mul' := fun _ _ => Units.ext (exp_add _ _)
  }

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma ld_swell (r) : ld (swell ι r) = Fintype.card ι * r.toAdd := by
  rw [ld,swell,MonoidHom.comp_apply,GeneralLinearGroup.det_scalar,Units.val_pow_eq_pow_val]
  change log ‖exp r.toAdd ^ _‖ = _
  rw [norm_pow,norm_of_nonneg (exp_pos _).le,log_pow,log_exp]

lemma swell_comm (r) (g : GL ι ℝ) :
    swell ι r * g = g * swell ι r :=
  GeneralLinearGroup.scalar_commute ..

lemma swell_val (r) :
    (swell ι r).val = Matrix.diagonal (fun _ => exp r.toAdd) := Matrix.scalar_apply _

lemma continuous_swell : Continuous (swell ι) := by
  have h : Continuous fun r => (swell ι r).val := by
    simp_rw [swell_val]
    exact (continuous_pi fun _ => continuous_exp.comp continuous_toAdd).matrix_diagonal
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp_rw [← map_inv]
  exact h.comp continuous_inv

lemma det_map_one {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R')
    {x : GL ι R} (h : x.val.det = 1) :
    (GeneralLinearGroup.map f x).val.det = 1 := by
  change (f.mapMatrix x.val).det = _
  rw [← RingHom.map_det,h,map_one]

lemma ld_of_det_one {K : Type} [NormedField K] {x : GL ι K} (h : x.val.det = 1) : ld x = 0 := by
  change log ‖x.val.det‖ = 0
  rw [h,norm_one,log_one]

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F)

def infinityW : MGL S.n (Adele F) →* GL S.Main ℝ :=
  (GeneralLinearGroup.map Adele.real).comp S.W.toMonoidHom

lemma continuous_infinityW : Continuous S.infinityW := by
  have h : Continuous fun x => (S.W x).val := Units.continuous_val.comp S.W.continuous
  have h : Continuous fun x => (S.infinityW x).val := by
    exact h.matrix_map Adele.continuous_real
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simp_rw [← map_inv]
  exact h.comp continuous_inv

@[simp] lemma ld_infinityW [HaveRep] (x) : ld (S.infinityW x) = 0 :=
  ld_of_det_one (det_map_one Adele.real (S.rep.det x))

lemma det_wp [HaveRep] (p x) : (S.Wp p x).val.det = 1 :=
  det_map_one _ (S.rep.det _)

variable {S} {p : Nat.Primes}

namespace Scope.Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (d : S.Dial)

def adjusted := MGL.split _ _ (.ofAdd (X.adjust d)) * X.h

lemma main_real :
    (X.mainΛ d).real =
      (swell _ (.ofAdd d.mainScale) * S.infinityW (X.adjusted d))⁻¹ := by
  change (GeneralLinearGroup.map Adele.real (S.absAdele _ _ _))⁻¹ = _
  rw [absAdele, map_mul, map_mul, real_shear, mul_one, Rep.real_oo]
  rfl

lemma main_fin [HaveRep] (q : Nat.Primes) :
    (X.mainΛ d).fin q = S.Wp q X.h * S.shearP q :=
  S.absWp q S.rep.split ..

lemma aux_real (i) :
    (auxΛ d i).real = (swell _ (.ofAdd (d.auxR i)))⁻¹ :=
  congrArg Inv.inv (Rep.real_oo ..)

lemma aux_fin (i q) [Fact q.Prime] : (auxΛ d i).fin q = 1 :=
  Rep.padic_oo ..

variable [HaveRep]

lemma ld_fin_main (q : Nat.Primes) :
    ld ((X.mainΛ d).fin q) = ld (S.shearP q) := by
  rw [X.main_fin d q,ld_mul,ld_of_det_one (det_wp ..),zero_add]

lemma ld_fin (b) : ld ((X.traj d b).Λ.fin p) = 0 := by
  cases b
  · have h : Period.lat (S.shearP p) = Period.lat 1 := by
      rw [← same_iff_lat_eq]
      simpa [Same] using (S.whole_shearP p l.level).symm
    exact (X.ld_fin_main d p).trans ((ld_eq h).trans ld_one)
  · change ld ((auxΛ _ _).fin p) = 0
    rw [aux_fin,ld_one]

lemma offVol (b) :
    (X.traj d b).Λ.offVol p = -(Fintype.card (S.Idx b) * b.elim d.mainR d.auxR) := by
  rw [Period.offVol, X.ld_fin d b,add_zero]
  cases b
  · change ld (X.mainΛ d).real - ∑ᶠ q : Nat.Primes, ld ((X.mainΛ d).fin q) =
      -(Fintype.card S.Main * d.mainR)
    simp_rw [X.ld_fin_main d]
    rw [main_real,ld_inv,ld_mul,ld_infinityW,ld_swell,add_zero,toAdd_ofAdd,
      Dial.mainScale,mul_sub]
    have h : (Fintype.card S.Main : ℝ) * S.loss = ∑ᶠ q, ld (S.shearP q) :=
      mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)
    rw [h]
    ring
  · rename_i i
    change ld (auxΛ d i).real - ∑ᶠ q : Nat.Primes, ld ((auxΛ d i).fin q) = _
    simp only [aux_fin,ld_one,finsum_zero,sub_zero]
    rw [aux_real,ld_inv,ld_swell]
    rfl

lemma det_mainRat : X.mainRat.val.det = 1 := S.det_wp p X.h

lemma ld_ref (b) : ld (X.ref b) = 0 := by
  cases b
  · exact ld_of_det_one X.det_mainRat
  · exact ld_one

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
