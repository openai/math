module

public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Closed
public import OAI.NumberTheory.Transcendence.MumfordTate.Padic.Cr
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
import OAI.NumberTheory.Transcendence.MumfordTate.G.Concrete


public section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence

noncomputable section

open Arith.Local Deep MumfordTate Matrix
namespace Groups.RSys

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}
variable {p : Nat.Primes} {ι ι' : qbar →+* Qpbar p}

/-- Filtered piece test in the local coordinates of D_dR in `IsDeRham.ddR`. -/
lemma IsDeRham.ddR_filtered (hx : X.IsDeRham)
    (i : ℤ) (v : n → localField K ι) :
    v ∈ vecSpan (toLocal K ι) (X.FdRK i) ↔
      ∀ a, ((((X.ppD p ι)⁻¹).val *ᵥ (algebraMap _ _ ∘ v)) a) ∈ BD.fil p i := by
  rw [← vecMap_mem_vecSpan_iff (algebraMap (localField K ι) (Qpbar p)), vecSpan_vecSpan]
  exact (hx.mhs.mem_vecSpan_FdRK p ι i _).trans ((hx.filtered p ι).col_iff hx.mhs i _)

omit [NumberField K] in
private lemma changeP (hx : X.IsDeRham) (h : X.InverseCrystalline p ι)
    (h' : X.InverseCrystalline p ι') (g : GQp p)
    (B : GL n ℚ_[p]) (hf : resDeg K ι = resDeg K ι')
    (hp : X.ppD p ι' =
      GeneralLinearGroup.map (BD.act g).toRingHom (X.ppD p ι) *
      GeneralLinearGroup.map (algebraMap ℚ_[p] _) B) :
    (X.crD p ι).map (BD.act g).toRingHom = X.crD p ι' := by
  have hci : X.pci p ι' = (B⁻¹).val.map (algebraMap ℚ_[p] _) *
      (X.pci p ι).map (BC.act g).toRingHom := by
    apply Matrix.map_injective (f := (BC p).val) Subtype.val_injective
    beta_reduce
    rw [h'.pci_val hx, hp, _root_.mul_inv_rev, Units.val_mul, Matrix.map_mul]
    refine congrArg₂ _ ?_ ?_
    · ext; exact ((BC p).val.commutes _).symm
    · rw [← map_inv]
      change ((X.ppD p ι)⁻¹).val.map _ = _
      rw [← h.pci_val hx]
      ext
      exact (BC.coe_act ..).symm
  have he (n : ℕ) (x : BC p) :
      (BC.φ ^ n) (BC.act g x) = BC.act g ((BC.φ ^ n) x) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ', AlgHom.mul_apply, ih, BC.φ_act]; rfl
  rw [crD_def, crD_def, hp, Units.val_mul, hci, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul]
  have e : (((B⁻¹).val.map (algebraMap ℚ_[p] _)).map (BC.φ ^ resDeg K ι')).map
      (BC p).val = ((GeneralLinearGroup.map (algebraMap ℚ_[p] (BD p)) B)⁻¹).val := by
    ext
    simp only [Matrix.map_apply, AlgHom.commutes]
    rfl
  rw [e, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (((X.pci p ι).map _).map _ |>.map _),
    Units.mul_inv, Matrix.one_mul, ← hf]
  refine congrArg₂ _ rfl ?_
  ext i j
  exact ((congrArg Subtype.val (he _ _)).trans (BC.coe_act ..)).symm

/-- Independence of the iterate on de Rham, up to identification of
completions. For use where crystalline at all embeddings (in fact
inverse crystalline suffices). -/
lemma IsDeRham.crLocal_place (hx : X.IsDeRham) (hv : SamePlace K ι ι')
    (h : X.InverseCrystalline p ι) (h' : X.InverseCrystalline p ι') :
    ∃ e : localField K ι ≃ₐ[ℚ_[p]] localField K ι',
      (∀ x, e (toLocal K ι x) = toLocal K ι' x) ∧
      (X.crLocal p ι).map e = X.crLocal p ι' := by
  obtain ⟨g,σ,rfl⟩ := samePlace_iff_orbit.mp hv
  let j := g.toRingHom.comp (ι.comp (σ : GQ).toRingHom)
  have hd : (X.crD p ι).map (BD.act g).toRingHom = X.crD p j := by
    apply changeP hx h h' g (X.rhoAdic p σ)
    · rw [resDeg_eq_f, resDeg_eq_f, (finPlace_eq_iff ..).mpr hv]
    · rw [hx.post, hx.pre, _root_.map_mul]
      congr 1
      ext
      exact (BD.act g).commutes _
  have he : IntermediateField.map g.toAlgHom (localField K ι) = localField K j := by
    rw [localField_post, localField_pre]
  let e := ((localField K ι).equivMap g.toAlgHom).trans (IntermediateField.equivOfEq he)
  have ht (x : localField K ι) :
      BD.act g (algebraMap _ _ x) = algebraMap _ _ (e x) :=
    BD.act_alg _ _
  refine ⟨e,fun x => ?_,?_⟩
  · apply (algebraMap _ (BD p)).injective
    rw [← ht, local_toBD, local_toBD, toBD_post, toBD_pre]
  · apply Matrix.map_injective (algebraMap _ (BD p)).injective
    beta_reduce
    rw [h'.crLocal_D hx, ← hd, ← h.crLocal_D hx]
    exact Matrix.ext fun _ _ => (ht _).symm

end Groups.RSys

namespace Deep

variable {p : ℕ} [Fact p.Prime]
local notation "O" => integers ℂ_[p]

private lemma pmLog_image
    {R : Type} [CommRing R] {I : Ideal R} (d : DividedPowers I)
    (f : R →+* BD p) (k : ℕ) {x} (hx : x ∈ I) :
    f (pmLog d k x) = ∑ i ∈ Finset.range k,
      (-1) ^ i * f x ^ (i+1) / ((i:BD p)+1) := by
  rw [pmLog, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have h := congrArg f (d.factorial_mul_dpow_eq_pow (n:=i+1) hx)
  rw [_root_.map_mul, map_natCast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, map_pow] at h
  rw [_root_.map_mul, _root_.map_mul, map_pow, map_neg, _root_.map_one, map_natCast,
    ← h, eq_div_iff]
  · ring
  · exact_mod_cast Nat.succ_ne_zero i

/-- Fontaine's t has the defining logarithm series to every order. -/
theorem BD.t_log_series (e : Cyclo p O) (k : ℕ) :
    t e - ∑ i ∈ Finset.range k, (-1)^i *
      (inc p (BPos.of (Ainf.ε e 0)) - 1)^(i+1) / ((i:BD p)+1)
        ∈ fil p ((k:ℤ)+1) := by
  let x := PD.of ⊤ ⊤ (Ainf.ε e 0)
  let f : AC p O →+* BD p :=
    (BT.toBD p).toRingHom.comp BT.inc.toRingHom
  have fx : f (x-1) = inc p (BPos.of (Ainf.ε e 0)) - 1 := by
    simp [f,x,BT.inc_of,BT.toBD_def,BT.pos_of]
  have hx : x-1 ∈ PD.fil p O ⊤ ⊤ 1 := PD.ε_mem ..
  have ht : f (PD.log x) = t e := by
    unfold x
    rw [← PD.t_eq_log]
    change BT.toBD p (BT.inc _) = _
    rw [BT.inc_t, BT.toBD_t]
  rw [← ht, ← fx, ← pmLog_image (PD.dp ..) f k hx, ← map_sub,
    ← Int.natCast_succ]
  exact (BT.toBD_fil _ _).mpr ((BT.inc_fil _ _).mpr (PD.log_sub hx k))

/-- Acris as the universal p-adically complete PD envelope over
the canonical divided powers on (p), for Ainf → R/p.
See also `PD.θ₀_of`, `PD.θ₀_surj`, `PD.θ₀_zero` identifying the quotient by J. -/
theorem AC_universal {R : Type*} [CommRing R] [FontaineBase p R] :
    ∃ h : Whole (p : AC p R),
      (p : AC p R) ∈ PD.J p R ⊤ ⊤ ∧
      (∀ i, (PD.dpJ p R ⊤ ⊤).dpow i p = h.fromZp (DivSeq.Model.pDP p i)) ∧
      (∀ a : Ainf p R, Ainf.θ₀ a = 0 → PD.of ⊤ ⊤ a ∈ PD.J p R ⊤ ⊤) ∧
      ∀ {S : Type*} [CommRing S] (hs : Whole (p : S)) {I : Ideal S} (δ : DividedPowers I),
        (p : S) ∈ I →
        (∀ i, δ.dpow i p = hs.fromZp (DivSeq.Model.pDP p i)) →
        ∀ f : Ainf p R →+* S, (∀ a, Ainf.θ₀ a = 0 → f a ∈ I) →
          ∃! g : AC p R →+* S,
            (PD.dpJ p R ⊤ ⊤).IsDPMorphism δ g ∧ g.comp (PD.of ⊤ ⊤) = f := by
  have ht : (0 : ℕ∞) < ⊤ := by simp
  refine ⟨PD.whole .., PD.p_mem .., PD.dpJ_p p R _ _, fun a ha => ?_, ?_⟩
  · rwa [← PD.θ₀_zero ht ht, PD.θ₀_of]
  · intro S _ hs I δ hp hd f hf
    let e := FontaineBase.root p R
    have hξ : Ainf.θ₀ (Ainf.ξ e) = 0 := by rw [Ainf.θ₀_zero e]; exact ⟨1,by simp⟩
    obtain ⟨g,hg,h⟩ := PD.liftJ (L:=⊤) (N:=⊤) e δ hs hp hd (by simp) f (hf _ hξ) (by simp)
    refine ⟨g,⟨h,RingHom.ext hg⟩,fun g' h' => ?_⟩
    exact RingHom.ext (PD.ext_dpJ hs h'.1 h fun a => (DFunLike.congr_fun h'.2 a).trans (hg a).symm)

end Deep
end
end OAI.NumberTheory.Transcendence
