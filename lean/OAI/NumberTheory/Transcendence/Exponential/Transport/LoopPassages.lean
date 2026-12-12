module

public import OAI.NumberTheory.Transcendence.Curves.Paths.GalExists
public import OAI.NumberTheory.Transcendence.Curves.Paths.Sheets
public import OAI.NumberTheory.Transcendence.Curves.Taylor.Step
public import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopReady
import OAI.NumberTheory.Transcendence.Exponential.Transport.LoopDisk

/-!
# Étale passages and sheet labels

Construction of the comparison in a loop letter, via profinite paths.
Independence of choices, and action on concrete sheets.
* Existence: specialize both ends of a disk using the Tate algebra;
  apply the compactness/idempotent lemma for simultaneous specialization
  on étale algebras (`exists_diskPath`).
* Loop transfer `across` realizes passage on Magnus columns (`pass_across`).
  Here a special path w is the one used to define the passage as a matrix.
* `tag`: labels from a finite Magnus sheet. Label laws `tag_step` (left
  comparison) and `tag_pass` (right, after matching the sheets by disk path).
  The crucial compatibility is `match_write`.
* Independence: disk paths determined on sections converging in the disk;
  by the splitting theorem this includes all of the finite-level ℓ-power
  sheets at ℓ ≠ p. Hence `tt_etale`.
* We also collect lemmas on excitation and dressed action in Betti coordinates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Transport.Loop

open Curves Matrix

variable {K : IntermediateField ℚ ℂ} [NumberField K] {p : ℕ} [Fact p.Prime]
  {α : Type} [Finite α]

namespace Letter

variable (d : Letter K α) (ρ : qbar →+* ℂ_[p])

local notation "j" => ((inclQbar K) : K →+* qbar)
local notation "inc" => (algebraMap K ℂ)

section Construct
open PowerSeries

private abbrev D (p : ℕ) [Fact p.Prime] := Tate ℂ_[p] 1

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
private abbrev κ := (algebraMap ℂ_[p] (D p)).comp ρ
private abbrev ev₀ (p : ℕ) [Fact p.Prime] := Tate.eval (r := 1) (show ‖(0:ℂ_[p])‖ ≤ 1 by simp)
  (K := ℂ_[p])
private abbrev ev₁ (p : ℕ) [Fact p.Prime] := Tate.eval (r := 1) (norm_one (α := ℂ_[p])).le
  (K := ℂ_[p])

private lemma lift_sheet {B : FinEt K d.L.R} {u : B.Fiber d.x} {v : B.Fiber d.y}
    (h : d.OnSheet ρ B u v) :
    ∃ w : Sol ((κ ρ).comp j) B,
      Tate.forget (w (algebraMap d.L.R B d.z)) =
        rescale (ρ d.qb - ρ d.qa) (X + C (ρ d.qa)) ∧
      (∀ f, ∃ z : qbar, u f = z ∧ ev₀ p (w f) = ρ z) ∧
      (∀ f, ∃ z : qbar, v f = z ∧ ev₁ p (w f) = ρ z) := by
  obtain ⟨s,base,zeta,hu,hv⟩ := h
  let r := rescale (ρ d.qb - ρ d.qa)
  have hsum f : ∃ z : qbar, v f = z ∧ HasSum (fun i => coeff i (r (s f))) (ρ z) := by
    obtain ⟨_,he,hs⟩ := hv f
    exact ⟨_, he,hs.congr_fun (fun i => (coeff_rescale ..).trans (mul_comm ..))⟩
  let w : B →+* D p := (r.comp s).codRestrict (restrictedSubalgebra _ _) (fun f => by
    obtain ⟨_,_,hs⟩ := hsum f
    change IsRestricted 1 (r (s f))
    apply (PowerSeries.isRestricted_iff' 1 _).mpr
    simpa using hs.summable.tendsto_atTop_zero.norm)
  have e f : Tate.forget (w f) = r (s f) := rfl
  refine ⟨⟨w, ?_⟩, (e _).trans (congrArg r zeta), ?_, ?_⟩
  · intro z
    apply Tate.forget_injective
    rw [e, base]
    simp [κ,r]
    ext n
    cases n <;> simp [coeff_rescale,coeff_C]
  · intro f
    obtain ⟨_,he,hz⟩ := hu f
    refine ⟨_,he,(Tate.eval_zero_arg (w f)).trans ?_⟩
    rw [e]
    rw [← coeff_zero_eq_constantCoeff, coeff_rescale,pow_zero,one_mul,
      coeff_zero_eq_constantCoeff,hz]
  · intro f
    obtain ⟨_,he,hz⟩ := hsum f
    refine ⟨_,he,(Tate.hasSum_eval _ (w f)).unique ?_⟩
    simpa [e] using hz

lemma exists_diskPath [CurveComponents] : ∃ w, d.IsDiskPath ρ w := by
  by_cases h : ∃ B u v, d.OnSheet ρ B u v
  swap
  · exact ⟨.of (d.l.equiv.symm 1), fun _ _ _ e => False.elim (h ⟨_,_,_,e⟩)⟩
  obtain ⟨B,u,v,h⟩ := h
  obtain ⟨w,hw,hu,hv⟩ := d.lift_sheet ρ h
  let φ := w.restrict d.L.R
  obtain ⟨g,hg⟩ := ProPath.exists_of_specialization (x := d.x) (y := d.y)
    j (κ ρ) qbar.val.toRingHom ρ
    (ev₀ p).toRingHom (ev₁ p).toRingHom
    (by simp [κ]) (by simp [κ]) (fun _ => rfl)
    (by
      intro z hz
      rcases IsIdempotentElem.iff_eq_zero_or_one.mp (hz.map Tate.forget) with h|h
      · rw [show z = 0 from Tate.forget_injective (h.trans (map_zero _).symm)]
        simp
      · rw [show z = 1 from Tate.forget_injective (h.trans (map_one _).symm)]
        simp)
    φ.toRingHom φ.commutes
    (fun f => by
      obtain ⟨_,he,hz⟩ := hu (algebraMap d.L.R B f)
      exact ⟨_,(u.commutes f).symm.trans he,hz⟩)
    (fun f => by
      obtain ⟨_,he,hz⟩ := hv (algebraMap d.L.R B f)
      exact ⟨_,(v.commutes f).symm.trans he,hz⟩)
  refine ⟨g,fun B' u' v' h' => ?_⟩
  obtain ⟨w',hw',hu',hv'⟩ := d.lift_sheet ρ h'
  have e : w'.restrict d.L.R = φ :=
    d.L.sol_ext (Tate.forget_injective (hw'.trans hw.symm))
  exact hg B' ⟨w'.toRingHom,fun r => DFunLike.congr_fun e r⟩ u' v' hu' hv'

end Construct

/-! ## Algebraic and complex sheet labels -/

variable {d} (E : Cover d.L)

abbrev Endpt (d : Letter K α) := Sol (RingHom.id K) d.L.R
abbrev complex (s : d.Endpt) := s.extend inc
abbrev coord (s : d.Endpt) : qbar := j (s d.z)
abbrev Sheets (s : d.Endpt) := E.Fiber j (coord s)

lemma fix_q (δ : GK K) (t : K) : (δ : GQ) (j t) = j t :=
  mem_GK K |>.mp δ.property _ t.property

lemma emb_base (δ : GK K) : (rightEmb δ).comp j = inc :=
  RingHom.ext fun t => congrArg qbar.val (fix_q δ t)

lemma emb_coord (δ : GK K) (s : d.Endpt) : rightEmb δ (coord s) = complex s d.z :=
  DFunLike.congr_fun (emb_base δ) _

/-- Writing algebraic sheets as complex sheets at δ. -/
def write (δ : GK K) (s : d.Endpt) : Sheets E s ≃ E.asFinEt.Fiber (complex s) :=
  (E.mapFiberOf (rightEmb δ) (emb_base δ) (emb_coord δ s)).trans
    (E.fiberOfSol (complex s)).symm

lemma write_apply (δ : GK K) (s : d.Endpt) (u : Sheets E s) (f) :
    write E δ s u f = rightEmb δ (u.val f) :=
  E.mapFiberOf_apply _ (emb_base δ) (emb_coord δ s) u f

/-- Motion in the labeling δ is realized by g. -/
def Moves (δ : GK K) {s : d.Endpt} (g : ProPath (complex s) (complex s))
    (u v : Sheets E s) : Prop :=
  E.asFinEt.tr g (write E δ s u) = write E δ s v

lemma Moves.gal [ProGalois] {E : Cover d.L} {δ : GK K} {s : d.Endpt}
    {g : ProPath (complex s) (complex s)} {u v}
    (h : Moves E δ g u v) (σ : GK K) :
    Moves E (σ*δ) (ProPath.galK s s σ g) u v := by
  have conj (u) : Sol.Conj (liftGQ σ) (write E δ s u) (write E (σ*δ) s u) := by
    intro f
    rw [write_apply,write_apply]
    exact ((coe_galRes (liftGQ σ) ((δ:GQ) (u.val f))).symm.trans
      (by rw [galRes_liftGQ]; rfl))
  have hu := (ProPath.galK_rel s s σ g (galRes_liftGQ _)).tr E.asFinEt (conj u)
  rw [show _ = _ from h] at hu
  exact DFunLike.ext _ _ (fun f => (hu f).symm.trans (conj v f))

abbrev forgetLine (d : Letter K α) :
    C(Sol inc d.L.R, Curves.U (d.L.poles inc)) :=
  d.L.solEquiv inc

lemma moves_step (δ : GK K) (s : d.Endpt) (g : πpath (complex s) (complex s))
    (u : Sheets E s) :
    Moves E δ (.of g) u
      (Cover.stepPerm (E.isCoveringMap inc) (emb_base δ) (emb_coord δ s)
        (emb_coord δ s) (g.map d.forgetLine) u) := by
  apply (E.fiberOfSol (complex s)).injective
  rw [E.fiberOfSol_tr, ProPath.map_of, E.proMonodromy_of]
  simp only [write, Equiv.trans_apply, Equiv.apply_symm_apply, Cover.stepPerm]
  exact (Equiv.apply_symm_apply _ _).symm

lemma fin_coord (δ : GK K) (s : d.Endpt) :
    leftEmb ρ δ (coord s) = ρ (coord s) :=
  congrArg ρ (fix_q δ _)

lemma match_write (δ : GK K)
    (c : E.DiskConnected j (leftEmb ρ δ) d.qa d.qb)
    (u : Sheets E d.a) :
    d.OnSheet ρ E.asFinEt (write E δ d.a u) (write E δ d.b (c.equiv u)) := by
  let u₀ := E.pushFiber (leftEmb ρ δ) u
  let v := c.equiv u
  refine ⟨(E.taylor u₀.val).toRingHom, fun t =>
    ((E.taylor u₀.val).commutes t).trans
      (congrArg (fun z => PowerSeries.C (ρ z)) (fix_q δ _)), ?_, ?_, ?_⟩
  · change (E.taylor u₀.val) E.t = _
    rw [E.taylor_t,u₀.property,fin_coord,add_comm]
    rfl
  · intro f
    exact ⟨(δ:GQ) (u.val f),write_apply ..,E.constantCoeff_taylor u₀.val f⟩
  · intro f
    have e : ρ d.qb - ρ d.qa = leftEmb ρ δ d.qb - leftEmb ρ δ d.qa :=
      congrArg₂ _ (fin_coord ρ δ d.b).symm (fin_coord ρ δ d.a).symm
    rw [e]
    exact ⟨(δ:GQ) (v.val f),write_apply ..,c.isDiskEquiv u f⟩

def across [ProGalois] (w : ProPath d.x d.y) (δ σ : GK K)
    (g : ProPath d.x d.x) : ProPath d.y d.y :=
  ProPath.galK d.b d.b σ
    ((w.symm.trans (ProPath.galK d.a d.a δ g)).trans w)

lemma moves_across [ProGalois] {w : ProPath d.x d.y} (hw : d.IsDiskPath ρ w)
    (δ σ : GK K)
    (c : E.DiskConnected j (leftEmb ρ δ) d.qa d.qb)
    (g : ProPath d.x d.x)
    (u v : Sheets E d.a)
    (h : Moves E 1 (s := d.a) g u v) :
    Moves E (σ*δ) (s := d.b) (across w δ σ g) (c.equiv u) (c.equiv v) := by
  have hδ := h.gal δ
  rw [mul_one] at hδ
  apply Moves.gal
  have e (u) := hw _ _ _ (match_write ρ E δ c u)
  unfold Moves at *
  rw [FinEt.tr_trans, FinEt.tr_trans, ← e, FinEt.tr_symm, Equiv.symm_apply_apply,hδ,e]

lemma across_trans [ProGalois] (w : ProPath d.x d.y) (δ σ : GK K)
    (g h : ProPath d.x d.x) :
    across w δ σ (g.trans h) = (across w δ σ g).trans (across w δ σ h) := by
  unfold across
  rw [ProPath.galK_trans d.a d.a d.a, ← ProPath.galK_trans d.b]
  simp [ProPath.trans_assoc]

lemma across_refl [ProGalois] (w : ProPath d.x d.y) (δ σ : GK K) :
    across w δ σ (.refl _) = .refl _ := by
  have e := congrArg (fun z => z.trans (across w δ σ (.refl _)).symm)
    (across_trans w δ σ (.refl _) (.refl _))
  simpa using e.symm

variable [DecidableEq α]

lemma adjoint_mul {R : Type} [CommRing R] {n}
    (u : (TWords R α n)ˣ) (m) :
    (adjoint u).val *ᵥ m.coeff = (u.val * m * (u⁻¹).val).coeff := by
  exact Series.toMatrix_mulVec ((Units.mulLeftLinearEquiv R _ u).trans
    (Units.mulRightLinearEquiv R (u⁻¹))).toLinearMap m

omit [NumberField K] in
lemma etale_mul (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [TotallyDisconnectedSpace R]
    (n : ℕ) (w : ProPath d.x d.y) (g : ProPath d.x d.x) :
    (d.etale R n w).val *ᵥ (d.l.proBetti R n g).coeff =
      (d.r.proBetti R n ((w.symm.trans g).trans w)).coeff := by
  rw [etale,Units.val_mul,← mulVec_mulVec,PathBasis.transportGL_mulVec_proBetti,
    ProPath.of_refl,ProPath.trans_refl,adjoint_mul,PathBasis.proBetti_trans,
    PathBasis.proBetti_trans, ← mul_assoc]
  let u := (d.r.isUnit_proBetti (R := R) (n := n) w).unit
  have e : d.r.proBetti R n w.symm = (u⁻¹).val := by
    have : u.val * d.r.proBetti R n w.symm = 1 := by
      change d.r.proBetti R n w * _ = _
      rw [← PathBasis.proBetti_trans]
      simp
    rw [← u.inv_mul_cancel_left (d.r.proBetti R n w.symm), this,mul_one]
  rw [e]
  rfl

section
variable [CurveComponents]

omit [DecidableEq α] in
def chosen (d : Letter K α) (ρ : qbar →+* ℂ_[p]) : ProPath d.x d.y :=
  (d.exists_diskPath ρ).choose

omit [DecidableEq α] in
lemma chosen_disk : d.IsDiskPath ρ (d.chosen ρ) :=
  (d.exists_diskPath ρ).choose_spec

variable (n : ℕ) (ℓ : Nat.Primes)

lemma tt_chosen :
    (d.pair ρ n).tt ℓ = d.etale ℤ_[ℓ.val] n (d.chosen ρ) := by
  unfold pair
  dsimp
  rw [dite_eq_left (d.exists_diskPath ρ)]
  rfl

variable [ProGalois] (δ σ : GK K)

lemma pass_across (g : ProPath d.x d.x) :
    ((d.pair ρ n).pass ℓ δ σ).val *ᵥ (d.l.proBetti ℤ_[ℓ.val] n g).coeff =
      (d.r.proBetti ℤ_[ℓ.val] n (across (d.chosen ρ) δ σ g)).coeff := by
  rw [Pair.pass, mul_assoc, Units.val_mul, Units.val_mul, ← mulVec_mulVec,
    ← mulVec_mulVec, tt_chosen]
  have e : ((d.pair ρ n).left.galProj ℓ δ).val *ᵥ (d.l.proBetti ℤ_[ℓ.val] n g).coeff =
      (d.l.proBetti ℤ_[ℓ.val] n (ProPath.galK d.a d.a δ g)).coeff :=
    d.l.map_gal_proBetti n d.a d.a (ZHat.continuous_proj ℓ) δ g
  rw [e,etale_mul]
  exact d.r.map_gal_proBetti n d.b d.b (ZHat.continuous_proj ℓ) _ _

variable (k : ℕ)
local notation "R" => ZMod (ℓ.val^k)

omit [NumberField K] [DecidableEq α] [CurveComponents] [ProGalois] in
lemma red_beta (b : PathBasis (Sol inc d.L.R) α) {x y} (g : ProPath x y) :
    (b.proBetti R n g).coeff = PadicInt.toZModPow k ∘ (b.proBetti ℤ_[ℓ.val] n g).coeff := by
  rw [← b.map_proBetti (ZHat.continuous_mod _), ← b.map_proBetti (ZHat.continuous_proj ℓ)]
  ext
  exact ZHat.mod_prime_pow ..

lemma passMod_across (g : ProPath d.x d.x) :
    ((d.pair ρ n).passMod ℓ k δ σ).val *ᵥ (d.l.proBetti R n g).coeff =
      (d.r.proBetti R n (across (d.chosen ρ) δ σ g)).coeff := by
  rw [red_beta,red_beta,← pass_across ρ n ℓ]
  exact funext fun _ => (RingHom.map_mulVec ..).symm

open Series

lemma conjugate (g : ProPath d.x d.x) :
    (d.pair ρ n).passMod ℓ k δ σ * labelGL (d.l.proLabel R n g) =
      labelGL (d.r.proLabel R n (across (d.chosen ρ) δ σ g)) * (d.pair ρ n).passMod ℓ k δ σ := by
  apply d.l.gl_ext_pro d.x d.x
  intro q
  rw [Units.val_mul,Units.val_mul, ← mulVec_mulVec, ← mulVec_mulVec, passMod_across,
    labelGL_val,labelGL_val,leftMatrix_mulVec,leftMatrix_mulVec]
  change _ *ᵥ (d.l.proBetti R n g * _).coeff =
    (d.r.proBetti R n (across _ _ _ _) * _).coeff
  rw [← PathBasis.proBetti_trans, passMod_across, across_trans,
    PathBasis.proBetti_trans]

end

/-! ## Label laws -/

open Series

section
variable {X : Type} [TopologicalSpace X] (b : PathBasis X α)

def action (n : ℕ) {x : X} (g : πpath x x) : GL (Word α n) ℤ :=
  b.transportGL ℤ n b x g

lemma finite_action (n m : ℕ) [NeZero m] {x : X} (g : πpath x x) :
    igl (ZMod m) (action b n g) = labelGL (b.proLabel (ZMod m) n (.of g)) := by
  rw [action,igl,PathBasis.map_transportGL,PathBasis.transportGL_same_eq]
  congr 1
  exact Subtype.ext (b.proBetti_of g).symm

end

section
variable {n : ℕ} {ℓ : Nat.Primes} {k : ℕ}
  (S : d.L.PathSheet d.a α n (ℓ.val^k))
local notation "Rk" => ZMod (ℓ.val^k)

def tag (u : Sheets S.E d.a) : GL (Word α n) Rk :=
  labelGL (S.label d.l d.x (write S.E 1 d.a u))

lemma tag_moves {u v} {g : ProPath d.x d.x}
    (h : Moves S.E 1 (s := d.a) g u v) :
    tag S v = labelGL (d.l.proLabel Rk n g) * tag S u := by
  unfold Moves at h
  rw [tag,← h,S.label_tr,map_mul,tag]

lemma tag_step (g : πpath d.x d.x) (u : Sheets S.E d.a) :
    tag S (Cover.stepPerm (S.E.isCoveringMap inc) (emb_base 1) (emb_coord 1 d.a)
      (emb_coord 1 d.a) (g.map d.forgetLine) u) =
    igl _ (action d.l n g) * tag S u := by
  rw [finite_action]
  exact tag_moves S (moves_step ..)

lemma tag_pass [CurveComponents] [ProGalois] (δ σ : GK K)
    (c : S.E.DiskConnected j (leftEmb ρ δ) d.qa d.qb)
    (u v : Sheets S.E d.a) (h : πpath d.y d.y)
    (step : Cover.stepPerm (S.E.isCoveringMap inc) (emb_base (σ*δ))
      (emb_coord (σ*δ) d.b) (emb_coord (σ*δ) d.b) (h.map d.forgetLine) (c.equiv u) =
        c.equiv v) :
    (d.pair ρ n).passMod ℓ k δ σ * tag S v =
      igl _ (action d.r n h) * ((d.pair ρ n).passMod ℓ k δ σ * tag S u) := by
  obtain ⟨g,hg⟩ : ∃ g, Moves S.E 1 (s := d.a) g u v := S.exists_tr d.l _ _
  have h₁ := moves_across ρ S.E (chosen_disk ρ) δ σ c g u v hg
  have h₂ := moves_step S.E (σ*δ) d.b h (c.equiv u)
  rw [step] at h₂
  have e : d.r.proLabel Rk n (across (d.chosen ρ) δ σ g) = d.r.proLabel Rk n (.of h) :=
    Subtype.ext ((S.tr_eq_tr_iff d.r _ _ _).mp (Eq.trans h₁ (Eq.symm h₂)))
  rw [tag_moves S hg, ← mul_assoc,conjugate,mul_assoc,e,finite_action]

omit [NumberField K] in
lemma deg_size :
    S.E.deg ≤ (ℓ.val^k) ^ Nat.card (Word α n) :=
  Nat.le_of_dvd (pow_pos (pow_pos ℓ.property.pos _) _) (S.deg_dvd d.l)

lemma deg_pos : 0 < S.E.deg := by
  have h := (S.regular j).2
  rw [Cover.deg_map] at h
  exact Nat.pos_of_ne_zero h

omit [NumberField K] in
lemma deg_unit (h : ℓ.val ≠ p) :
    ‖(S.E.deg : ℂ_[p])‖ = 1 := by
  rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap',Padic.norm_natCast_eq_one_iff]
  have hp : p.Coprime ℓ.val :=
    (Nat.coprime_primes Fact.out ℓ.property).mpr (Ne.symm h)
  exact ((hp.pow_right _).pow_right _).of_dvd_right (S.deg_dvd d.l)

variable [Cover.DiskKit]

lemma disk_connect (h : ℓ.val ≠ p) {x y}
    (hc : ‖ρ y - ρ x‖ < 1)
    (hd : ∀ z, ‖z - ρ x‖ < 1 → d.L.d.eval₂ (ρ.comp j) z ≠ 0) :
    S.E.DiskConnected j ρ x y :=
  Cover.DiskKit.connected (S.regular j).1 (S.regular j)
    (by rw [Cover.deg_map]; exact deg_unit S h) hc hd

end

omit [DecidableEq α] in
lemma regular {x : ℂ_[p]} (hx : Safe (ρ ∘ d.qc) x) :
    d.L.d.eval₂ (ρ.comp j) x ≠ 0 :=
  ((poleLine_eval ..).mpr (fun i => (sub_ne_zero.mpr (hx.ne i)).isUnit)).ne_zero

variable [Cover.DiskKit] {ρ : qbar →+* ℂ_[p]} (hd : d.Admissible ρ)
  (n : ℕ) (ℓ : Nat.Primes) (hℓ : ℓ.val ≠ p)
include hd hℓ

lemma every_match (k : ℕ) (S : d.L.PathSheet d.a α n (ℓ.val^k))
    (u : S.E.asFinEt.Fiber d.x) :
    ∃ v, d.OnSheet ρ S.E.asFinEt u v := by
  obtain ⟨u,rfl⟩ := (write S.E 1 d.a).surjective u
  have c := disk_connect ρ S hℓ hd.2.2
    (fun _ h => regular ρ (hd.2.1.shift h))
  exact ⟨_,match_write ρ S.E 1 c u⟩

variable [Line.PathSheets]

lemma disk_sheets (k : ℕ) :
    ∃ B : FinEt K d.L.R,
      (∃ u, ∀ g : ProPath d.x d.x,
        B.tr g u = u ↔ d.l.proBetti (ZMod (ℓ.val^k)) n g = 1) ∧
      ∀ u : B.Fiber d.x, ∃ v, d.OnSheet ρ B u v := by
  obtain ⟨S⟩ := Line.PathSheets.nonempty d.l d.a n (ℓ.val^k)
  exact ⟨S.E.asFinEt,⟨(S.label d.l d.x).symm 1,fun _ => S.tr_eq_self_iff d.l _ _⟩,
    every_match hd n ℓ hℓ k S⟩

lemma disk_beta (b : PathBasis (Sol inc d.L.R) α)
    {u v} (hu : d.IsDiskPath ρ u) (hv : d.IsDiskPath ρ v) :
    b.proBetti ℤ_[ℓ.val] n u = b.proBetti ℤ_[ℓ.val] n v := by
  apply Series.coeff_injective
  funext i
  apply PadicInt.ext_of_toZModPow.mp
  intro k
  obtain ⟨S⟩ := Line.PathSheets.nonempty d.l d.a n (ℓ.val^k)
  obtain ⟨_,m⟩ := every_match hd n ℓ hℓ k S ((S.label b d.x).symm 1)
  have e := (S.tr_eq_tr_iff b ..).mp ((hu _ _ _ m).trans (hv _ _ _ m).symm)
  have e' := congrArg Series.coeff e
  rw [red_beta,red_beta] at e'
  exact congrFun e' i

lemma tt_etale [CurveComponents] {w} (hw : d.IsDiskPath ρ w) :
    (d.pair ρ n).tt ℓ = d.etale ℤ_[ℓ.val] n w := by
  rw [tt_chosen, etale, etale]
  have e : (d.r.isUnit_proBetti (R := ℤ_[ℓ.val]) (n := n) (d.chosen ρ)).unit =
      (d.r.isUnit_proBetti w).unit :=
    Units.ext (disk_beta hd n ℓ hℓ d.r (chosen_disk ρ) hw)
  rw [e]

end Letter

private lemma finite_disk (d : Letter K α) (ρ : qbar →+* ℂ_[p]) (hd : d.Admissible ρ)
    (n : ℕ) (l : List α) : IsAlgebraic ℚ_[p] ((d.U ρ n).val l) := by
  let f := ρ.comp (inclQbar K).toRingHom
  let b := Module.finBasis ℚ K
  let M := Submodule.span ℚ_[p] (Set.range (f ∘ b))
  have : Module.Finite ℚ_[p] M :=
    Module.Finite.span_of_finite _ (Set.finite_range _)
  have hm x : f x ∈ M := by
    rw [← b.sum_repr x,map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Algebra.smul_def,map_mul]
    have hh (q : ℚ) : f (algebraMap ℚ K q) = algebraMap ℚ_[p] _ q := by simp
    rw [hh, ← Algebra.smul_def]
    exact M.smul_mem _ (Submodule.subset_span ⟨i,rfl⟩)
  have h : (d.U ρ n).val l ∈ M :=
    disk_mem n hd.2.1 hd.2.2 f (M.closed_of_finiteDimensional) hm
      (fun i => ⟨d.c i,rfl⟩) ⟨_,rfl⟩ ⟨_,rfl⟩ _
  suffices M ≤ (algebraicClosure ℚ_[p] ℂ_[p]).toSubmodule from mem_algebraicClosure_iff.mp (this h)
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  apply mem_algebraicClosure_iff.mpr
  change IsAlgebraic ℚ_[p] (f (b i))
  apply IsIntegral.isAlgebraic
  exact ((Algebra.IsIntegral.isIntegral (R := ℚ) (b i)).map f.toRatAlgHom).tower_top

theorem Facts.assemblyStep [CurveTopo] [FreeLine] [Curves.Perfect] [CurveComponents]
    [ProGalois] [Line.PathSheets] [Cover.DiskKit] : Facts := by
  intro K _ α _ _
  constructor
  · intro c
    exact ⟨poleDlog_basis _ (algebraMap K ℂ), (poleLine_normal c _).nonempty⟩
  intro p _ ρ d hd n
  have both (s : d.Endpt) (b : PathBasis _ α) :
      Verifies d.c (Letter.complex s) b n ⟨b.compGL _ n _ _, b.gal n s s⟩ :=
    ⟨fun g => b.compGL_betti (poleDlog_basis d.c (algebraMap K ℂ)) n g,
      fun τ _ e g => ⟨_,ProPath.galK_rel s s τ g e,b.gal_proBetti n s s τ g⟩⟩
  refine ⟨both _ _,both _ _,hasSum_disk n hd.2.1 hd.2.2,
    finite_disk _ _ hd _,d.exists_diskPath ρ,?_,fun ℓ h k => Letter.disk_sheets hd n ℓ h k⟩
  intro ℓ h w hw g
  rw [Letter.tt_etale hd n ℓ h hw]
  exact Letter.etale_mul _ n w g

namespace Letter

/-! ## The excitation seed -/

open Series
variable [DecidableEq α]

def seed (α : Type) (n : ℕ) : Word α n → ℤ :=
  (1 : TWords ℤ α n).coeff

section
variable {X : Type} [TopologicalSpace X] (b : PathBasis X α) (n : ℕ)

lemma action_seed {x : X} (g : πpath x x) :
    (action b n g).val *ᵥ seed α n = (b.betti ℤ n g).coeff := by
  rw [seed, action, PathBasis.transportGL_same_eq,labelGL_val,leftMatrix_mulVec,mul_one]
  rfl

lemma action_symm {x : X} (g : πpath x x) :
    action b n g.symm = (action b n g)⁻¹ := by
  simp [action,eq_inv_iff_mul_eq_one,PathBasis.transportGL_mul]

lemma span_seed (x : X) :
    Submodule.span ℤ (Set.range (fun g : πpath x x =>
      (action b n g).val *ᵥ seed α n)) = ⊤ := by
  simp_rw [action_seed]
  exact PathBasis.span_betti_coeff ..

omit [DecidableEq α] [Finite α] in
lemma ivec_seed (R : Type) [CommRing R] :
    ivec R (seed α n) = (1 : TWords R α n).coeff := by
  rw [← map_one (Series.map (Int.castRingHom R))]
  ext
  simp [ivec,seed]

end

variable [CurveTopo] [FreeLine] [Curves.Perfect]

omit [NumberField K] in
lemma dress_action (c : α ↪ K) (b : PathBasis (Sol (algebraMap K ℂ) (poleLine c).R) α)
    (n : ℕ) {x} (g : πpath x x) :
    (dress (b.compGL (poleDlog c) n x x) (action b n g)).val =
      leftMatrix (regularHolonomy (poleDlog c) (.fin n) g) := by
  let P := b.compGL (poleDlog c) n x x
  change (P * GeneralLinearGroup.map _ (action b n g) * P⁻¹).val = _
  rw [action, PathBasis.map_transportGL, Units.val_mul,Units.val_mul,
    b.compGL_transport b (poleDlog_basis c (algebraMap K ℂ)), mul_assoc, Units.mul_inv,mul_one]

omit [NumberField K] in
lemma comparison_seed (c : α ↪ K)
    (b : PathBasis (Sol (algebraMap K ℂ) (poleLine c).R) α)
    (n : ℕ) (x) :
    (b.compGL (poleDlog c) n x x).val *ᵥ ivec ℂ (seed α n) = ivec ℂ (seed α n) := by
  rw [ivec_seed]
  have : IsAnalyticCurve (Sol _ _) := analyticCurve (A := (poleLine c).R) (ι := algebraMap K ℂ)
  have h := b.compGL_betti (poleDlog_basis c (algebraMap K ℂ)) n (.refl x)
  rw [regularHolonomy,holonomy_refl,b.betti_refl] at h
  exact h

lemma fixed_seed [ProGalois] [CurveComponents] (d : Letter K α) (ρ : qbar →+* ℂ_[p])
    (n : ℕ) (ℓ : Nat.Primes) :
    Fixed (d.pair ρ n) ℓ (seed α n) where
  left := comparison_seed ..
  right := comparison_seed ..
  tr := by
    rw [ivec_seed]
    change (adjoint _).val *ᵥ _ = _
    rw [adjoint_mul,mul_one,Units.mul_inv]
  pass δ σ := by
    rw [ivec_seed]
    simpa [across_refl] using pass_across ρ n ℓ δ σ (.refl d.x)

end Letter

end OAI.NumberTheory.Transcendence.Exponential.Transport.Loop
