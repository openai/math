module

public import OAI.NumberTheory.Transcendence.Deep.Tray.GrFinite
public import OAI.NumberTheory.Transcendence.Deep.Tray.Compare
import OAI.NumberTheory.Transcendence.Deep.Explicit.Recognition
import OAI.NumberTheory.Transcendence.Deep.Tray.UnitsLog
import OAI.NumberTheory.Transcendence.Deep.Tray.UTrunc
import OAI.NumberTheory.Transcendence.Geo.Log.Kaehler
import OAI.NumberTheory.Transcendence.Geo.QC.HFinite
import OAI.NumberTheory.Transcendence.Deep.Tray.Induce
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Finiteness of associated graded: proof

Consider the universal tray for finite-type input with trivial log,
over a discrete noetherian base. Though it can have very large terms, its
associated graded cohomology (each weight and degree)
is finite over the input ring.

* In weight i we can assume length i+1.
* In degree zero we can find a finite-type PD subring surjecting onto
  the residue ring. Key point: adjoining all divided powers of an ideal
  only requires those of the generators.
* This gives a finite smaller tray of explicit PD differential forms,
  mapping into the universal one and inducing iso on residues.
* After truncating those forms (which does not change gr in weight i),
  universality gives a reverse map, whose composite back at the
  universal tray is a filtered quasi-isomorphism by Poincaré.
  So gr cohomology of the smaller tray surjects onto ours.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray.U.GrFinite

open Function
universe b u v

/-! ## Finite-type PD subrings -/

namespace FG

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]

lemma lift_set {S : Type*} [CommRing S] [Algebra R S] [Algebra.FiniteType R S]
    (ρ : A →ₐ[R] S) (hρ : Surjective ρ) :
    ∃ s : Set A, s.Finite ∧ (Algebra.adjoin R s).map ρ = ⊤ := by
  choose f hf using hρ
  obtain ⟨s, hs, e⟩ := Subalgebra.fg_def.mp (Algebra.FiniteType.out (R := R) (A := S))
  refine ⟨f '' s, hs.image f, top_unique ?_⟩
  rw [← e, Algebra.adjoin_le_iff]
  exact fun x hx => ⟨_, Algebra.subset_adjoin ⟨x, hx, rfl⟩, hf x⟩

variable {I : Ideal A}

def Good (p : DividedPowers I) (D : Subalgebra R A) (x : A) : Prop :=
  x ∈ I ∧ ∀ n, p n x ∈ D

namespace Good
variable {p : DividedPowers I} {D : Subalgebra R A} {x y : A}

lemma zero : Good p D 0 := by
  refine ⟨zero_mem I, fun n => ?_⟩
  by_cases h : n = 0
  · rw [h, p.dpow_zero (zero_mem _)]; exact one_mem _
  · rw [p.dpow_eval_zero h]; exact zero_mem _

lemma add (hx : Good p D x) (hy : Good p D y) : Good p D (x + y) := by
  refine ⟨add_mem hx.1 hy.1, fun n => ?_⟩
  rw [p.dpow_add hx.1 hy.1]
  exact sum_mem fun _ _ => mul_mem (hx.2 _) (hy.2 _)

lemma mul (hx : Good p D x) (hy : y ∈ D) : Good p D (y * x) := by
  refine ⟨I.mul_mem_left _ hx.1, fun n => ?_⟩
  rw [p.dpow_mul hx.1]
  exact mul_mem (pow_mem hy n) (hx.2 n)

lemma gamma (hx : Good p D x) {n : ℕ} (h : n ≠ 0) : Good p D (p n x) := by
  refine ⟨p.dpow_mem h hx.1, fun k => ?_⟩
  rw [p.dpow_comp h hx.1]
  exact mul_mem (D.natCast_mem _) (hx.2 _)

end Good

/-- Adjoin divided powers of t, finite generators of the ideal of C.
This gives D, still of finite type. Elements "good" for D are those in
the PD ideal with all divided powers in D. These include t and thus
all members of C in the PD ideal. D = C + good by induction; thus
every member of D in the PD ideal is good too. -/
lemma extend [IsNoetherianRing R] (p : DividedPowers I) (L : ℕ)
    (h : ∀ n, L ≤ n → ∀ x ∈ I, p n x = 0)
    (s : Set A) (hs : s.Finite) :
    ∃ D : Subalgebra R A, Algebra.adjoin R s ≤ D ∧ D.FG ∧
      ∀ x ∈ I, x ∈ D → ∀ n, p n x ∈ D := by
  let C := Algebra.adjoin R s
  have : Algebra.FiniteType R C := C.fg_iff_finiteType.mp (Subalgebra.fg_def.mpr ⟨s, hs, rfl⟩)
  have := Algebra.FiniteType.isNoetherianRing R C
  obtain ⟨t, ht, e⟩ := Submodule.fg_def.mp (IsNoetherian.noetherian (I.comap C.val))
  let w := Set.image2 (fun n (x : C) => p n x) (Set.Ioo 0 L) t
  let D := Algebra.adjoin R (s ∪ w)
  have le : C ≤ D := Algebra.adjoin_mono Set.subset_union_left
  refine ⟨D, le, Subalgebra.fg_def.mpr
    ⟨_, hs.union ((Set.finite_Ioo _ _).image2 _ ht), rfl⟩, ?_⟩
  have gen (x : C) (hx : x ∈ t) : Good p D x := by
    have hxI : x ∈ I.comap C.val := e ▸ Submodule.subset_span hx
    refine ⟨hxI, fun n => ?_⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [p.dpow_zero (show (x : A) ∈ I from hxI)]; exact one_mem _
    rcases lt_or_ge n L with hl | hl
    · exact Algebra.subset_adjoin (Or.inr ⟨n, ⟨hn, hl⟩, x, hx, rfl⟩)
    · rw [h n hl x hxI]; exact zero_mem _
  have base (x : C) (hx : x ∈ I.comap C.val) : Good p D x := by
    rw [← e] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact gen x hx
    | zero => exact Good.zero
    | add _ _ _ _ a b => exact a.add b
    | smul c _ _ a => exact a.mul (le c.property)
  have dec (x : A) (hx : x ∈ D) : ∃ y ∈ C, Good p D (x - y) := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨n, hn, x, hx, rfl⟩
      · exact ⟨x, Algebra.subset_adjoin hx, sub_self x ▸ Good.zero⟩
      · exact ⟨0, zero_mem _, by rw [sub_zero]; exact (gen x hx).gamma hn.1.ne'⟩
    | algebraMap r => exact ⟨_, C.algebraMap_mem r, by rw [sub_self]; exact Good.zero⟩
    | add x y _ _ a b =>
      obtain ⟨u, hu, c⟩ := a
      obtain ⟨v, hv, d⟩ := b
      exact ⟨_, add_mem hu hv, by rw [add_sub_add_comm]; exact c.add d⟩
    | mul x y hx _ a b =>
      obtain ⟨u, hu, c⟩ := a
      obtain ⟨v, hv, d⟩ := b
      exact ⟨_, mul_mem hu hv, by
        rw [show x * y - u * v = x * (y - v) + v * (x - u) by ring]
        exact (d.mul hx).add (c.mul (le hv))⟩
  intro x hx dx
  obtain ⟨y, hy, g⟩ := dec x dx
  exact sub_add_cancel x y ▸ (g.add (base ⟨y, hy⟩ (by simpa using sub_mem hx g.1))).2

end FG

variable {B : Tray} {T : Tray.{u}}

lemma envelope (b : B.Hom T) [IsNoetherianRing B.deg0]
    (L : ℕ) (ha : T.At L)
    (hft : (T.red0.comp b.f0).FiniteType) (hu : ∀ m, IsUnit (T.log.α m)) :
    ∃ (A : PLRing.{u, u}) (p : PDArrow B.src A) (j : A.Hom T.src),
      p.base = B.toPDFil ∧ j.comp p.f = b.src ∧
      p.f.ring.FiniteType ∧ (∀ m, IsUnit (A.α m)) ∧
      p.pd.IsDPMorphism T.pd j.ring ∧
      p.J = T.J.comap j.ring ∧ Surjective (T.red0.comp j.ring) := by
  let := b.f0.toAlgebra
  let := (T.red0.comp b.f0).toAlgebra
  have : Algebra.FiniteType B.deg0 T.res.A := hft
  let ρ : T.deg0 →ₐ[B.deg0] T.res.A := { T.red0 with commutes' := fun _ => rfl }
  obtain ⟨s, hs, hsρ⟩ := FG.lift_set ρ T.red_ring_surjective
  obtain ⟨D, hsD, hD, closed⟩ := FG.extend (R := B.deg0) T.pd L
    (fun n hn _ => ha.dpow_zero (by exact_mod_cast hn)) s hs
  let A := (Prelog.units D).bundle
  let j : A.Hom T.src := (Prelog.unitsHom T.isLog D.val.toRingHom).bundle
  let q := T.red0.comp j.ring
  have surj : Surjective q := by
    intro z
    obtain ⟨x, hx, e⟩ : z ∈ (Algebra.adjoin B.deg0 s).map ρ := hsρ.symm ▸ trivial
    exact ⟨⟨x, hsD hx⟩, e⟩
  let I := T.J.comap j.ring
  have hI : JointDP I (fun _ : Unit => T.pd) (fun _ => j.ring) := {
    inj e := Subtype.ext (e ())
    mem := ⟨fun hx _ => hx, fun h => h ()⟩
    dp n {x} hx := ⟨⟨_, closed _ hx x.property n⟩, fun _ => rfl⟩ }
  have inj : Injective j.ring := Subtype.val_injective
  have ok {x} (hx : x ∈ I) : IsUnit (1 + x) :=
    ((IsNilpotent.map_iff inj).mp ((T.safe_coe L).nil ha hx)).isUnit_one_add
  have loc (x) (hx : IsUnit (j.ring x)) : IsUnit x := by
    obtain ⟨z, hz⟩ := (show IsUnit (q x) from hx.map T.red0).exists_right_inv
    obtain ⟨y, rfl⟩ := surj z
    have h : x * y - 1 ∈ I :=
      T.red_zero.mp (show q _ = 0 by rw [map_sub, map_mul, map_one, hz, sub_self])
    exact isUnit_of_mul_isUnit_left (show IsUnit (x * y) by simpa using ok h)
  let g : B.src.A →+* A.A := algebraMap B.deg0 D
  have units (m) : IsUnit (g (B.src.α m)) := loc _ ((b.comm m) ▸ hu (b.map m))
  let f : B.src.Hom A :=
    ⟨g, .ofInj (fun m => (units m).unit) (fun _ => rfl) Units.val_injective⟩
  have e : j.comp f = b.src :=
    PLRing.Hom.ext rfl (MonoidHom.ext fun m => T.isLog.inj (hu _)
      (((j.comp f).comm m).trans (b.src.comm m).symm))
  have hJ {x} (hx : x ∈ B.J) : f.ring x ∈ I := b.map_F hx
  refine ⟨A, {
    base := B.toPDFil
    f := f
    J := I
    pd := hI.dividedPowers
    compat := {
      ideal_comp := Ideal.map_le_iff_le_comap.mpr fun _ => hJ
      dpow_comp := by
        intro n x hx
        apply inj
        rw [hI.map () n (hJ hx)]
        exact (b.map_dpow n hx).symm
    }
    unitOK := fun _ => ok
    isLog := Prelog.units_isLog D
    cancel := inferInstanceAs (IsCancelMul (Units D))
  }, j, rfl, e, RingHom.finiteType_algebraMap.mpr (D.fg_iff_finiteType.mp hD),
    fun m => Units.isUnit _, ⟨Ideal.map_le_iff_le_comap.mpr le_rfl, ?_⟩, rfl, surj⟩
  intro n x hx
  exact (hI.map () n hx).symm

/-! ## Finite trays -/

structure Fin (T : Tray) : Prop where
  noeth : IsNoetherianRing T.deg0
  piece (n : ℤ) : Module.Finite T.deg0 (T.Piece n)

lemma forms_fin {R : PLRing} [IsNoetherianRing R.A] {A : PLRing.{u, u}} (p : PDArrow R A)
    (h : p.f.ring.FiniteType) (hu : ∀ m, IsUnit (A.α m)) : Fin p.forms := by
  let := p.f.ring.toAlgebra
  have : Algebra.FiniteType R.A A.A := h
  have := Algebra.FiniteType.isNoetherianRing R.A A.A
  have : Module.Finite A.A p.D.Omega := by
    obtain ⟨l, hl⟩ := Diff.exists_ofKaehler (A := R.A) (E := p.D) (Diff.PD.dx _ _)
    refine .of_surjective l fun x => ?_
    have dx (a) : p.D.dx a ∈ l.range := ⟨_, hl a⟩
    change x ∈ l.range
    refine Diff.omega_induction x dx (fun m => ?_) (fun _ _ => add_mem)
      (fun a _ => l.range.smul_mem a)
    obtain ⟨b, hb⟩ := (hu m).exists_left_inv
    rw [← one_smul A.A (p.D.dlog m), ← hb, mul_smul, ← Diff.dx_α]
    exact l.range.smul_mem _ (dx _)
  refine ⟨isNoetherianRing_of_surjective _ _ p.coeff.ring
    p.coeff_iso.ring_bijective.surjective, fun n => ?_⟩
  have : Module.Finite A.A (p.D.cdga.Piece n) := by
    rcases lt_or_ge n 0 with hn | hn
    · have : Subsingleton (p.D.cdga.Piece n) := p.forms.isGE_zero p.forms.nonneg n hn
      infer_instance
    rw [← Int.toNat_of_nonneg hn]
    exact .equiv (GA.Exterior.power A.A p.D.Omega n.toNat)
  have : IsScalarTower A.A p.D.cdga.deg0 (p.D.cdga.Piece n) :=
    .of_algebraMap_smul (fun r x => p.D.base_smul_piece r x)
  exact .of_restrictScalars_finite A.A p.D.cdga.deg0 (p.D.cdga.Piece n)

lemma Fin.gr_finite {R : Type*} [CommRing R] (h : Fin T)
    (g : R →+* T.res.A) (hg : Bijective g) (i : ℕ) (n : ℤ) :
    letI := T.grScalar i g
    Module.Finite R ((T.gr i).H n) := by
  let := T.grScalar i g
  have := h.noeth
  have := h.piece n
  let e := RingEquiv.ofBijective g hg
  let σ := e.symm.toRingHom.comp T.red0
  have hs : Surjective σ := e.symm.surjective.comp T.red_ring_surjective
  have := isNoetherianRing_of_surjective _ _ σ hs
  have : RingHomSurjective σ := ⟨hs⟩
  let l : ((T.F i).piece n) →ₛₗ[σ] (T.gr i).E n := {
    (T.toGr i).f n with
    map_smul' a x := by
      apply T.grVal_injective
      have ha : T.red0 a = g (σ a) := (e.apply_symm_apply _).symm
      rw [T.grVal_smul ha]
      exact (T.toCut i.succ).map_smul a (T.filVal x) }
  exact Cx.finite_H_of_finite_term (.of_surjective l (T.toGr_surjective i n))

lemma model [IsNoetherianRing B.deg0] (hb : B.PureZero)
    (b : B.Hom T) (L : ℕ) (ha : T.At L)
    (hft : (T.red0.comp b.f0).FiniteType) (hu : ∀ m, IsUnit (T.log.α m)) :
    ∃ (S : Tray.{u}) (c : B.Hom S) (φ : S.Hom T),
      Fin S ∧ φ.comp c = b ∧ φ.res.IsIso := by
  obtain ⟨A, p, j, hp, e, hf, hu', hj, J, surj⟩ := envelope b L ha hft hu
  obtain ⟨φ, hφ⟩ := (p.valid_iff j).mp {
    pd := hj
    fil := by rw [e, hp]; exact b.pdfil
    dx := by rw [e]; exact hb.dx_map b
    dlog := by rw [e]; exact hb.dlog_map b }
  obtain ⟨c, hc⟩ := hb.lift (p.coeff.comp p.f) (hp ▸ p.valid_coeff.fil)
    p.valid_coeff.dx p.valid_coeff.dlog
  have k (x) : φ.f0 (p.coeff.ring x) = j.ring x := PLRing.Hom.congr_ring hφ x
  refine ⟨p.forms, c, φ, forms_fin p hf hu', hb.hom_ext ?_,
    .of_strict (res_isLog _) (res_isLog _) (Hom.res_strict ?_) ⟨?_, ?_⟩⟩
  · rw [Hom.comp_src, hc, ← PLRing.Hom.comp_assoc, hφ, e]
  · exact .of_trivial _ (fun m => (φ.comm m) ▸ hu _) hu
  · refine Hom.res_ring_injective_iff.mpr (fun x => ?_)
    obtain ⟨y, rfl⟩ := p.coeff_iso.ring_bijective.surjective x
    rw [k, p.coeff_mem, J]; exact id
  · intro z
    obtain ⟨x, rfl⟩ := surj z
    exact ⟨p.forms.red0 (p.coeff.ring x), by rw [φ.res_red_ring, k]; rfl⟩

/-! ## Application of Poincaré -/

lemma chart_surj {P : PLRing} {f : B.res.Hom P} [Poincare.{u}]
    {d : UBase f T} {L : ℕ} (ha : T.At L) (hc : UBase.Chart.{u} d L)
    {S : Tray.{u}} (e : UBase f S) (φ : S.Hom T) (h : e.map φ = d)
    {i : ℕ} (hi : i < L) (n : ℤ) : Surjective ((φ.gr i).H n) := by
  let q := S.toTrunc L
  obtain ⟨ψ, hψ⟩ := hc.exists_map (S.trunc_level L) (e.map q)
  let k := φ.truncLift ha
  have w : k.comp q = φ := Hom.truncLift_comp ..
  have g := (hc.self_fq ha (T.safe_coe L) (φ := k.comp ψ) (by
    rw [UBase.map_comp, hψ, ← UBase.map_comp, w, h])).gr i n
  have cg {X : Tray} (a : X.Hom _) :
      ((k.comp a).gr i).H n = ((k.gr i).H n).comp ((a.gr i).H n) := by
    rw [← Cx.Hom.comp_H, ← k.comp_gr a.toFrame]; rfl
  rw [cg] at g
  have hs : Surjective ((k.gr i).H n) :=
    Surjective.of_comp (g := ((ψ.gr i).H n)) g.surjective
  rw [← w, cg]
  exact hs.comp ((q.gr i).qiso_of_bijective ((S.toTrunc_isTrunc L).gr_bijective
    (by exact_mod_cast hi)) n).surjective

lemma chart_fin [IsNoetherianRing B.deg0] (hb : B.PureZero)
    {P : PLRing} {f : B.res.Hom P} [Poincare.{u}]
    {d : UBase f T} {L : ℕ} (ha : T.At L) (hc : UBase.Chart.{u} d L)
    (hr : Bijective d.residue.ring) (hf : f.ring.FiniteType) (hu : ∀ m, IsUnit (T.log.α m))
    {i : ℕ} (hi : i < L) (n : ℤ) :
    letI := T.grScalar i d.residue.ring
    Module.Finite P.A ((T.gr i).H n) := by
  have hft : (T.red0.comp d.base.f0).FiniteType := by
    have e : T.red0.comp d.base.f0 = d.base.res.ring.comp B.red0 :=
      RingHom.ext fun x => (d.base.res_red_ring x).symm
    rw [e, ← d.comm]
    exact ((RingHom.FiniteType.of_surjective _ hr.surjective).comp hf).comp
      (.of_surjective _ B.red_ring_surjective)
  obtain ⟨S, c, φ, fin, e, hφ⟩ := model hb d.base L ha hft hu
  let g := (φ.res.symm hφ).comp d.residue
  have hg : φ.res.comp g = d.residue := by
    rw [← PLRing.Hom.comp_assoc, PLRing.Hom.comp_symm, PLRing.Hom.id_comp]
  let s : UBase f S := ⟨c, g, hφ.cancel_left.mp (by
    rw [← PLRing.Hom.comp_assoc, hg, d.comm, ← Hom.comp_res, e])⟩
  let := T.grScalar i d.residue.ring
  let := S.grScalar i g.ring
  have := fin.gr_finite g.ring (hφ.symm.ring_bijective.comp hr) i n
  exact .of_surjective ((φ.gr i).HLinear (φ.gr_semilinear (.id _)
    (PLRing.Hom.congr_ring hg) i) n) (chart_surj ha hc s φ (UBase.ext e hg) hi n)

public theorem assemblyStep [Poincare.{max b u v}] : GrFinite.{b, u, v} := by
  constructor
  intro B P _ L f hd hf ht i n
  let := scalarGr L f i
  rcases lt_or_ge (i : ℕ∞) L with h | h
  · have k : (i.succ : ℕ∞) ≤ L := ENat.natCast_add_one_le_iff.mpr h
    let I : ℕ∞ := i.succ
    let := scalarGr I f i
    let e := B.red_isIso (J_eq_bot_of_at hd)
    have := isNoetherianRing_of_surjective _ B.deg0 (B.red.symm e).ring
      e.symm.ring_bijective.surjective
    have := chart_fin hd.pureZero (L := i.succ) (level I f) (chart I f)
      (residue_ring_bijective_units f (by unfold I; exact_mod_cast Nat.succ_pos i) ht) hf
      (units_log I f ht) i.lt_succ_self n
    let φ := shorter k f
    have q := (φ.gr i).qiso_of_bijective ((shorter_isTrunc k f).gr_bijective
      (by exact_mod_cast i.lt_succ_self)) n
    have w (x) : φ.res.ring ((residue L f).ring x) = (residue I f).ring x := map_residue_ring ..
    exact .equiv (LinearEquiv.ofBijective ((φ.gr i).HLinear
      (φ.gr_semilinear (.id _) w i) n) q).symm
  · have := (level L f).gr_zero h n
    infer_instance

end OAI.NumberTheory.Transcendence.Tray.U.GrFinite
