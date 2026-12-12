module

public import OAI.NumberTheory.Transcendence.Deep.Explicit.Forms
public import OAI.NumberTheory.Transcendence.Deep.Tray.U
public import OAI.NumberTheory.Transcendence.Deep.Tray.Trunc
public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete

/-!
# Recognition of U as PD differential forms

Here the base is concentrated in degree zero, as is the case for the
primary period construction.

* `U.arrow`: PD log map from base into degree zero of U.
* `U.recognition`: the canonical tray map from explicit PD differential
  forms exhibits U as their quotient by the level filtration.
* `U.envelope`: degree zero of U is itself universal, as PD log ring.
  (In particular this recognition mentions no mysterious choice of a
  coefficient algebra.)
* `U.coeff_step`: filtration on this ring is the expected one —
  PD powers with base.

Thus the permissive foundations for U (weak grading, CDGA
allowed arbitrary relations, filtration not necessarily minimal)
do not obscure the object underlying comparisons.

See also `UResidue`: after cancellation/logification (if required),
the reduction of the PD envelope is precisely the input when L is positive.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray

open Function

/-- Concentrated with pure degree zero. -/
structure PureZero (B : Tray) : Prop where
  all (x) : x ∈ B.deg 0
  vanish {i x} : i ≠ 0 → x ∈ B.deg i → x = 0

universe u

lemma pureZero_only (P : PLRing.{u,u}) (D : PDFil P.A)
    (hu : D.UnitOK) (hp : P.log.IsLog) (hc : IsCancelMul P.M) :
    (D.only P hu hp hc).PureZero :=
  ⟨fun x => (D.onlyFrame_deg x _).mpr (.inl rfl),
    fun e hx => ((D.onlyFrame_deg _ _).mp hx).resolve_left e⟩

variable {B T : Tray}

lemma Frame.At.pureZero (h : B.At 1) : B.PureZero where
  all x := by
    obtain ⟨a, ha⟩ := B.shadow x
    rw [sub_eq_zero.mp (h.eq_zero le_rfl ha)]
    exact a.property
  vanish {i x} e hx := by
    rcases lt_or_gt_of_ne e with hi | hi
    · rw [B.nonneg i hi] at hx
      exact hx
    exact h.eq_zero (i := 1) le_rfl (B.deg_F_of_le (by omega) hx)

namespace PureZero

variable (b : B.PureZero)
include b

lemma sign (x) : B.sign x = x := B.sign_deg0 ⟨x,b.all x⟩

lemma d (x) : B.d x = 0 := b.vanish (by decide) (B.d_mem (b.all x))

lemma dlog (m) : B.dlog m = 0 := b.vanish (by decide) (B.dlog_mem m)

lemma dx_map (φ : B.Hom T) (x) : T.d (φ.src.ring x) = 0 :=
  (φ.map_d (x : B)).symm.trans (by rw [b.d, map_zero])

lemma dlog_map (φ : B.Hom T) (m) : T.dlog (φ.src.map m) = 0 :=
  (φ.map_dlog m).symm.trans (by rw [b.dlog, map_zero])

lemma hom_ext {φ ψ : B.Hom T} (e : φ.src = ψ.src) : φ = ψ :=
  Hom.ext (fun x => congrArg GA.Piece.val (PLRing.Hom.congr_ring e ⟨x,b.all x⟩))
    (fun m => PLRing.Hom.congr_map e m)

lemma lift (g : B.src.Hom T.src)
    (hf : B.toPDFil.Map T.toPDFil g.ring)
    (hd : ∀ x, T.d (g.ring x) = 0)
    (hl : ∀ m, T.dlog (g.map m) = 0) :
    ∃ φ : B.Hom T, φ.src = g := by
  let r : B →+* B.deg0 := {
    toFun x := ⟨x, b.all x⟩
    map_one' := rfl, map_zero' := rfl, map_mul' _ _ := rfl, map_add' _ _ := rfl }
  let f := T.incl0.comp (g.ring.comp r)
  exact ⟨{
    f := f
    map_mem {i x} hx := by
      by_cases h : i = 0
      · subst i; exact (show T.deg0 from g.ring (r x)).property
      · rw [b.vanish h hx, map_zero]
        exact zero_mem _
    map_sign x := by rw [b.sign]; exact (T.sign_deg0 (g.ring (r x))).symm
    map_d x := by rw [b.d, map_zero]; exact (hd (r x)).symm
    map_F {i x} hx := hf.map_F (x := r x) hx
    map_dpow := hf.map_dpow
    log := g.log
    map_dlog m := by
      change f _ = T.dlog (g.map m)
      rw [b.dlog, map_zero, hl]
  },rfl⟩

end PureZero

variable {P : PLRing}

namespace UData

/-- Transport backwards using isomorphisms on degree zero and residue
(and a lift of the base map). -/
lemma peel {S : Tray} {f : B.res.Hom P} (d : UData f T) (φ : S.Hom T)
    (hs : φ.src.IsIso) (hr : φ.res.IsIso)
    (hb : ∃ c, φ.comp c = d.base) :
    ∃ e : UData f S, e.map φ = d := by
  obtain ⟨c,hc⟩ := hb
  choose x hx using fun a => hs.ring_bijective.surjective (d.x a)
  choose m hm using fun n => hs.map_bijective.surjective (d.m n)
  let r := (φ.res.symm hr).comp d.residue
  have h : φ.res.comp r = d.residue := by
    rw [← PLRing.Hom.comp_assoc, PLRing.Hom.comp_symm, PLRing.Hom.id_comp]
  have w : r.comp f = c.res := hr.cancel_left.mp (by
    rw [← PLRing.Hom.comp_assoc, h, d.comm, ← hc, Hom.comp_res])
  change ∀ a, φ.f0 (x a) = d.x a at hx
  change ∀ n, φ.map (m n) = d.m n at hm
  refine ⟨⟨⟨c,r,w⟩,x,m,?_,?_⟩, ext hc hx hm⟩
  · intro a
    apply hr.ring_bijective.injective
    rw [φ.res_red_ring, hx, d.red_x, ← h]; rfl
  · intro n
    apply hr.map_bijective.injective
    rw [φ.res_red_map, hm, d.red_m, ← h]; rfl

end UData

namespace U

variable (b : B.PureZero) (L : ℕ∞) (f : B.res.Hom P)

/-- Degree zero of U, as PD log ring over base. -/
@[expose, implicit_reducible]
def arrow : PDArrow B.src (B.U L f).src where
  base := B.toPDFil
  f := (base L f).src
  J := (B.U L f).J
  pd := (B.U L f).pd
  compat := (base L f).pdfil.isDPMorphism
  unitOK := (B.U L f).unitOK
  isLog := (B.U L f).isLog
  cancel := (B.U L f).cancel

include b

lemma valid_id : (arrow L f).Valid (PLRing.Hom.id (B.U L f).src) :=
  ⟨(B.U L f).toPDFil.map_id.isDPMorphism, (base L f).pdfil,
    b.dx_map (base L f), b.dlog_map (base L f)⟩

/-- From PD differential forms on the PD envelope. -/
def fromForms : (arrow L f).forms.Hom (B.U L f) :=
  (arrow L f).lift _ (valid_id b L f)

lemma fromForms_coeff :
    (fromForms b L f).src.comp (arrow L f).coeff = .id _ := by
  unfold fromForms; exact PDArrow.lift_coeff ..

lemma fromForms_coeff_ring (x) :
    (fromForms b L f).f0 ((arrow L f).coeff.ring x) = x :=
  PLRing.Hom.congr_ring (fromForms_coeff b L f) x

lemma fromForms_src_iso : (fromForms b L f).src.IsIso :=
  (arrow L f).coeff_iso.of_comp_right (by rw [fromForms_coeff]; exact PLRing.Hom.id_isIso)

lemma fromForms_res_iso : (fromForms b L f).res.IsIso := by
  have s := fromForms_src_iso b L f
  refine .of_strict (res_isLog _) (res_isLog _) (Hom.res_strict s.strict)
    ⟨Hom.res_ring_injective_iff.mpr ?_, Hom.res_ring_surjective s.ring_bijective.surjective⟩
  intro x
  obtain ⟨y,rfl⟩ := (arrow L f).coeff_iso.ring_bijective.surjective x
  rw [fromForms_coeff_ring]
  exact (arrow L f).coeff_mem.mpr

lemma fromForms_data :
    ∃ e : UData f (arrow L f).forms, e.map (fromForms b L f) = data L f := by
  apply UData.peel _ _ (fromForms_src_iso ..) (fromForms_res_iso ..)
  have h := (arrow L f).valid_coeff
  obtain ⟨c,hc⟩ := b.lift _ h.fil h.dx h.dlog
  exact ⟨c,b.hom_ext (by
    rw [Hom.comp_src, hc, ← PLRing.Hom.comp_assoc, fromForms_coeff]; rfl)⟩

/-- **Explicit description of U** over a pure degree-zero base. -/
theorem recognition : (fromForms b L f).IsTrunc L := by
  rw [← Hom.truncLift_iso_iff _ (level L f)]
  let p := arrow L f
  let q := p.forms.toTrunc L
  have k := p.forms.toTrunc_isTrunc L
  let g := (fromForms b L f).truncLift (level L f)
  have w : g.comp q = fromForms b L f := Hom.truncLift_comp ..
  have s : (g.src.comp q.src).IsIso := by
    rw [← Hom.comp_src, w]
    exact fromForms_src_iso ..
  obtain ⟨e,he⟩ := fromForms_data b L f
  obtain ⟨h,hh⟩ := exists_lift (e.map q) k.level
  have r : g.comp h = .id _ := (generates L f).ext (by
    rw [UData.map_comp, hh, ← UData.map_comp, w, he, UData.map_id])
  change g.IsIso
  refine Hom.isIso (k.cancel.mp (p.hom_ext ?_)) r
  have hi : q.src.IsIso :=
    ⟨⟨fun _ _ e => s.ring_bijective.injective (congrArg g.f0 e), k.f0_surjective⟩,
      ⟨fun _ _ e => s.map_bijective.injective (congrArg g.map e), k.map_surjective⟩⟩
  apply (hi.of_comp_right s).cancel_left.mp
  rw [← PLRing.Hom.comp_assoc, ← Hom.comp_src, ← Hom.comp_assoc,
    ← Hom.comp_assoc, r, Hom.id_comp]; rfl

lemma coeff_step {i x} :
    x ∈ (B.U L f).toPDFil.F i ↔ (arrow L f).Step i x := by
  have e := fromForms_coeff_ring b L f x
  rw [← (arrow L f).coeff_step]
  refine ⟨fun hx => ?_, fun hx => e ▸ (fromForms b L f).map_F0 hx⟩
  obtain ⟨y,hy,w⟩ := (recognition b L f).lifts_F0 hx
  exact ((fromForms_src_iso b L f).ring_bijective.injective (w.trans e.symm)) ▸ hy

lemma graded : (B.U L f).Graded := by
  have k := recognition b L f
  rw [(fromForms b L f).graded_iff k.toOnto (arrow L f).graded]
  simp only [k.eq_zero]
  have h (K) : ((arrow L f).forms.EF K).Homogeneous (arrow L f).graded := by
    induction K with
    | top => rintro x (rfl : x = 0) i; exact map_zero _
    | coe n => exact (arrow L f).homogeneous n
  exact h L

lemma homogeneous (k) :
    ((B.U L f).F k).Homogeneous (graded b L f) := by
  intro x hx i
  obtain ⟨y,hy,rfl⟩ := (recognition b L f).lifts_F hx
  rw [← (fromForms b L f).map_proj (arrow L f).graded]
  exact (fromForms b L f).map_F ((arrow L f).homogeneous k hy i)

/-- The PD envelope. Degree zero of U has the following universal property.

Take any tray at level L with U-structure (= base map, compatible map P to
its residue, and lifts). Then there is a unique PD log map into its degree
zero, respecting base and lifts. This covers pure ring-theoretic tests:
take T concentrated in degree zero (`PDFil.only`) for
any filtered PD log ring over the base, with cancellative log and
first filtration ideal in the Jacobson radical.

Only base compatibility is required as regards higher filtration steps;
filtration preservation is automatic (`coeff_step`). -/
theorem envelope (d : UData f T) (ha : T.At L) :
    ∃! g : (B.U L f).src.Hom T.src,
      (B.U L f).pd.IsDPMorphism T.pd g.ring ∧
      g.comp (base L f).src = d.base.src ∧
      (∀ a, g.ring (x L f a) = d.x a) ∧
      (∀ n, g.map (m L f n) = d.m n) := by
  refine ⟨(lift d ha).src,
    ⟨(lift d ha).pdfil.isDPMorphism, congrArg Hom.src (lift_base d ha),
      lift_x d ha, lift_m d ha⟩, ?_⟩
  rintro g ⟨pd,hc,hx,hm⟩
  change g.comp (arrow L f).f = _ at hc
  have hv : (arrow L f).Valid g :=
    ⟨pd,by rw [hc]; exact d.base.pdfil,
      by rw [hc]; exact b.dx_map _, by rw [hc]; exact b.dlog_map _⟩
  obtain ⟨ψ,w⟩ := ((arrow L f).valid_iff g).mp hv
  have k := recognition b L f
  let φ := k.lift ψ ha
  have e : φ.src = g := by
    rw [← PLRing.Hom.comp_id φ.src, ← fromForms_coeff b L f,
      ← PLRing.Hom.comp_assoc, ← Hom.comp_src, k.lift_comp, w]
  rw [← e] at hc hx hm ⊢
  exact congrArg Hom.src (unique _ _ _ (UData.ext (b.hom_ext hc) hx hm))

end U
end OAI.NumberTheory.Transcendence.Tray
