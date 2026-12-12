module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Discrete
public import OAI.NumberTheory.Transcendence.Deep.Frob.MainPD

/-!
# Coarse and fine PD bases

For comparison with de Rham, we use two kinds of base:

* **Coarse**. Nilpotent π with divided powers; π lives in every filtration step.
* **Fine**. Same, π = 0. Allows finite truncation. The tray is `discrete`.

This file gives `PDBase` and its interface with the tray API. It is at the point level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Deep Function

universe u v w

/-- Base for comparison with de Rham (a PD structure on a log ring). -/
structure PDBase (B : PLRing.{u, u}) where
  isLog : B.log.IsLog
  cancel : IsCancelMul B.M
  pd : MainPD B.A
  nil : IsNilpotent pd.π
  fil : PDFil B.A
  fil_eq : fil = PDFil.coarse pd.pd

namespace Deep.MainPD

variable {A B : Type*} [CommRing A] [CommRing B]

lemma coarse_eq_trivial_of_zero {d : MainPD A} (h : d.π = 0) :
    PDFil.coarse d.pd = PDFil.trivial A := by
  suffices ∀ (I : Ideal A), I = ⊥ → ∀ D : DividedPowers I, PDFil.coarse D = PDFil.trivial A from
    this _ (Ideal.span_singleton_eq_bot.mpr h) d.pd
  rintro I rfl D
  refine congrArg PDFil.coarse (a₂ := dividedPowersBot A) (DividedPowers.ext _ _ ?_)
  intro n x hx
  obtain rfl := Ideal.mem_bot.mp hx
  cases n with
  | zero => rw [D.dpow_zero hx, (dividedPowersBot A).dpow_zero hx]
  | succ n =>
    rw [D.dpow_eval_zero n.succ_ne_zero, (dividedPowersBot A).dpow_eval_zero n.succ_ne_zero]

lemma nil_ideal (d : MainPD A) (h : IsNilpotent d.π) {x} (hx : x ∈ d.ideal) :
    IsNilpotent x := by
  obtain ⟨y, rfl⟩ := d.mem_iff.mp hx
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [mul_pow, hn, zero_mul]⟩

lemma coarse_map_iff {d : MainPD A} {E : PDFil B} {f : A →+* B} :
    (PDFil.coarse d.pd).Map E f ↔
      (∀ i, f d.π ∈ E.F i) ∧ (∀ n, f (d.coeff n) = E.pd n (f d.π)) := by
  refine ⟨fun h => ⟨fun i => h.map_F ?_, fun n => ?_⟩, ?_⟩
  · cases i with
    | zero => simp
    | succ i => exact d.π_mem
  · rw [← d.dpow_π]; exact h.map_dpow n d.π_mem
  · rintro ⟨h, k⟩
    refine ⟨?_, fun n _ hx =>
      ((d.compatible f E.pd (h 1) (fun n => (k n).symm)).dpow_comp _ hx).symm⟩
    rintro (_|i) x hx
    · simp
    · obtain ⟨_, rfl⟩ := d.mem_iff.mp hx
      rw [map_mul]
      exact Ideal.mul_mem_right _ _ (h _)

end Deep.MainPD

namespace PDBase

variable {B : PLRing.{u, u}} (d : PDBase B) {L : ℕ∞}

@[ext] lemma ext {d e : PDBase B} (h : d.pd = e.pd) : d = e := by
  have h' := d.fil_eq.trans ((congrArg (fun p => PDFil.coarse p.pd) h).trans e.fil_eq.symm)
  cases d; cases e; cases h; cases h'; rfl

abbrev π : B.A := d.pd.π

section
variable (B)

/-- Coarse base. -/
abbrev principal (hb : B.log.IsLog) (hc : IsCancelMul B.M) (pd : MainPD B.A)
    (nil : IsNilpotent pd.π) : PDBase B :=
  ⟨hb, hc, pd, nil, _, rfl⟩

/-- Fine base. -/
abbrev fine (hb : B.log.IsLog) (hc : IsCancelMul B.M) : PDBase B :=
  ⟨hb, hc, 0, IsNilpotent.zero, PDFil.trivial _, (MainPD.coarse_eq_trivial_of_zero rfl).symm⟩

abbrev basic (R : Type*) [CommRing R] : PDBase (Prelog.units R).bundle :=
  fine _ (Prelog.units_isLog R) (inferInstanceAs (IsCancelMul Rˣ))

end

lemma eq_fine (h : d.π = 0) : d = fine B d.isLog d.cancel := ext (d.pd.eq_zero h)

lemma fil_J : d.fil.J = d.pd.ideal := by rw [d.fil_eq]; rfl

lemma fil_succ (i : ℕ) : d.fil.F (i+1) = d.pd.ideal := by rw [d.fil_eq]; rfl

lemma π_mem_fil (i) : d.π ∈ d.fil.F i := by
  cases i with
  | zero => simp
  | succ i => rw [fil_succ]; exact d.pd.π_mem

lemma dpow_π (n) : d.fil.pd n d.π = d.pd.coeff n := by
  rw [d.fil_eq]; exact d.pd.dpow_π _

lemma map_fil_iff {R : Type*} [CommRing R] {E : PDFil R} {f : B.A →+* R} :
    d.fil.Map E f ↔
      (∀ i, f d.π ∈ E.F i) ∧ (∀ n, f (d.pd.coeff n) = E.pd n (f d.π)) := by
  rw [d.fil_eq]; exact MainPD.coarse_map_iff

lemma fil_unitOK : d.fil.UnitOK := by
  refine PDFil.unitOK_of_nil _ ?_
  rw [fil_J]
  exact fun _ => d.pd.nil_ideal d.nil

/-- Tray, concentrated in degree zero. -/
abbrev tray : Tray :=
  d.fil.only B d.fil_unitOK d.isLog d.cancel

lemma tray_safe :
    d.tray.Safe L ↔ (L = ⊤ → ∃ n : ℕ, 0 < n ∧ (n : B.A) = 0) := Iff.rfl

/-- Identify the base with degree zero. -/
abbrev equiv : B.A ≃+* d.tray.deg0 := d.fil.onlyEquiv

/-- Identify the base with src of the tray. -/
abbrev src : B.Hom d.tray.src := d.fil.onlySrc ..

lemma src_isIso : d.src.IsIso := PDFil.onlySrc_isIso ..

lemma mem_J {x : B.A} : d.equiv x ∈ d.tray.J ↔ d.π ∣ x := by
  rw [d.fil.onlyIso.mem_J, d.fil_J]
  exact d.pd.mem_iff

lemma equiv_π_mem : d.equiv d.π ∈ d.tray.J := d.mem_J.mpr dvd_rfl

section

variable {T : Tray}

abbrev lift (f : B.Hom T.src) (hm : d.fil.Map T.toPDFil f.ring)
    (hd : ∀ x, T.d (f.ring x) = 0) (hl : ∀ m, T.dlog (f.map m) = 0) :
    d.tray.Hom T :=
  d.fil.onlyLift B _ _ _ f hm hd hl

lemma lift_src (f : B.Hom T.src) (hm hd hl) :
    (d.lift f hm hd hl).src.comp d.src = f := rfl

lemma lift_ext {φ ψ : d.tray.Hom T} (e : φ.src.comp d.src = ψ.src.comp d.src) :
    φ = ψ := PDFil.only_ext _ _ _ _ _ e

lemma lifted (φ : d.tray.Hom T) :
    d.fil.Map T.toPDFil (φ.src.comp d.src).ring :=
  φ.pdfil.comp d.fil.onlyIso.map

lemma image_π_mem (φ : d.tray.Hom T) (i : ℕ) :
    (φ.f (show B.A from d.π)) ∈ T.F i :=
  φ.map_F (d.π_mem_fil i)

lemma image_π_dpow (φ : d.tray.Hom T) (n) :
    T.pd n (φ.f0 (d.equiv d.π)) = φ.f0 (d.equiv (d.pd.coeff n)) :=
  ((d.map_fil_iff.mp (d.lifted φ)).2 n).symm

/-- Scalar map. -/
def scal (φ : d.tray.Hom T) : B.A →+* T.constants :=
  (φ.src.comp d.src).ring.codRestrict T.constants
    fun x => T.mem_constants.mpr ((φ.map_d x).symm.trans (map_zero _))

lemma coe_scal (φ : d.tray.Hom T) (x) :
    (d.scal φ x : T.deg0) = φ.f0 (d.equiv x) := rfl

lemma coe_coe_scal (φ : d.tray.Hom T) (x) :
    ((d.scal φ x : T.deg0) : T) = φ.f x := rfl

end

/-! ## Residue -/

/-- Residue map from base. -/
def drop : B.Hom d.tray.res :=
  d.tray.red.comp d.src

lemma drop_strict : d.drop.log.IsStrict :=
  d.tray.red_strict.comp d.src_isIso.strict

lemma drop_surjective : Surjective d.drop.ring :=
  d.tray.red_ring_surjective.comp d.src_isIso.ring_bijective.surjective

lemma drop_map_surjective : Surjective d.drop.map :=
  d.tray.red_map_surjective.comp d.src_isIso.map_bijective.surjective

lemma drop_zero {x} : d.drop.ring x = 0 ↔ d.π ∣ x :=
  d.tray.red_zero.trans d.mem_J

lemma drop_π : d.drop.ring d.π = 0 := d.drop_zero.mpr dvd_rfl

lemma drop_ker : RingHom.ker d.drop.ring = d.pd.ideal :=
  Ideal.ext fun _ => d.drop_zero.trans d.pd.mem_iff.symm

lemma drop_isIso (h : d.π = 0) : d.drop.IsIso := by
  rw [d.eq_fine h]
  exact Tray.discreteRes_isIso ..

lemma res_drop {T : Tray} (φ : d.tray.Hom T) :
    φ.res.comp d.drop = T.red.comp (φ.src.comp d.src) := by
  rw [drop, ← PLRing.Hom.comp_assoc, Tray.Hom.res_red]
  rfl

section

variable {P : PLRing}

lemma drop_ext {f g : d.tray.res.Hom P} (h : f.comp d.drop = g.comp d.drop) : f = g :=
  PLRing.Hom.cancel_right d.drop_surjective d.drop_map_surjective h

/-- A chart is valid input for this PD base if its scalars factor through the residue.
When π = 0 this is automatic; otherwise enough for the target to be log and π map to 0. -/
def Valid (f : B.Hom P) : Prop := ∃ g : d.tray.res.Hom P, g.comp d.drop = f

/-- Descend a chart, giving input for the universal tray. -/
def desc (f : B.Hom P) (hf : d.Valid f) : d.tray.res.Hom P := hf.choose

lemma desc_drop (f : B.Hom P) (hf : d.Valid f) :
    (d.desc f hf).comp d.drop = f := hf.choose_spec

lemma desc_drop_ring (f : B.Hom P) (hf : d.Valid f) (x) :
    (d.desc f hf).ring (d.drop.ring x) = f.ring x :=
  PLRing.Hom.congr_ring (d.desc_drop f hf) x

lemma desc_drop_map (f : B.Hom P) (hf : d.Valid f) (m) :
    (d.desc f hf).map (d.drop.map m) = f.map m :=
  PLRing.Hom.congr_map (d.desc_drop f hf) m

lemma valid_drop : d.Valid d.drop := ⟨.id _, rfl⟩

lemma valid_zero (h : d.π = 0) (f : B.Hom P) : d.Valid f :=
  ⟨f.comp (d.drop.symm (d.drop_isIso h)), by rw [PLRing.Hom.comp_assoc, PLRing.Hom.symm_comp,
    PLRing.Hom.comp_id]⟩

variable {d} {f : B.Hom P}

lemma Valid.π (hf : d.Valid f) : f.ring d.π = 0 := by
  rw [← d.desc_drop_ring f hf, d.drop_π, map_zero]

lemma Valid.post {Q : PLRing} (hf : d.Valid f) (g : P.Hom Q) : d.Valid (g.comp f) :=
  ⟨g.comp (d.desc f hf), by rw [PLRing.Hom.comp_assoc, desc_drop]⟩

variable (d)

lemma valid (hp : P.log.IsLog) (hf : f.ring d.π = 0) : d.Valid f := by
  have h : ∀ x ∈ d.tray.J, (f.comp (d.src.symm d.src_isIso)).ring x = 0 := by
    intro x hx
    obtain ⟨x, rfl⟩ := d.src_isIso.ring_bijective.surjective x
    rw [PLRing.Hom.comp_ring, RingHom.comp_apply, d.src.symm_ring_apply]
    exact zero_dvd_iff.mp (hf ▸ map_dvd f.ring (d.mem_J.mp hx))
  refine ⟨d.tray.resLift hp _ h, ?_⟩
  rw [drop, ← PLRing.Hom.comp_assoc, Tray.resLift_red, PLRing.Hom.comp_assoc,
    PLRing.Hom.symm_comp, PLRing.Hom.comp_id]

lemma valid_iff (hp : P.log.IsLog) : d.Valid f ↔ f.ring d.π = 0 :=
  ⟨Valid.π, d.valid hp⟩

/-- Square needed to evaluate in another tray. -/
lemma desc_triangle {T : Tray} (hf : d.Valid f) {r : P.Hom T.res} {φ : d.tray.Hom T}
    (h : r.comp f = T.red.comp (φ.src.comp d.src)) :
    r.comp (d.desc f hf) = φ.res :=
  d.drop_ext (by rw [PLRing.Hom.comp_assoc, desc_drop, h, d.res_drop])

end

/-! ## Changing bases -/

variable {A : PLRing.{w, w}} {C : PLRing.{v, v}} (e : PDBase C)

/-- Map of bases. Property of a log ring hom. -/
abbrev Map (φ : B.Hom C) : Prop := d.pd.pd.IsDPMorphism e.pd.pd φ.ring

lemma map_iff_fil (φ : B.Hom C) : d.Map e φ ↔ d.fil.Map e.fil φ.ring := by
  rw [d.fil_eq, e.fil_eq, PDFil.map_coarse_iff]
  rfl

lemma map_id : d.Map d (.id _) := (d.map_iff_fil ..).mpr d.fil.map_id

lemma map_of_zero (h : d.π = 0) (φ : B.Hom C) : d.Map e φ := by
  unfold Map; rw [d.pd.eq_zero h]
  exact MainPD.zero_compatible ..

/-- Induced tray map. -/
abbrev trayMap (φ : B.Hom C) (m : d.Map e φ) : d.tray.Hom e.tray :=
  PDFil.onlyMap φ ((d.map_iff_fil ..).mp m)

lemma trayMap_id : d.trayMap d _ d.map_id = .id _ := rfl

variable {d e} {a : PDBase A} {φ : B.Hom C}

lemma Map.fil (m : d.Map e φ) : d.fil.Map e.fil φ.ring :=
  (d.map_iff_fil ..).mp m

-- label different from IsDPMorphism.comp
lemma Map.mapComp {ψ : A.Hom B} (m : d.Map e φ) (n : a.Map d ψ) :
    a.Map e (φ.comp ψ) :=
  DividedPowers.IsDPMorphism.comp _ m n

lemma Map.dvd_π (m : d.Map e φ) : e.π ∣ φ.ring d.π :=
  e.pd.mem_iff.mp (Ideal.map_le_iff_le_comap.mp m.ideal_comp d.pd.π_mem)

variable (d e) (φ) (m : d.Map e φ)

lemma trayMap_comp {ψ : A.Hom B} (n : a.Map d ψ) :
    a.trayMap e (φ.comp ψ) (m.mapComp n) = (d.trayMap e φ m).comp (a.trayMap d ψ n) := rfl

lemma trayMap_src :
    (d.trayMap e φ m).src.comp d.src = e.src.comp φ := rfl

lemma trayMap_res :
    (d.trayMap e φ m).res.comp d.drop = e.drop.comp φ :=
  d.res_drop _

lemma trayMap_f : (d.trayMap e φ m).f = φ.ring := rfl

lemma trayMap_map : (d.trayMap e φ m).map = φ.map := rfl

lemma trayMap_equiv (x) : (d.trayMap e φ m).f0 (d.equiv x) = e.equiv (φ.ring x) := rfl

lemma trayMap_isIso (h : φ.IsIso) (n : e.Map d (φ.symm h)) :
    (d.trayMap e φ m).IsIso :=
  Tray.Hom.isIso (σ := e.trayMap d _ n)
    (Tray.Hom.ext (φ.symm_ring_apply h) (φ.symm_map_apply h))
    (Tray.Hom.ext (φ.ring_symm_apply h) (φ.map_symm_apply h))

variable {P Q : PLRing} {f : B.Hom P} {g : C.Hom Q}

variable {d e} in
include m in
lemma Valid.pre (hg : e.Valid g) : d.Valid (g.comp φ) :=
  ⟨(e.desc g hg).comp (d.trayMap e φ m).res, by rw [PLRing.Hom.comp_assoc,
    trayMap_res, ← PLRing.Hom.comp_assoc, desc_drop]⟩

lemma desc_nat {u : P.Hom Q} (hf : d.Valid f) (hg : e.Valid g) (h : u.comp f = g.comp φ) :
    u.comp (d.desc f hf) = (e.desc g hg).comp (d.trayMap e φ m).res := by
  apply d.drop_ext
  rw [PLRing.Hom.comp_assoc, desc_drop, PLRing.Hom.comp_assoc, trayMap_res,
    ← PLRing.Hom.comp_assoc, desc_drop, h]

lemma scal_nat {T U : Tray} {r : d.tray.Hom T} {s : e.tray.Hom U} {u : T.Hom U}
    (h : u.comp r = s.comp (d.trayMap e φ m)) (x) :
    u.f0 (d.scal r x) = (e.scal s (φ.ring x) : U.deg0) :=
  Tray.Hom.congr_f0 h (d.equiv x)

end PDBase

end OAI.NumberTheory.Transcendence
