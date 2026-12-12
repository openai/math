module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Residue

/-!
# Filtered PD ring

`PDFil A` is a multiplicative filtration by ideals, with divided powers
on the first step, respecting the filtration. These arise as the degree-zero
part of a `Tray.Frame`, and conversely give such frames concentrated in
degree zero (`onlyFrame`). For a full tray we can also supply a log structure
(`only`) or use just units.

`PDFil.coarse` places the whole PD ideal at all steps. `PDFil.trivial`
is the discrete filtration (PD ideal zero).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Function

/-- A filtered PD structure on a commutative ring. -/
structure PDFil (A : Type*) [CommRing A] where
  F : ℕ → Ideal A
  F_zero : F 0 = ⊤
  F_anti : Antitone F
  F_mul {i j x y} : x ∈ F i → y ∈ F j → x * y ∈ F (i + j)
  pd : DividedPowers (F 1)
  F_dpow {i x} (n : ℕ) : 1 ≤ i → x ∈ F i → pd n x ∈ F (i * n)

namespace PDFil
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

attribute [simp] F_zero

/-- Compatibility with a ring map. -/
structure Map (D : PDFil A) (E : PDFil B) (f : A →+* B) : Prop where
  map_F {i x} : x ∈ D.F i → f x ∈ E.F i
  map_dpow (n : ℕ) {x} : x ∈ D.F 1 → f (D.pd n x) = E.pd n (f x)

section
variable (D : PDFil A)

abbrev J : Ideal A := D.F 1

def At (L : ℕ∞) : Prop := ∀ i : ℕ, L ≤ i → D.F i = ⊥

@[simp] lemma at_top : D.At ⊤ := by simp [At]

lemma at_coe (n : ℕ) : D.At n ↔ D.F n = ⊥ :=
  ⟨fun h => h n le_rfl, fun h _ hi => le_bot_iff.mp
    ((D.F_anti (by exact_mod_cast hi)).trans h.le)⟩

def UnitOK : Prop := ∀ ⦃x⦄, x ∈ D.J → IsUnit (1 + x)

lemma unitOK_of_nil (h : ∀ x ∈ D.J, IsNilpotent x) : D.UnitOK :=
  fun x hx => (h x hx).isUnit_one_add

lemma F_pow {i x} (hx : x ∈ D.F i) (n : ℕ) :
    x ^ n ∈ D.F (i * n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_succ]
    exact D.F_mul ih hx

lemma F_mul_le (i j) : D.F i * D.F j ≤ D.F (i + j) :=
  Ideal.mul_le.mpr fun _ hx _ => D.F_mul hx

lemma F_dpow_one (n : ℕ) {x} (hx : x ∈ D.J) :
    D.pd n x ∈ D.F n := by
  simpa only [one_mul] using D.F_dpow n le_rfl hx

lemma map_id : D.Map D (.id A) where
  map_F hx := hx
  map_dpow _ _ _ := rfl

end

variable {D : PDFil A} {E : PDFil B} {G : PDFil C}
  {f : A →+* B} {g : B →+* C} {L L' : ℕ∞}

lemma At.mono (h : D.At L) (e : L ≤ L') : D.At L' := fun i hi => h i (e.trans hi)

lemma At.eq_zero (h : D.At L) {i : ℕ} (hi : L ≤ i) {x} (hx : x ∈ D.F i) : x = 0 :=
  Ideal.mem_bot.mp (by rwa [h _ hi] at hx)

lemma At.nil (h : D.At L) (hL : L ≠ ⊤) {x} (hx : x ∈ D.J) : IsNilpotent x :=
  ⟨L.toNat, h.eq_zero (ENat.natCast_toNat hL).ge (by simpa using D.F_pow hx L.toNat)⟩

lemma At.unitOK (h : D.At L) (hL : L ≠ ⊤) : D.UnitOK :=
  D.unitOK_of_nil fun _ => h.nil hL

lemma Map.map_J (h : D.Map E f) {x} : x ∈ D.J → f x ∈ E.J := h.map_F

lemma Map.isDPMorphism (h : D.Map E f) : D.pd.IsDPMorphism E.pd f where
  ideal_comp := Ideal.map_le_iff_le_comap.mpr fun _ => h.map_J
  dpow_comp _ hx := (h.map_dpow _ hx).symm

lemma Map.comp (k : E.Map G g) (h : D.Map E f) : D.Map G (g.comp f) where
  map_F hx := k.map_F (h.map_F hx)
  map_dpow n _ hx := (congrArg g (h.map_dpow n hx)).trans (k.map_dpow n (h.map_J hx))

lemma Map.of_injective (k : E.Map G g) (h : D.Map G (g.comp f))
    (hg : Injective g) (hr : ∀ i x, g x ∈ G.F i → x ∈ E.F i) :
    D.Map E f := by
  have r {i x} (hx : x ∈ D.F i) : f x ∈ E.F i := hr _ _ (h.map_F hx)
  exact ⟨r, fun n _ hx => hg ((h.map_dpow n hx).trans (k.map_dpow n (r hx)).symm)⟩

lemma Map.of_surjective (h : D.Map E f) (k : D.Map G (g.comp f))
    (hs : ∀ i, ∀ y ∈ E.F i, ∃ x ∈ D.F i, f x = y) :
    E.Map G g where
  map_F hy := by
    obtain ⟨x, hx, rfl⟩ := hs _ _ hy
    exact k.map_F hx
  map_dpow n _ hy := by
    obtain ⟨x, hx, rfl⟩ := hs _ _ hy
    rw [← h.map_dpow n hx]
    exact k.map_dpow n hx

/-- Coarse filtration: the PD ideal is placed in every positive step. -/
@[implicit_reducible] def coarse {I : Ideal A} (d : DividedPowers I) : PDFil A where
  F i := if i = 0 then ⊤ else I
  F_zero := rfl
  F_anti := by
    rintro (_|i) j h
    · exact le_top
    · simp [show j ≠ 0 by omega]
  F_mul := by
    rintro i (_|j) x y hx hy
    · exact Ideal.mul_mem_right _ _ hx
    · exact I.mul_mem_left _ hy
  pd := d
  F_dpow := by
    rintro (_|i) x n hi hx
    · omega
    by_cases hn : n = 0
    · simp [hn]
    rw [ite_eq_right (mul_ne_zero (Nat.succ_ne_zero i) hn)]
    exact d.dpow_mem hn hx

section
variable {I : Ideal A} (d : DividedPowers I)

lemma coarse_F (i : ℕ) : (coarse d).F i = if i = 0 then ⊤ else I := rfl

lemma coarse_J : (coarse d).J = I := rfl

lemma coarse_pd : (coarse d).pd = d := rfl

end

lemma map_coarse_iff {I : Ideal B} (d : DividedPowers I) :
    D.Map (coarse d) f ↔ D.pd.IsDPMorphism d f := by
  refine ⟨fun h => h.isDPMorphism, fun h => ⟨?_, fun n _ hx => (h.dpow_comp _ hx).symm⟩⟩
  rintro (_|i) x hx
  · simp
  · exact Ideal.map_le_iff_le_comap.mp h.ideal_comp (D.F_anti (Nat.succ_pos i) hx)

variable (A) in
/-- Trivial PD, discrete filtration. -/
@[implicit_reducible] def trivial : PDFil A := coarse (dividedPowersBot A)

lemma trivial_J : (trivial A).J = ⊥ := rfl

lemma trivial_at : (trivial A).At 1 :=
  ((trivial A).at_coe 1).mpr rfl

lemma trivial_unitOK : (trivial A).UnitOK :=
  trivial_at.unitOK (by simp)

/-- PD compatibility automatic when everything in source J maps to
zero in target and so do its positive divided powers. -/
lemma map_dpow_of_zero (D : PDFil A) (E : PDFil B) (f : A →+* B)
    (h : ∀ x ∈ D.J, f x = 0) (n : ℕ) {x} (hx : x ∈ D.J) :
    f (D.pd n x) = E.pd n (f x) := by
  rw [h x hx]
  cases n with
  | zero => rw [D.pd.dpow_zero hx, map_one, E.pd.dpow_zero (zero_mem _)]
  | succ n =>
    rw [h _ (D.pd.dpow_mem (Nat.succ_ne_zero n) hx), E.pd.dpow_eval_zero (Nat.succ_ne_zero n)]

lemma map_of_zero (h : ∀ x ∈ D.J, f x = 0) : D.Map E f where
  map_F := by
    rintro (_|i) x hx
    · simp
    · rw [h _ (D.F_anti (Nat.succ_pos i) hx)]
      exact zero_mem _
  map_dpow := map_dpow_of_zero _ _ _ h

lemma map_of_bot (h : D.J = ⊥) : D.Map E f :=
  map_of_zero (by rw [h]; simp)

lemma trivial_map (E : PDFil B) (f : A →+* B) : (trivial A).Map E f :=
  map_of_bot trivial_J

end PDFil

namespace Tray.Frame
variable (T : Frame)

/-- Filtered PD structure in degree zero. -/
abbrev toPDFil : PDFil T.deg0 where
  F i := (T.F i).deg0
  F_zero := by rw [T.F_zero]; exact Ideal.ext fun _ => Iff.rfl
  F_anti _ _ h := CDGA.DGIdeal.deg0_mono (T.F_anti h)
  F_mul hx hy := T.F_mul hx hy
  pd := T.pd
  F_dpow := T.F_dpow

variable {T} {S : Frame}

lemma At.pdfil {L} (h : T.At L) : T.toPDFil.At L :=
  fun _ hi => le_bot_iff.mp fun _ hx => Ideal.mem_bot.mpr (GA.Piece.ext (h.eq_zero hi hx))

lemma Hom.pdfil (φ : T.Hom S) : T.toPDFil.Map S.toPDFil φ.f0 :=
  ⟨φ.map_F0, φ.map_dpow⟩

end Tray.Frame

namespace PDFil

variable {A B : Type*} [CommRing A] [CommRing B]
  {D : PDFil A} {E : PDFil B}

/-- Filtered PD compatibility for an isomorphism. -/
structure Iso (D : PDFil A) (E : PDFil B) (e : A ≃+* B) : Prop where
  mem_F {i x} : e x ∈ E.F i ↔ x ∈ D.F i
  dpow (n : ℕ) (x) : e (D.pd n x) = E.pd n (e x)

namespace Iso
variable {e : A ≃+* B} (h : D.Iso E e)
include h

lemma mem_J {x} : e x ∈ E.J ↔ x ∈ D.J := h.mem_F

lemma map : D.Map E e.toRingHom :=
  ⟨fun hx => h.mem_F.mpr hx, fun n x _ => h.dpow n x⟩

lemma symm : E.Iso D e.symm where
  mem_F := by intro i x; rw [← h.mem_F, RingEquiv.apply_symm_apply]
  dpow n y := e.injective (by rw [h.dpow, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply])

lemma at_of {L} (ha : E.At L) : D.At L :=
  fun _ hi => le_bot_iff.mp fun _ hx =>
    Ideal.mem_bot.mpr (e.injective ((ha.eq_zero hi (h.mem_F.mpr hx)).trans (map_zero e).symm))

lemma at_iff {L} : D.At L ↔ E.At L := ⟨h.symm.at_of, h.at_of⟩

lemma unitOK (hu : D.UnitOK) : E.UnitOK := by
  intro y hy
  obtain ⟨x, rfl⟩ := e.surjective y
  simpa using (hu (h.mem_J.mp hy)).map e

end Iso

lemma transfer_ideal {I : Ideal A} {J : Ideal B} {e : A ≃+* B}
    (h : ∀ x, e x ∈ J ↔ x ∈ I) : I.map e = J :=
  le_antisymm
    (Ideal.map_le_iff_le_comap.mpr fun _ hx => (h _).mpr hx)
    (by
      intro y hy
      obtain ⟨x, rfl⟩ := e.surjective y
      exact Ideal.mem_map_of_mem e ((h _).mp hy))

/-! ## Tray in degree zero -/

variable (D)

@[implicit_reducible] def onlyIdeal (i : ℕ) : (CDGA.only A).DGIdeal where
  __ := (D.F i).toAddSubgroup
  mul_mem_left' x _ := (D.F i).mul_mem_left x
  mul_mem_right' x _ := (D.F i).mul_mem_right x
  sign_mem' hx := hx
  d_mem' _ := (D.F i).zero_mem

lemma onlyIdeal_compat (i) : (D.F i).map (GA.onlyEquiv A) = (D.onlyIdeal i).deg0 :=
  transfer_ideal fun _ => Iff.rfl

/-- Turn into a frame concentrated in degree zero. -/
@[implicit_reducible] def onlyFrame : Tray.Frame where
  toCDGA := CDGA.only A
  nonneg := GA.only_nonneg A
  F := D.onlyIdeal
  F_zero := top_unique fun x _ => show x ∈ D.F 0 by simp
  F_anti _ _ h := fun _ hx => D.F_anti h hx
  F_mul hx hy := D.F_mul hx hy
  deg_F {i x} hx := by
    change x ∈ D.F i
    rcases (GA.mem_only_deg A x i).mp hx with hi | rfl
    · simp [show i = 0 by omega]
    · exact zero_mem _
  shadow x := ⟨GA.onlyEquiv A x, by simp⟩
  pd := D.pd.ofRingEquiv (D.onlyIdeal_compat 1)
  F_dpow n hi hx := D.F_dpow n hi hx
  d_dpow _ _ _ := (smul_zero _).symm

/-- Degree zero identification. -/
abbrev onlyEquiv : A ≃+* D.onlyFrame.deg0 := GA.onlyEquiv A

lemma onlyIso : D.Iso D.onlyFrame.toPDFil D.onlyEquiv :=
  ⟨Iff.rfl, fun _ _ => rfl⟩

@[simp] lemma onlyFrame_d : D.onlyFrame.d = 0 := rfl

@[simp] lemma onlyFrame_sign : D.onlyFrame.sign = .id _ := rfl

lemma onlyFrame_deg (x : A) (i) :
    x ∈ D.onlyFrame.deg i ↔ i = 0 ∨ x = 0 := GA.mem_only_deg A x i

lemma onlyFrame_F (x : A) (i) : x ∈ D.onlyFrame.F i ↔ x ∈ D.F i := Iff.rfl

@[simp] lemma onlyEquiv_val (x : A) : (D.onlyEquiv x : D.onlyFrame) = x := rfl

@[simp] lemma onlyEquiv_symm_apply (x : D.onlyFrame.deg0) :
    D.onlyEquiv.symm x = (x : D.onlyFrame) := rfl

@[simp] lemma onlyFrame_pd_val (n : ℕ) (x : D.onlyFrame.deg0) :
    (D.onlyFrame.pd n x : D.onlyFrame) = D.pd n (D.onlyEquiv.symm x) := rfl

@[simp] lemma onlyFrame_at (L) : D.onlyFrame.At L ↔ D.At L := by
  refine ⟨fun h => D.onlyIso.at_of h.pdfil, fun h i hi => le_bot_iff.mp ?_⟩
  exact fun x hx => CDGA.DGIdeal.mem_bot.mpr (h.eq_zero hi hx)

/-- Promote a ring map to a frame map out of `D.onlyFrame`. -/
def onlyFrameLift {T : Tray.Frame} (f : A →+* T.deg0)
    (hm : D.Map T.toPDFil f) (hd : ∀ x, T.d (f x) = 0) :
    D.onlyFrame.Hom T where
  toGA := GA.onlyLift f
  map_d x := (map_zero _).trans (hd x).symm
  map_F hx := hm.map_F hx
  map_dpow n _ hx := hm.map_dpow n hx

section
variable {T : Tray.Frame} (f : A →+* T.deg0)
    (hm : D.Map T.toPDFil f) (hd : ∀ x, T.d (f x) = 0)

@[simp] lemma onlyFrameLift_f (x : D.onlyFrame) :
    (D.onlyFrameLift f hm hd).f x = f x := rfl

@[simp] lemma onlyFrameLift_f0 (x : D.onlyFrame.deg0) :
    (D.onlyFrameLift f hm hd).f0 x = f (D.onlyEquiv.symm x) := rfl

end

variable {D}

/-- Functoriality. -/
def onlyFrameMap (f : A →+* B) (hm : D.Map E f) :
    D.onlyFrame.Hom E.onlyFrame :=
  D.onlyFrameLift _ (E.onlyIso.map.comp hm) (fun _ => rfl)

@[simp] lemma onlyFrameMap_f (f : A →+* B) (hm : D.Map E f) (x : D.onlyFrame) :
    (onlyFrameMap f hm).f x = f x := rfl

@[simp] lemma onlyFrameMap_f0 (f : A →+* B) (hm : D.Map E f) (x : D.onlyFrame.deg0) :
    (onlyFrameMap f hm).f0 x = E.onlyEquiv (f (D.onlyEquiv.symm x)) := rfl

end PDFil

universe u v

namespace PDFil
section
variable (P : PLRing.{u,u}) (D : PDFil P.A)

/-- Transport log structure to degree zero. -/
abbrev onlyLog : Prelog D.onlyFrame.deg0 :=
  P.log.push D.onlyEquiv.toRingHom

def toLog : P.Hom (D.onlyLog P).bundle :=
  (P.log.pushHom _).bundle

lemma toLog_isIso : (D.toLog P).IsIso :=
  ⟨D.onlyEquiv.bijective, Function.bijective_id⟩

variable (hu : D.UnitOK) (hp : P.log.IsLog) (hc : IsCancelMul P.M)

/-- A tray concentrated in degree zero. -/
abbrev only : Tray where
  toFrame := D.onlyFrame
  unitOK := D.onlyIso.unitOK hu
  log := D.onlyLog P
  isLog := (D.toLog_isIso P).isLog hp
  cancel := hc
  dlog _ := 0
  dlog_mem _ := zero_mem _
  d_dlog _ := map_zero _
  dlog_mul _ _ := (add_zero _).symm
  d_α _ := (smul_zero _).symm

/-- Given log ring identifies with src. -/
def onlySrc : P.Hom (D.only P hu hp hc).src :=
  D.toLog P

lemma onlySrc_isIso : (D.onlySrc P hu hp hc).IsIso := D.toLog_isIso P

@[simp] lemma onlySrc_ring :
    (D.onlySrc P hu hp hc).ring = D.onlyEquiv.toRingHom := rfl

@[simp] lemma onlySrc_map :
    (D.onlySrc P hu hp hc).map = MonoidHom.id _ := rfl

variable {T : Tray}

/-- Lift the assumptions `D.Map` and horizontality to a map out of
the degree-zero tray. -/
def onlyLift (f : P.Hom T.src) (hm : D.Map T.toPDFil f.ring)
    (hd : ∀ x, T.d (f.ring x) = 0) (hl : ∀ m, T.dlog (f.map m) = 0) :
    (D.only P hu hp hc).Hom T where
  toFrame := D.onlyFrameLift _ hm hd
  log := ⟨f.map, f.comm⟩
  map_dlog m := (map_zero _).trans (hl m).symm

section
variable (f : P.Hom T.src) (hm : D.Map T.toPDFil f.ring)
    (hd : ∀ x, T.d (f.ring x) = 0) (hl : ∀ m, T.dlog (f.map m) = 0)

@[simp] lemma onlyLift_toFrame :
    (D.onlyLift P hu hp hc f hm hd hl).toFrame = D.onlyFrameLift _ hm hd := rfl

@[simp] lemma onlyLift_map :
    (D.onlyLift P hu hp hc f hm hd hl).map = f.map := rfl

@[simp] lemma onlyLift_src :
    (D.onlyLift P hu hp hc f hm hd hl).src.comp (D.onlySrc P hu hp hc) = f := rfl

end

lemma only_ext {φ ψ : (D.only P hu hp hc).Hom T}
    (e : φ.src.comp (D.onlySrc P hu hp hc) = ψ.src.comp (D.onlySrc P hu hp hc)) :
    φ = ψ :=
  Tray.Hom.ext
    (fun x => congrArg GA.Piece.val (PLRing.Hom.congr_ring e (show P.A from x)))
    (fun m => PLRing.Hom.congr_map e (show P.M from m))

lemma onlyLift_iff (f : P.Hom T.src) :
    (∃ φ : (D.only P hu hp hc).Hom T, φ.src.comp (D.onlySrc P hu hp hc) = f) ↔
      D.Map T.toPDFil f.ring ∧ (∀ x, T.d (f.ring x) = 0) ∧
        (∀ m, T.dlog (f.map m) = 0) := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.pdfil.comp D.onlyIso.map,
      fun x => (φ.map_d x).symm.trans (map_zero _),
      fun m => (φ.map_dlog m).symm.trans (map_zero _)⟩
  · rintro ⟨hm, hd, hl⟩
    exact ⟨D.onlyLift P hu hp hc f hm hd hl, rfl⟩

end

section
variable {P : PLRing.{u,u}} {Q : PLRing.{v,v}}
    {D : PDFil P.A} {E : PDFil Q.A}
    {hu : D.UnitOK} {hp : P.log.IsLog} {hc : IsCancelMul P.M}
    {hu' : E.UnitOK} {hq : Q.log.IsLog} {hc' : IsCancelMul Q.M}
    (f : P.Hom Q) (hm : D.Map E f.ring)

/-- Functoriality. Parameters implicit (including the unit/log hypotheses;
give expected type to infer). -/
def onlyMap (hm : D.Map E f.ring) :
    (D.only P hu hp hc).Hom (E.only Q hu' hq hc') :=
  D.onlyLift P hu hp hc ((E.onlySrc Q hu' hq hc').comp f)
    (E.onlyIso.map.comp hm) (fun _ => rfl) (fun _ => rfl)

local notation "φ" =>
  (onlyMap f hm : Tray.Hom (D.only P hu hp hc) (E.only Q hu' hq hc'))

@[simp] lemma onlyMap_toFrame : (φ).toFrame = onlyFrameMap _ hm := rfl

@[simp] lemma onlyMap_map : (φ).map = f.map := rfl

@[simp] lemma onlyMap_src :
    (φ).src.comp (D.onlySrc P hu hp hc) = (E.onlySrc Q hu' hq hc').comp f := rfl

lemma onlyMap_isIso (hi : f.IsIso)
    (h : D.Iso E (f.ringEquiv hi)) : (φ).IsIso := by
  refine Tray.Hom.isIso (σ := onlyMap (f.symm hi) h.symm.map) ?_ ?_
  · exact Tray.Hom.ext
      (fun x => f.symm_ring_apply hi x)
      (fun m => f.symm_map_apply hi m)
  · exact Tray.Hom.ext
      (fun x => f.ring_symm_apply hi x)
      (fun m => f.map_symm_apply hi m)

end
end PDFil

end OAI.NumberTheory.Transcendence
