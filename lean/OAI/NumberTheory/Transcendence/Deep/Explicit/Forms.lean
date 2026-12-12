module

public import OAI.NumberTheory.Transcendence.Deep.Explicit.PDRel
public import OAI.NumberTheory.Transcendence.Deep.TraySh.Omega

/-!
# PD differential forms as filtered tray

For a PD log map R→A, with filtered R but no filtration given on A besides
the PD ideal J, we construct the tray of PD differential forms.
Use the PD power filtration plus the given base filtration on coefficients,
then add form degree (`Mixed`, `piece`); we show stability under d and PD.

We require A cancellative log, J in the radical (Jacobson). Such a map is
a `PDArrow`. The key universal property is `lift` + `hom_ext`:
to construct a map out of the tray one need only give a PD map out of A
that respects filtration and lands in horizontals on restriction to R.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tray

universe u

structure PDArrow (R : PLRing) (A : PLRing.{u,u}) where
  base : PDFil R.A
  f : R.Hom A
  J : Ideal A.A
  pd : DividedPowers J
  compat : base.pd.IsDPMorphism pd f.ring
  unitOK : ∀ ⦃x⦄, x ∈ J → IsUnit (1 + x)
  isLog : A.log.IsLog
  cancel : IsCancelMul A.M

namespace PDArrow

variable {R : PLRing} {A : PLRing.{u,u}} (p : PDArrow R A)

/-- The usual PD differential forms. -/
abbrev D : Diff A.log := Diff.pdRel p.f.log p.pd

/-! ## The PD power filtration on A with base -/

/-- Least multiplicative filtration with γ_n(J) in step n,
and respecting the base. -/
inductive Step : ℕ → A.A → Prop where
  | all (x) : Step 0 x
  | gamma (n) {x} (hx : x ∈ p.J) : Step n (p.pd n x)
  | base {i r} (hr : r ∈ p.base.F i) : Step i (p.f.ring r)
  | anti {i j x} (e : i ≤ j) (hx : Step j x) : Step i x
  | add {i x y} (hx : Step i x) (hy : Step i y) : Step i (x+y)
  | mul {i j x y} (hx : Step i x) (hy : Step j y) : Step (i+j) (x*y)

namespace Step

variable {p} {i : ℕ} {x : A.A}

lemma maps {S : Type*} [CommRing S] {E : PDFil S} {g : A.A →+* S}
    (hg : p.pd.IsDPMorphism E.pd g)
    (hb : p.base.Map E (g.comp p.f.ring)) (hx : p.Step i x) :
    g x ∈ E.F i := by
  induction hx with
  | all => simp
  | gamma n hx =>
    rw [← hg.dpow_comp _ hx]
    exact E.F_dpow_one n (Ideal.map_le_iff_le_comap.mp hg.ideal_comp hx)
  | base hr => exact hb.map_F hr
  | anti e _ ih => exact E.F_anti e ih
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | mul _ _ a b => rw [map_mul]; exact E.F_mul a b

lemma mem_J (hx : p.Step i x) (hi : 1 ≤ i) : x ∈ p.J :=
  have h := (anti hi hx).maps (PDFil.coarse p.pd).map_id.isDPMorphism
    ((PDFil.map_coarse_iff _).mpr p.compat)
  h

lemma one : p.Step 1 x ↔ x ∈ p.J :=
  ⟨fun h => h.mem_J le_rfl, fun h => (p.pd.dpow_one h) ▸ gamma 1 h⟩

lemma mul_left (c) (hx : p.Step i x) : p.Step i (c*x) := by simpa using mul (all c) hx

end Step

def step (i : ℕ) : Ideal A.A where
  carrier := {x | p.Step i x}
  zero_mem' := show p.Step i 0 by
    rw [← map_zero p.f.ring]
    exact .base (zero_mem _)
  add_mem' := Step.add
  smul_mem' c := Step.mul_left c

lemma mem_step {i x} : x ∈ p.step i ↔ p.Step i x := Iff.rfl

lemma step_one : p.step 1 = p.J := Ideal.ext fun _ => Step.one

namespace Step

variable {p} {i : ℕ} {x : A.A}

lemma pow (hx : p.Step i x) (n : ℕ) : p.Step (i*n) (x^n) := by
  induction n with
  | zero => exact all _
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact mul ih hx

lemma dpow (hx : p.Step i x) (hi : 1 ≤ i) (n : ℕ) : p.Step (i*n) (p.pd n x) := by
  induction hx generalizing n with
  | all => omega
  | gamma k hx =>
    rw [p.pd.dpow_comp (by omega) hx, mul_comm k n]
    exact mul_left _ (gamma _ hx)
  | base hr =>
    rw [p.compat.dpow_comp _ (p.base.F_anti hi hr)]
    exact base (p.base.F_dpow n hi hr)
  | anti e _ ih => exact anti (Nat.mul_le_mul_right n e) (ih (hi.trans e) n)
  | @add k x y a b u v =>
    rw [p.pd.dpow_add (a.mem_J hi) (b.mem_J hi), ← mem_step]
    refine sum_mem fun i h => ?_
    rw [← Finset.mem_antidiagonal.mp h, mul_add]
    exact mul (u hi _) (v hi _)
  | @mul k j x y a b u v =>
    have : 1 ≤ j ∨ 1 ≤ k := by omega
    rcases this with hj | hk
    · rw [p.pd.dpow_mul (b.mem_J hj), add_mul]
      exact mul (a.pow n) (v hj n)
    · rw [mul_comm x y, add_comm k j, p.pd.dpow_mul (a.mem_J hk), add_mul]
      exact mul (b.pow n) (u hk n)

end Step

/-! ## Mixed filtration -/

/-- Coefficient step plus form degree. -/
inductive Mixed (k : ℕ) : p.D.cdga → Prop where
  | basic {i j : ℕ} {x : A.A} {y : p.D.cdga} (h : k ≤ i+j)
      (a : p.Step i x) (b : y ∈ p.D.cdga.deg j) :
      Mixed k (p.D.base x • y)
  | add {y z} (a : Mixed k y) (b : Mixed k z) : Mixed k (y+z)

namespace Mixed

variable {p} {k l : ℕ} {x y : p.D.cdga}

lemma anti (e : l ≤ k) (m : p.Mixed k x) : p.Mixed l x := by
  induction m with
  | basic h a b => exact basic (e.trans h) a b
  | add _ _ u v => exact add u v

lemma mul (m : p.Mixed k x) (n : p.Mixed l y) : p.Mixed (k+l) (x*y) := by
  induction m with
  | add _ _ u v => rw [add_mul]; exact add u v
  | @basic i j _ _ h a b =>
    induction n with
    | add _ _ u v => rw [mul_add]; exact add u v
    | @basic i' j' _ _ h' a' b' =>
      rw [smul_mul_assoc, mul_smul_comm, ← mul_smul, ← map_mul]
      exact basic (j := j+j') (by omega) (a.mul a')
        (by rw [Nat.cast_add]; exact p.D.cdga.mul_mem b b')

lemma deg (hx : x ∈ p.D.cdga.deg k) : p.Mixed k x := by
  simpa using basic (k := k) (by omega) (.all 1) hx

lemma zero : p.Mixed k 0 := deg (zero_mem _)

lemma stupid (hx : x ∈ p.D.cdga.stupid k) : p.Mixed k x :=
  p.D.cdga.stupid_induction hx
    (fun j hj _ hx => anti (show k ≤ j.toNat by omega) (deg (by rwa [Int.toNat_of_nonneg (by omega)])))
    (fun _ _ => add)

lemma all (x) : p.Mixed 0 x := stupid (p.D.cdga_graded.mem_stupid_zero p.D.cdga_nonneg x)

lemma mul_right (m : p.Mixed k x) (y) : p.Mixed k (x*y) := m.mul (all y)

lemma mul_left (x) (m : p.Mixed k y) : p.Mixed k (x*y) := anti (by omega) ((all x).mul m)

lemma sign (m : p.Mixed k x) : p.Mixed k (p.D.cdga.sign x) := by
  induction m with
  | basic h a b =>
    rw [GA.deg0_smul, map_mul, GA.sign_deg0]
    exact basic h a (p.D.cdga.sign_mem b)
  | add _ _ u v => rw [map_add]; exact add u v

lemma proj (m : p.Mixed k x) (j : ℤ) : p.Mixed k (p.D.cdga_graded.proj j x) := by
  induction m with
  | basic h a b =>
    rw [GA.Graded.proj_smul, GA.Graded.proj_single _ b]
    split
    · exact basic h a b
    · rw [smul_zero]; exact zero
  | add _ _ u v => rw [map_add]; exact add u v

lemma piece {j : ℕ} {P : p.D.cdga → Prop}
    (basic : ∀ x, p.Step (k-j) x → ∀ y ∈ p.D.cdga.deg j, P (p.D.base x • y))
    (add : ∀ x y, P x → P y → P (x+y))
    (m : p.Mixed k x) (hx : x ∈ p.D.cdga.deg j) : P x := by
  rw [← p.D.cdga_graded.proj_of_mem hx]
  clear hx
  induction m with
  | @basic i j' _ _ h a b =>
    rw [GA.Graded.proj_smul, GA.Graded.proj_single _ b]
    split
    · obtain rfl : j' = j := by omega
      exact basic _ (a.anti (by omega)) _ b
    · rw [smul_zero]; simpa using basic _ (zero_mem (p.step _)) 0 (zero_mem _)
  | add _ _ u v => rw [map_add]; exact add _ _ u v

lemma coeff {z} (h : p.Step k z) : p.Mixed k (p.D.of z) := by
  simpa only [GA.deg0_smul, mul_one, Diff.coe_base, add_zero] using basic (j := 0) le_rfl h p.D.cdga.one_mem

lemma mem {z} : p.Mixed k (p.D.of z) ↔ p.Step k z := by
  refine ⟨fun m => ?_, coeff⟩
  suffices h : ∃ u, p.Step k u ∧ p.D.of u = p.D.of z from
    h.elim fun _ t => (p.D.of_injective t.2) ▸ t.1
  refine piece (P := fun w => ∃ u, p.Step k u ∧ p.D.of u = w)
    (j := 0) ?_ ?_ m (p.D.of_mem z)
  · intro x hx y hy
    obtain ⟨v, hv⟩ := p.D.base.surjective ⟨y, hy⟩
    obtain rfl : p.D.of v = y := congrArg GA.Piece.val hv
    exact ⟨_,hx.mul (.all v),map_mul _ _ _⟩
  · rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,hx.add hy,map_add _ _ _⟩

end Mixed

lemma Dx_gamma (k : ℕ) {x} (hx : x ∈ p.J) :
    p.D.Dx (p.pd (k+1) x) = p.D.of (p.pd k x) * p.D.Dx x := by
  have h := p.D.Dx_chain (.mk (k+2) hx)
  rw [Fin.sum_univ_one] at h
  exact h

lemma Dx_base (r) : p.D.Dx (p.f.ring r) = 0 :=
  (p.D.Dx_eq_zero _).mpr (Diff.PD.dx _ _ r)

lemma d_base (r) : p.D.cdga.d (p.D.of (p.f.ring r)) = 0 :=
  (p.D.d_of _).trans (p.Dx_base r)

lemma dlog_base (m) : p.D.Dlog (p.f.map m) = 0 :=
  (p.D.Dlog_eq_zero _).mpr (Diff.PD.dlog _ _ m)

lemma Step.Dx {p : PDArrow R A} {k z} (a : p.Step k z) : p.Mixed k (p.D.Dx z) := by
  induction a with
  | all => exact .all _
  | gamma k hx =>
    cases k with
    | zero => exact .all _
    | succ k =>
      rw [Dx_gamma p k hx]
      exact .basic (j := 1) le_rfl (.gamma k hx) (p.D.Dx_mem _)
  | base => rw [Dx_base]; exact .zero
  | anti e _ ih => exact ih.anti e
  | add _ _ u v => rw [map_add]; exact u.add v
  | mul a b u v =>
    rw [Diff.Dx_mul]
    refine .add (.mul (.coeff a) v) ?_
    rw [add_comm]; exact .mul (.coeff b) u

lemma Mixed.d {p : PDArrow R A} {k x} (m : p.Mixed k x) : p.Mixed k (p.D.cdga.d x) := by
  induction m with
  | @basic i j x y h a b =>
    rw [GA.deg0_smul, Diff.coe_base, CDGA.d_mul, Diff.d_of, Diff.sign_of]
    exact .add (.anti h (.mul a.Dx (.deg b))) (.basic (j := j+1) (by omega) a
      (by rw [Nat.cast_add]; exact p.D.cdga.d_mem b))
  | add _ _ u v => rw [map_add]; exact u.add v

/-! ## Tray -/

@[implicit_reducible]
def F (k : ℕ) : p.D.cdga.DGIdeal where
  carrier := {x | p.Mixed k x}
  zero_mem' := Mixed.zero
  add_mem' := Mixed.add
  neg_mem' m := by rw [← neg_one_mul]; exact Mixed.mul_left _ m
  mul_mem_left' x := Mixed.mul_left x
  mul_mem_right' y _ m := Mixed.mul_right m y
  sign_mem' := Mixed.sign
  d_mem' := Mixed.d

lemma mem_F {i x} : p.D.base x ∈ (p.F i).deg0 ↔ p.Step i x := Mixed.mem

lemma J_compat : p.J.map p.D.base = (p.F 1).deg0 :=
  PDFil.transfer_ideal fun _ => p.mem_F.trans Step.one

abbrev formsPD : DividedPowers (p.F 1).deg0 := p.pd.ofRingEquiv p.J_compat

lemma formsPD_base (k) (x) : p.formsPD k (p.D.base x) = p.D.base (p.pd k x) := by
  rw [formsPD, DividedPowers.ofRingEquiv_dpow, RingEquiv.symm_apply_apply]

/-- PD differential forms. -/
@[implicit_reducible]
def forms : Tray where
  toCDGA := p.D.cdga
  nonneg := p.D.cdga_nonneg
  F := p.F
  F_zero := top_unique fun _ _ => Mixed.all _
  F_anti _ _ e := fun _ => Mixed.anti e
  F_mul := Mixed.mul
  deg_F := Mixed.deg
  shadow x := ⟨⟨_, p.D.cdga_graded.proj_mem 0 x⟩, Mixed.stupid
    (p.D.cdga_graded.sub_proj_std (p.D.cdga_graded.mem_stupid_zero p.D.cdga_nonneg x))⟩
  pd := p.formsPD
  F_dpow {i x} n hi hx := by
    obtain ⟨z,rfl⟩ := p.D.base.surjective x
    rw [formsPD_base, mem_F]
    exact (p.mem_F.mp hx).dpow hi n
  d_dpow n {x} hx := by
    obtain ⟨z,rfl⟩ := p.D.base.surjective x
    rw [formsPD_base, formsPD_base, Diff.coe_base, Diff.coe_base, Diff.d_of, Diff.d_of]
    exact p.Dx_gamma n (Step.one.mp (p.mem_F.mp hx))
  unitOK := by
    intro x hx
    obtain ⟨z,rfl⟩ := p.D.base.surjective x
    simpa using (p.unitOK (Step.one.mp (p.mem_F.mp hx))).map p.D.base
  log := A.log.push p.D.base.toRingHom
  isLog := (Diff.AllowsBase.incl_iso_aux p.D).isLog p.isLog
  cancel := p.cancel
  dlog := p.D.Dlog
  dlog_mem := p.D.Dlog_mem
  d_dlog := p.D.d_Dlog
  dlog_mul := p.D.Dlog_mul
  d_α m := (p.D.d_of _).trans (p.D.Dx_α m)

lemma forms_cdga : p.forms.toCDGA = p.D.cdga := rfl

lemma mixed {k x} : x ∈ p.forms.F k ↔ p.Mixed k x := Iff.rfl

lemma graded : p.forms.Graded := p.D.cdga_graded

lemma homogeneous (k) : (p.forms.F k).Homogeneous p.graded :=
  fun _ => Mixed.proj

/-- Identification in degree zero. -/
def coeff : A.Hom p.forms.src := (A.log.pushHom p.D.base.toRingHom).bundle

lemma coeff_iso : p.coeff.IsIso := Diff.AllowsBase.incl_iso_aux _

lemma coeff_ring : p.coeff.ring = p.D.base.toRingHom := rfl

lemma coeff_map : p.coeff.map = MonoidHom.id _ := rfl

lemma coeff_step {k x} : p.coeff.ring x ∈ p.forms.toPDFil.F k ↔ p.Step k x :=
  p.mem_F

lemma coeff_mem {x} : p.coeff.ring x ∈ p.forms.J ↔ x ∈ p.J :=
  p.coeff_step.trans Step.one

lemma coeff_dpow (k x) : p.forms.pd k (p.coeff.ring x) = p.coeff.ring (p.pd k x) :=
  p.formsPD_base k x

lemma coeff_pd : p.pd.IsDPMorphism p.forms.pd p.coeff.ring where
  ideal_comp := Ideal.map_le_iff_le_comap.mpr fun _ => p.coeff_mem.mpr
  dpow_comp _ _ := p.coeff_dpow _ _

/-- Explicitly, filtration k in degree j. -/
lemma piece (k j : ℕ) :
    (p.forms.F k).piece j = p.forms.toPDFil.F (k-j) •
      (⊤ : Submodule p.forms.deg0 (p.forms.Piece j)) := by
  apply le_antisymm
  · intro z hz
    suffices h : ∃ u ∈ p.forms.toPDFil.F (k-j) • (⊤ : Submodule p.forms.deg0 (p.forms.Piece j)),
        u.val = z.val from h.elim fun _ t => GA.Piece.ext t.2 ▸ t.1
    refine Mixed.piece (P := fun y => ∃ u ∈ _, (u : p.forms.Piece j).val = y) ?_ ?_
      (p.mixed.mp ((p.forms.F k).mem_piece.mp hz)) z.property
    · intro x hx y hy
      exact ⟨p.coeff.ring x • (⟨y,hy⟩ : p.forms.Piece j),
        Submodule.smul_mem_smul (p.coeff_step.mpr hx) trivial, rfl⟩
    · rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩; exact ⟨u+v,add_mem hu hv,rfl⟩
  · exact Submodule.smul_le.mpr fun _ ha b _ => (p.forms.F k).mem_piece.mpr
      (p.forms.F_anti (show k ≤ k-j+j by omega) (p.forms.F_mul ha (p.forms.deg_F b.property)))

/-! ## Universal property -/

variable {T : Tray}

structure Valid (g : A.Hom T.src) : Prop where
  pd : p.pd.IsDPMorphism T.pd g.ring
  fil : p.base.Map T.toPDFil (g.comp p.f).ring
  dx (r) : T.d ((g.comp p.f).ring r) = 0
  dlog (m) : T.dlog ((g.comp p.f).map m) = 0

lemma valid_coeff : p.Valid p.coeff where
  pd := p.coeff_pd
  fil := {
    map_F hx := p.coeff_step.mpr (.base hx)
    map_dpow _ _ hx := ((p.coeff_pd.comp _ p.compat).dpow_comp _ hx).symm
  }
  dx := p.d_base
  dlog := p.dlog_base

lemma Valid.map {T' : Tray} {p : PDArrow R A} {g : A.Hom T.src} (h : p.Valid g) (φ : T.Hom T') :
    p.Valid (φ.src.comp g) where
  pd := φ.pdfil.isDPMorphism.comp _ h.pd
  fil := φ.pdfil.comp h.fil
  dx r := (φ.map_d _).symm.trans ((congrArg φ.f (h.dx r)).trans (map_zero _))
  dlog m := (φ.map_dlog _).symm.trans ((congrArg φ.f (h.dlog m)).trans (map_zero _))

lemma hom_ext {φ ψ : p.forms.Hom T}
    (e : φ.src.comp p.coeff = ψ.src.comp p.coeff) : φ = ψ := by
  have log (m) : φ.map m = ψ.map m := PLRing.Hom.congr_map e m
  have w : φ.toCDGA = ψ.toCDGA := p.D.hom_ext
    (fun x => congrArg GA.Piece.val (PLRing.Hom.congr_ring e x))
    (fun m => (φ.map_dlog m).trans ((congrArg T.dlog (log m)).trans (ψ.map_dlog m).symm))
  exact Hom.ext (fun x => congrArg (fun f => f.f x) w) log

variable (g : A.Hom T.src) (h : p.Valid g)

include h in
lemma isMap :
    p.D.IsMap T.toCDGA (T.incl0.comp g.ring) (fun m => T.dlog (g.map m)) where
  mem x := (show T.deg0 from g.ring x).property
  log_mem _ := T.dlog_mem _
  closed _ := T.d_dlog _
  log_mul _ _ := by rw [map_mul, T.dlog_mul]
  α m := by rw [RingHom.comp_apply, ← g.comm]; exact T.d_α _
  const := by rintro _ ⟨r,rfl⟩; exact h.dx r
  logConst := by rintro _ ⟨m,rfl⟩; exact h.dlog m
  chain := Diff.PD.chain p.pd (g := g.ring) (fun x => T.d (g.ring x))
    (by simp) (by simp) (fun k _ hx => by
      rw [← h.pd.dpow_comp _ hx, ← h.pd.dpow_comp _ hx]
      exact T.d_dpow k (Ideal.map_le_iff_le_comap.mp h.pd.ideal_comp hx))

lemma isMap_coeff (x) :
    (p.isMap g h).lift.f0 (p.coeff.ring x) = g.ring x :=
  GA.Piece.ext ((p.isMap g h).lift_of x)

lemma isMap_mixed {k x} (m : p.Mixed k x) : (p.isMap g h).lift.f x ∈ T.F k := by
  induction m with
  | basic ht a b =>
    rw [GA.deg0_smul, Diff.coe_base, map_mul, Diff.IsMap.lift_of]
    exact T.F_anti ht (T.F_mul (a.maps h.pd h.fil)
      (T.deg_F ((p.isMap g h).lift.map_mem b)))
  | add _ _ u v => rw [map_add]; exact add_mem u v

/-- Universal property. -/
def lift : p.forms.Hom T where
  toCDGA := (p.isMap g h).lift
  map_F := p.isMap_mixed g h
  map_dpow n {x} hx := by
    obtain ⟨z,rfl⟩ := p.coeff_iso.ring_bijective.surjective x
    rw [coeff_dpow, isMap_coeff p g h, isMap_coeff p g h]
    exact (h.pd.dpow_comp _ (p.coeff_mem.mp hx)).symm
  log := ⟨g.map, fun m => (g.comm m).trans (p.isMap_coeff g h _).symm⟩
  map_dlog := (p.isMap g h).lift_Dlog

lemma lift_coeff : (p.lift g h).src.comp p.coeff = g :=
  PLRing.Hom.ext (RingHom.ext (p.isMap_coeff g h)) rfl

lemma valid_iff :
    p.Valid g ↔ ∃ φ : p.forms.Hom T, φ.src.comp p.coeff = g := by
  constructor
  · intro hv; exact ⟨_,p.lift_coeff g hv⟩
  · rintro ⟨φ,rfl⟩; exact p.valid_coeff.map φ

end PDArrow
end OAI.NumberTheory.Transcendence.Tray
