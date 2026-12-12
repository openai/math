module

public import OAI.NumberTheory.Transcendence.Deep.Tray.PDFil
public import OAI.NumberTheory.Transcendence.Deep.Integral.Roots
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Augment
import OAI.NumberTheory.Transcendence.Deep.Integral.PDTools

@[expose] public section
noncomputable section

open Function

namespace OAI.NumberTheory.Transcendence.Deep.PM

/-- Period evaluation cutoff. -/
inductive Cut
  | fine (L : ℕ∞)
  | coarse

namespace Cut

/-- Corresponding length. -/
abbrev len : Cut → ℕ∞
  | .fine L => L
  | .coarse => ⊤

/--
Index order. A transition to a lower index may decrease length, or may
coarsen when the length is already infinite.
-/
instance : PartialOrder Cut where
  le s t := s.len ≤ t.len ∧ (t = coarse → s = coarse)
  le_refl _ := ⟨le_rfl, id⟩
  le_trans _ _ _ h k := ⟨h.1.trans k.1, h.2 ∘ k.2⟩
  le_antisymm := by
    rintro (L|_) (L'|_) h k
    · exact congrArg fine (le_antisymm h.1 k.1)
    · exact h.2 rfl
    · exact (k.2 rfl).symm
    · rfl

variable {s t : Cut} {L K : ℕ∞}

lemma len_mono : Monotone len := fun _ _ h => h.1

@[simp] lemma len_fine : (fine L).len = L := rfl
@[simp] lemma len_coarse : coarse.len = ⊤ := rfl

@[simp] lemma le_fine : s ≤ fine L ↔ s.len ≤ L :=
  ⟨fun h => h.1, fun h => ⟨h, nofun⟩⟩

lemma fine_mono : Monotone fine := fun _ _ h => le_fine.mpr h

lemma coarsen : coarse ≤ fine ⊤ := le_fine.mpr le_rfl

@[simp] lemma le_coarse : s ≤ coarse ↔ s = coarse :=
  ⟨fun h => h.2 rfl, Eq.le⟩

end Cut

open Cut

/-! ## Filtrations -/

section Ring

variable (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] [FontaineBase p R]
variable (L : ℕ∞) (s : Cut) (n : ℕ)

@[implicit_reducible]
def fineFil : PDFil (PD p R L n) where
  F := PD.fil p R L n
  F_zero := PD.fil_zero ..
  F_anti _ _ h := PD.fil_anti h
  F_mul := PD.mul_fil
  pd := PD.dp p R L n
  F_dpow i hi hx := by rw [mul_comm]; exact PD.dp_fil hi hx i

@[implicit_reducible]
def filtration : PDFil (PD p R s.len n) :=
  match s with
  | .fine L => fineFil p R L n
  | .coarse => .coarse (PD.dpJ p R ⊤ n)

lemma filtration_at : (filtration p R s n).At s.len := by
  cases s
  · exact fun _ hi => PD.fil_bot hi
  · exact PDFil.at_top _

lemma filtration_unitOK : (filtration p R s n).UnitOK := by
  cases s
  · exact fun _ => PD.fil_unit
  · exact fun _ => PD.one_add_unit

lemma relax :
    (fineFil p R s.len n).Map (filtration p R s n) (.id _) := by
  cases s
  · exact PDFil.map_id _
  · refine ⟨?_, fun i _ hx => PD.dp_eq _ _ hx i⟩
    rintro (_|i) x hx
    · simp
    · exact PD.fil_J p R ⊤ n (PD.fil_anti (Nat.succ_pos i) hx)

variable {p R s n}
variable {S : Type*} [CommRing S] [FontaineBase p S]

lemma map_filtration (f : R →+* S) :
    (filtration p R s n).Map (filtration p S s n) (PD.map p s.len n f) := by
  cases s
  · exact ⟨fun hx => PD.map_fil f hx,
      fun _ _ hx => ((PD.map_dp p _ _ f).dpow_comp _ hx).symm⟩
  · exact (PDFil.map_coarse_iff ..).mpr (PD.map_dpJ p _ _ f)

lemma lower_filtration {t : Cut} {m : ℕ} (k : t ≤ s) (h : m ≤ n) :
    (filtration p R s n).Map (filtration p R t m)
      (PD.lower (len_mono k) (by exact_mod_cast h)) := by
  cases s
  · refine (relax p R t m).comp (f := PD.lower _ _) ?_
    exact ⟨fun hx => PD.lower_fil _ _ hx,
      fun _ _ hx => ((PD.lower_dp ..).dpow_comp _ hx).symm⟩
  · obtain rfl := le_coarse.mp k
    exact (PDFil.map_coarse_iff ..).mpr (PD.lower_dpJ ..)

lemma φ_filtration :
    (filtration p R .coarse n).Map (filtration p R .coarse n) PD.φ :=
  (PDFil.map_coarse_iff ..).mpr PD.φ_dpJ

/-! ## Power representatives -/

variable (p R n)

/-- The τ representative, at exponent n: lift through θ and take a p^n-th power. -/
def τ : R →* PD p R L n :=
  (PD.tau L (show (n : ℕ∞) ≤ n from le_rfl)).comp (Red.of p R).toMonoidHom

lemma τ_def (x) :
    τ p R L n x = PD.tau L (k := n) le_rfl (Red.of p R x) := rfl

variable {p R n}

lemma map_τ (f : R →+* S) (x : R) :
    PD.map p L n f (τ p R L n x) = τ p S L n (f x) := by
  rw [τ_def, PD.map_tau, Red.map_of, τ_def]

variable {L} in
lemma lower_τ {K : ℕ∞} (h : K ≤ L) {m : ℕ} (k : (m : ℕ∞) ≤ n) (x : R) :
    PD.lower h k (τ p R L n x) = τ p R K m x ^ (p ^ (n-m)) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (ENat.natCast_le_natCast.mp k)
  rw [τ_def, PD.lower_tau, τ_def, Nat.add_sub_cancel_left]
  exact PD.tau_more K le_rfl d k _

lemma φ_τ (x : R) :
    PD.φ (τ p R ⊤ n x) = τ p R ⊤ n x ^ p :=
  PD.φ_tau _ _

lemma τ_of {a x} (h : Ainf.θmod n a = Red.of (p^n) R x) :
    τ p R L n x = PD.of L n a ^ (p ^ n) := by
  rcases n with _|n
  · have hz := PD.killed p R L 0
    rw [pow_zero] at hz
    exact (subsingleton_of_zero_eq_one hz.symm).allEq ..
  · have hp : p ∣ p ^ (n+1) := dvd_pow_self _ (Nat.succ_ne_zero _)
    rw [τ_def, ← Red.lower_of hp x, ← h, Ainf.lower_θ₀, PD.tau_of]

lemma τ_cyclo (e : Cyclo p R) :
    τ p R L n (e.z n) = PD.of L n (Ainf.ε e 0) := by
  have he (i : ℕ) : Ainf.ε e i ^ (p ^ i) = Ainf.ε e 0 := by
    induction i with
    | zero => simp
    | succ i ih => rw [pow_succ', pow_mul, Ainf.ε_next, ih]
  rw [τ_of L (Ainf.θmod_ε n e n), ← map_pow, he]

lemma τ_roots (x : ℕ → R) (h : ∀ i, x (i+1)^p = x i) :
    τ p R L n (x n) = PD.of L n (Ainf.teich (Tilt.tilt x h)) := by
  rw [τ_def, ← Tilt.at_tilt n x h, PD.tau_at]

/-! ## Anchor on rings -/

variable {L}

/-- The residue ring construction for both cutoffs will use this relation on
maps: projecting from PD to a ring, extending from R via θmod. -/
def Extends {B : Type*} [CommRing B] (f : R →+* B) (g : PD p R L n →+* B) : Prop :=
  ∀ (x : R) (a : Ainf p R), Ainf.θmod n a = Red.of (p^n) R x → g (PD.of L n a) = f x

namespace Extends

variable {B C : Type*} [CommRing B] [CommRing C]
variable {f f' : R →+* B} {g : PD p R L n →+* B}

lemma unique (h : Extends f g) (h' : Extends f' g) : f = f' := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) R x)
  rw [← h x a ha, ← h' x a ha]

lemma comp (h : Extends f g) (i : B →+* C) : Extends (i.comp f) (i.comp g) :=
  fun x a ha => congrArg i (h x a ha)

lemma map (h : Extends f g) (u : S →+* R) :
    Extends (f.comp u) (g.comp (PD.map p L n u)) := by
  intro x a ha
  rw [RingHom.comp_apply, PD.map_of]
  exact h (u x) _ (by rw [Ainf.θmod_map, ha, Red.map_of])

lemma lower (h : Extends f g) {K : ℕ∞} {m : ℕ} (hl : L ≤ K)
    (km : (n : ℕ∞) ≤ m) :
    Extends f (g.comp (PD.lower hl km)) := by
  intro x a ha
  have kd := pow_dvd_pow p (ENat.natCast_le_natCast.mp km)
  rw [RingHom.comp_apply, PD.lower_of]
  exact h x a (by rw [← Ainf.lower_θmod kd, ha, Red.lower_of])

lemma τ_power (h : Extends f g) (x : R) :
    g (τ p R L n x) = f (x ^ (p ^ n)) := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) R x)
  rw [τ_of L ha, map_pow, (h x a ha), map_pow]

lemma surj (h : Extends f g) (k : PD.fil p R L n 1 ≤ RingHom.ker g) (s : Surjective g) :
    Surjective f := by
  intro y
  obtain ⟨b,rfl⟩ := s y
  obtain ⟨a,ha⟩ := PD.approx b
  obtain ⟨x,hx⟩ := Red.surj _ _ (Ainf.θmod n a)
  refine ⟨x, ?_⟩
  rw [← h x a hx.symm]
  symm
  rw [← sub_eq_zero, ← map_sub]
  exact k ha

lemma θmod (hl : 0 < L) :
    Extends (Red.of (p^n) R) (PD.θmod hl n) := by
  intro x a ha
  rw [PD.θmod_of, ha]

lemma existence (k : PD.fil p R L n 1 ≤ RingHom.ker g) : ∃ f : R →+* B, Extends f g := by
  let w := g.comp (PD.of L n)
  have eq : RingHom.ker (Ainf.θmod n) ≤ RingHom.ker w := by
    intro a ha
    change PD.of L n a ∈ RingHom.ker g
    apply k
    rw [← PD.lower_of (L := ⊤) le_top le_rfl]
    exact PD.lower_fil _ _ ((PD.of_mod (by simp) a).mpr ha)
  refine ⟨((Ainf.θmod n).liftOfSurjective (Ainf.θmod_surj n) ⟨w,eq⟩).comp
      (Red.of (p^n) R), fun x a ha => ?_⟩
  rw [RingHom.comp_apply, ← ha, RingHom.liftOfSurjective_comp_apply]
  rfl

end Extends
end Ring

/-! ## Period tray -/

universe u

variable (p : ℕ) [Fact p.Prime] (P : PLRing.{u,u}) [FontaineBase p P.A]
variable [roots : PMRoots p P.log] (L : ℕ∞) (s : Cut) (n : ℕ)

/-- Log on the period ring via power representatives. -/
@[implicit_reducible]
def chart : PLRing.{u,u} :=
  (PowerChart.powerLog P.log (τ p P.A L n)).bundle

omit roots in
lemma chart_isLog : (chart p P L n).log.IsLog := PowerChart.isLog _ _

lemma chart_cancel : IsCancelMul (chart p P L n).M := by
  have := roots.cancel
  exact PowerChart.cancel ..

/--
Local tray for integral period evaluation. Concentrated in degree zero.
The underlying ring is the corresponding PD ring; the PD filtration
may be coarser, according to `s`.
-/
@[implicit_reducible]
def tray : Tray :=
  (filtration p P.A s n).only (chart p P s.len n) (filtration_unitOK ..)
    (chart_isLog p P s.len n) (chart_cancel ..)

lemma tray_at : (tray p P s n).At s.len :=
  (PDFil.onlyFrame_at ..).mpr (filtration_at p P.A s n)

lemma tray_safe : (tray p P s n).Safe L :=
  (tray p P s n).safe_of_char (NeZero.pos (p^n)) (by
    rw [Nat.cast_pow]
    exact PD.killed ..)

lemma tray_deg (x : PD p P.A s.len n) (i) :
    x ∈ (tray p P s n).deg i ↔ i = 0 ∨ x = 0 :=
  PDFil.onlyFrame_deg ..

lemma tray_F (x : PD p P.A s.len n) (i) :
    x ∈ (tray p P s n).F i ↔ x ∈ (filtration p P.A s n).F i := Iff.rfl

/-- Identify the period ring with degree zero of the tray. -/
@[implicit_reducible]
def equiv : PD p P.A s.len n ≃+* (tray p P s n).deg0 :=
  (filtration p P.A s n).onlyEquiv

lemma iso : (filtration p P.A s n).Iso (tray p P s n).toPDFil (equiv p P s n) :=
  PDFil.onlyIso _

lemma equiv_val (x) :
    (equiv p P s n x : tray p P s n) = x := rfl

def src : (chart p P s.len n).Hom (tray p P s n).src :=
  (filtration p P.A s n).onlySrc (chart p P s.len n) (filtration_unitOK ..)
    (chart_isLog p P s.len n) (chart_cancel ..)

lemma src_isIso : (src p P s n).IsIso :=
  PDFil.onlySrc_isIso ..

lemma src_ring : (src p P s n).ring = (equiv p P s n).toRingHom := rfl

/-- Power chart symbol in the period tray. -/
def symbol : P.M →* (tray p P s n).log.M :=
  PowerChart.symb P.log (τ p P.A s.len n)

lemma α_symbol (x) :
    (tray p P s n).log.α (symbol p P s n x) =
      equiv p P s n (τ p P.A s.len n (P.α x)) :=
  congrArg (equiv p P s n) (PowerChart.α_symb ..)

/-- Reduce the period ring to the tray's residue. -/
def reduce : PD p P.A s.len n →+* (tray p P s n).res.A :=
  (tray p P s n).red0.comp (equiv p P s n).toRingHom

lemma red_equiv (x) : (tray p P s n).red0 (equiv p P s n x) = reduce p P s n x := rfl

lemma reduce_zero (x) :
    reduce p P s n x = 0 ↔ x ∈ (filtration p P.A s n).J :=
  ((tray p P s n).red_zero (x := equiv p P s n x)).trans (iso p P s n).mem_J

lemma reduce_surj : Surjective (reduce p P s n) :=
  (tray p P s n).red_ring_surjective.comp (equiv p P s n).surjective

lemma reduce_kills :
    PD.fil p P.A s.len n 1 ≤ RingHom.ker (reduce p P s n) :=
  fun x hx => (reduce_zero p P s n x).mpr ((relax p P.A s n).map_J hx)

theorem anchor_exists :
    ∃ a : P.Hom (tray p P s n).res,
      Extends a.ring (reduce p P s n) ∧ a.log.IsStrict ∧
        ∀ x, a.map (x ^ (p ^ n)) = (tray p P s n).redM (symbol p P s n x) := by
  obtain ⟨f,hf⟩ := Extends.existence (reduce_kills p P s n)
  let ψ := ((tray p P s n).red.comp (src p P s n)).log
  have hs : ψ.IsStrict :=
    (tray p P s n).red_strict.comp (src_isIso p P s n).strict
  have hq := (tray p P s n).res_isLog
  refine ⟨⟨f, PowerChart.contract p n f ψ hq hf.τ_power⟩, hf,
    PowerChart.contract_strict p n f ψ hq hf.τ_power hs, ?_⟩
  exact PowerChart.contract_pow p n f ψ hq hf.τ_power

/-- The anchor: a strict map to the period tray's residue. -/
def anchor : P.Hom (tray p P s n).res :=
  (anchor_exists p P s n).choose

lemma anchor_extends : Extends (anchor p P s n).ring (reduce p P s n) :=
  (anchor_exists p P s n).choose_spec.1

lemma anchor_strict : (anchor p P s n).log.IsStrict :=
  (anchor_exists p P s n).choose_spec.2.1

lemma anchor_surj : Surjective (anchor p P s n).ring :=
  (anchor_extends p P s n).surj (reduce_kills p P s n) (reduce_surj p P s n)

/-- The symbol represents the anchor image of a p^n-th power. -/
lemma red_symbol (x) :
    (tray p P s n).redM (symbol p P s n x) =
      (anchor p P s n).map (x ^ (p ^ n)) :=
  ((anchor_exists p P s n).choose_spec.2.2 x).symm

lemma reduce_τ (x) :
    reduce p P s n (τ p P.A s.len n x) =
      (anchor p P s n).ring (x ^ (p ^ n)) :=
  (anchor_extends p P s n).τ_power x

lemma anchor_zero (hl : 0 < L) (x) :
    (anchor p P (.fine L) n).ring x = 0 ↔ (p : P.A)^n ∣ x := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A x)
  rw [← anchor_extends p P (.fine L) n x a ha, reduce_zero]
  change PD.of L n a ∈ PD.fil _ _ _ _ _ ↔ _
  rw [PD.of_mod hl, ha, Red.pow_zero_iff]

lemma coarse_char : (p : (tray p P .coarse n).res.A) = 0 := by
  rw [← map_natCast (reduce p P .coarse n), reduce_zero]
  exact PD.p_mem ..

lemma coarse_anchor_zero (hn : 0 < n) (x) :
    (anchor p P .coarse n).ring x = 0 ↔ (p : P.A) ∣ x := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A x)
  rw [← anchor_extends p P .coarse n x a ha, reduce_zero]
  change PD.of ⊤ n a ∈ PD.J .. ↔ _
  rw [PD.of_J_iff (by simp) (by exact_mod_cast hn), ← Ainf.lower_θ₀ (dvd_pow_self p hn.ne'),
    ha, Red.lower_of, Red.zero]

lemma reduce_eq_anchor (hl : 0 < L) (b) (x) :
    reduce p P (.fine L) n b = (anchor p P (.fine L) n).ring x ↔
      PD.θmod hl n b = Red.of (p^n) P.A x := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A x)
  rw [← anchor_extends p P (.fine L) n x a ha, ← ha, ← PD.θmod_of hl, ← sub_eq_zero,
    ← map_sub, reduce_zero, ← sub_eq_zero, ← map_sub, PD.θmod_zero]
  rfl

lemma coarse_reduce_eq_anchor (hn : 0 < (n : ℕ∞)) (b) (x) :
    reduce p P .coarse n b = (anchor p P .coarse n).ring x ↔
      PD.θ₀ (by simp) hn b = Red.of p P.A x := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A x)
  have k : p ∣ p^n := dvd_pow_self _ (by exact_mod_cast hn.ne')
  rw [← anchor_extends p P .coarse n x a ha, ← Red.lower_of k x, ← ha,
    Ainf.lower_θ₀, ← PD.θ₀_of (L := ⊤) (by simp) hn, PD.θ₀_eq, ← sub_eq_zero,
    ← map_sub, reduce_zero]
  rfl

variable {p P s n}

lemma anchor_ext {Q : PLRing} (hq : Q.log.IsLog)
    {a b : (tray p P s n).res.Hom Q}
    (h : a.comp (anchor p P s n) = b.comp (anchor p P s n)) : a = b := by
  refine (PLRing.Hom.strict_cancel (anchor_strict p P s n) hq ?_).mp h
  refine RingHom.ext fun y => ?_
  obtain ⟨x,rfl⟩ := anchor_surj p P s n y
  exact PLRing.Hom.congr_ring h x

/-! ## Lifting to trays -/

/-- Degree-zero killing implies killing. -/
lemma kill_iff (p n : ℕ) (T : Tray) :
    (p : T.deg0)^n = 0 ↔ (p : T)^n = 0 :=
  ⟨congrArg (fun x : T.deg0 => x.val), fun h => GA.Piece.ext h⟩

lemma kill_map {p n : ℕ} {R S : Type*} [Ring R] [Ring S]
    (h : (p : R)^n = 0) (f : R →+* S) : (p : S)^n = 0 := by
  rw [← map_natCast f, ← map_pow, h, map_zero]

lemma canonical_coeff (p : ℕ) [Fact p.Prime] (i : ℕ) :
    DivSeq.Model.pDP p i = (PadicInt.dividedPowers p).dpow i p := by
  apply mul_left_cancel₀ (Nat.cast_ne_zero (R := ℤ_[p]) |>.mpr (Nat.factorial_ne_zero i))
  rw [DividedPowers.factorial_mul_dpow_eq_pow _ (Ideal.mem_span_singleton.mpr dvd_rfl)]
  exact DivSeq.Model.pDP_eq (RingHom.id ℤ_[p]) i

lemma map_zp_appr {R : Type*} [CommRing R] (h : (p : R)^n = 0)
    (f : ℤ_[p] →+* R) (x : ℤ_[p]) : f x = x.appr n := by
  have := map_dvd f (Ideal.mem_span_singleton.mp (PadicInt.appr_spec n x))
  rwa [map_pow, map_natCast, h, zero_dvd_iff, map_sub, map_natCast, sub_eq_zero] at this

/-- The bounds to which the period tray is initial. -/
structure Fits (p : ℕ) [Fact p.Prime] (s : Cut) (n : ℕ) (T : Tray) : Prop where
  atLen : T.At s.len
  killed : (p : T)^n = 0
  coarse_mem (h : s = .coarse) : (p : T.deg0) ∈ T.J
  coarse_le (h : s = .coarse) (i : ℕ) : T.J ≤ (T.F i).deg0
  coarse_appr (h : s = .coarse) (i : ℕ) :
    T.pd i p = ((PadicInt.dividedPowers p).dpow i p).appr n

lemma fits (p : ℕ) [Fact p.Prime] (P : PLRing.{u,u}) [FontaineBase p P.A]
    [PMRoots p P.log] (s n) : Fits p s n (tray p P s n) where
  atLen := tray_at p P s n
  killed := PD.killed ..
  coarse_mem := by rintro rfl; exact PD.p_mem ..
  coarse_le := by
    rintro rfl (_|i)
    · rw [Tray.Frame.F_zero]; exact fun _ _ => trivial
    · exact le_rfl
  coarse_appr := by
    rintro rfl i
    rw [← canonical_coeff]
    exact GA.Piece.ext ((PD.dpJ_p p P.A ⊤ n i).trans (map_zp_appr (PD.killed ..) ..))

variable {T : Tray} {L}

lemma fine_fits (ha : T.At L) (hk : (p : T)^n = 0) : Fits p (.fine L) n T where
  atLen := ha
  killed := hk
  coarse_mem := nofun
  coarse_le := nofun
  coarse_appr := nofun

namespace Fits

variable (h : Fits p s n T)
include h

lemma killed0 : (p : T.deg0)^n = 0 := (kill_iff ..).mpr h.killed

lemma whole0 : Whole (p : T.deg0) := Whole.of_nilpotent ⟨n,h.killed0⟩

lemma coarse_zp (hs : s = .coarse) (f : ℤ_[p] →+* T.deg0) (i) :
    T.pd i p = f ((PadicInt.dividedPowers p).dpow i p) := by
  rw [h.coarse_appr hs, map_zp_appr h.killed0]

lemma mono {t : Cut} {m : ℕ} (k : s ≤ t) (kn : n ≤ m) : Fits p t m T where
  atLen := h.atLen.mono (len_mono k)
  killed := pow_eq_zero_of_le kn h.killed
  coarse_mem e := h.coarse_mem (k.2 e)
  coarse_le e := h.coarse_le (k.2 e)
  coarse_appr e i := by
    rw [h.coarse_zp (k.2 e) h.whole0.fromZp, map_zp_appr (pow_eq_zero_of_le kn h.killed0)]

end Fits

variable {R : Type*} [CommRing R] [FontaineBase p R]

lemma Fits.filMap (h : Fits p s n T) {g : PD p R s.len n →+* T.deg0}
    (hg : (PD.dp p R s.len n).IsDPMorphism T.pd g) :
    (filtration p R s n).Map T.toPDFil g := by
  let e := FontaineBase.root p R
  have hx := PD.of_ξ s.len n e
  have hu : g (PD.of s.len n (Ainf.ξ e)) ∈ T.J :=
    Ideal.map_le_iff_le_comap.mp hg.ideal_comp hx
  have hw i : g (PD.γ s.len n e i) = T.pd i (g (PD.of s.len n (Ainf.ξ e))) := by
    rw [← PD.dp_ξ, hg.dpow_comp _ hx]
  cases s with
  | fine L =>
    refine ⟨?_, fun _ _ hx => (hg.dpow_comp _ hx).symm⟩
    intro i x hx
    refine PD.fil_induction e (.inr (by simp)) (P := fun x _ => g x ∈ T.toPDFil.F i)
      (by simp) ?_ ?_ hx
    · intro j hj a
      rw [map_mul, hw]
      exact Ideal.mul_mem_left _ _ (T.toPDFil.F_anti hj (T.toPDFil.F_dpow_one _ hu))
    · intro x y _ _ hx hy
      rw [map_add]; exact add_mem hx hy
  | coarse =>
    have hp := PD.isDPJ e T.pd h.whole0 (h.coarse_mem rfl)
      (fun i => by rw [canonical_coeff, h.coarse_zp rfl h.whole0.fromZp]) g hu hw
    refine ⟨?_, fun _ _ hx => (hp.dpow_comp _ hx).symm⟩
    rintro (_|i) x hx
    · simp
    · exact h.coarse_le rfl _ (Ideal.map_le_iff_le_comap.mp hp.ideal_comp hx)

lemma Fits.exists_ring (h : Fits p s n T) (f : R →+* T.res.A) :
    ∃ g : PD p R s.len n →+* T.deg0,
      (filtration p R s n).Map T.toPDFil g ∧ Extends f (T.red0.comp g) := by
  let e := FontaineBase.root p R
  have hk := kill_map h.killed0 T.red0
  have hw : Whole (p : T.res.A) := Whole.of_nilpotent ⟨n,hk⟩
  have hk' : ((p^n : ℕ) : T.res.A) = 0 := by rw [Nat.cast_pow,hk]
  obtain ⟨w,hg⟩ := Ainf.lift_pd T.pd T.red0 T.red_ring_surjective T.ker_red.le
    ((Red.lift f hk').comp (Ainf.θmod n)) h.whole0 hw
  have hx : w (Ainf.ξ e) ∈ T.J := by
    rw [← T.red_zero, hg, RingHom.comp_apply, Ainf.θmod_ξ, map_zero]
  obtain ⟨g,hgw,hpd⟩ := PD.lift e T.pd h.killed0 w hx
    (fun _ k => h.atLen.dpow_zero k hx)
  refine ⟨g, h.filMap hpd, fun x a ha => ?_⟩
  rw [RingHom.comp_apply, hgw, hg, RingHom.comp_apply, ha, Red.lift_of]

lemma ring_ext (f : R →+* T.res.A) {a b : PD p R s.len n →+* T.deg0}
    (ha : (filtration p R s n).Map T.toPDFil a) (hb : (filtration p R s n).Map T.toPDFil b)
    (ka : Extends f (T.red0.comp a)) (kb : Extends f (T.red0.comp b)) : a = b := by
  have hw : Whole (p : T.deg0) :=
    Whole.of_nilpotent ⟨n, kill_map (PD.killed ..) a⟩
  have e : a.comp (PD.of s.len n) = b.comp (PD.of s.len n) := by
    refine Ainf.ext_pd T.pd _ _ hw fun x => T.red_eq.mp ?_
    obtain ⟨y,hy⟩ := Red.surj _ _ (Ainf.θmod n x)
    exact (ka y x hy.symm).trans (kb y x hy.symm).symm
  exact RingHom.ext (PD.ext_dp hw (ha.comp (relax ..)).isDPMorphism
      (hb.comp (relax ..)).isDPMorphism (DFunLike.congr_fun e))

lemma of_induction (M : PD p R L n → Prop) (zero : M 0)
    (τ_case : ∀ x, M (τ p R L n x))
    (add : ∀ x y, M x → M y → M (x+y)) (a : Ainf p R) : M (PD.of L n a) := by
  have mult (k : ℕ) (x) (hx : M x) : M (k * x) := by
    induction k with
    | zero => rwa [Nat.cast_zero, zero_mul]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul]; exact add _ _ ih hx
  suffices ∀ i j : ℕ, i+j=n → ∀ a, M ((p : PD p R L n)^j * PD.of L n a) by
    simpa using this n 0 rfl a
  intro i
  induction i with
  | zero =>
    intro j hj b
    rw [zero_add] at hj
    rwa [hj, PD.killed, zero_mul]
  | succ i ih =>
    intro j hj b
    let v := Ainf.red b
    obtain ⟨c,hc⟩ := Ainf.red_eq.mp (show Ainf.red b = _ from (Ainf.red_teich v).symm)
    obtain ⟨x,hx⟩ := Red.surj _ _ (Tilt.atN n v)
    rw [sub_eq_iff_eq_add'.mp hc, map_add, mul_add, map_mul, map_natCast,
      ← PD.tau_at L (k := n) le_rfl, ← hx, ← τ_def]
    exact add _ _ (by rw [← Nat.cast_pow]; exact mult _ _ (τ_case _))
      (by rw [← mul_assoc, ← pow_succ]; exact ih _ (by omega) c)

/-- Additive spanning by τ-times-divided powers. -/
lemma τ_induction (e : Cyclo p R)
    (M : PD p R L n → Prop) (zero : M 0)
    (term : ∀ i x, M (τ p R L n x * PD.γ L n e i))
    (add : ∀ x y, M x → M y → M (x+y)) (x) : M x := by
  refine PD.induction e (.inr (by simp)) zero (fun i => ?_) add x
  exact of_induction (fun x => M (x * PD.γ L n e i)) (by simpa) (term i)
    (fun x y hx hy => by rw [add_mul]; exact add _ _ hx hy)

/-- Horizontality of any filtered PD map. -/
lemma horizontal {g : PD p R s.len n →+* T.deg0}
    (hg : (filtration p R s n).Map T.toPDFil g)
    (x) : T.d (g x) = 0 := by
  have hk := (kill_iff ..).mp (kill_map (PD.killed ..) g)
  have zero : T.d (g 0) = 0 := by simp
  have add x y (hx : T.d (g x) = 0) (hy : T.d (g y) = 0) : T.d (g (x+y)) = 0 := by
    rw [map_add]
    exact (map_add ..).trans (by rw [hx, hy, add_zero])
  have base a : T.d (g (PD.of s.len n a)) = 0 := by
    refine of_induction (fun x => T.d (g x) = 0) zero ?_ add a
    intro x
    obtain ⟨b,hb⟩ := Ainf.θmod_surj n (Red.of (p^n) R x)
    rw [τ_of _ hb, map_pow]
    exact (T.d_pow_deg0 _ _).trans (by rw [Nat.cast_pow, hk, zero_mul, zero_mul])
  let e := FontaineBase.root p R
  have hg' : (fineFil p R s.len n).Map T.toPDFil g := hg.comp (relax ..)
  have gamma i : T.d (g (PD.γ s.len n e i)) = 0 := by
    cases i with
    | zero => simp [PD.γ_zero]
    | succ i =>
      have hξ := PD.of_ξ s.len n e
      have he : g (PD.γ s.len n e (i+1)) = T.pd (i+1) (g (PD.of s.len n (Ainf.ξ e))) := by
        rw [← PD.dp_ξ]
        exact hg'.map_dpow _ hξ
      rw [he, T.d_dpow i (hg'.map_J hξ), base, smul_zero]
  refine PD.induction e (.inr (by simp)) (P := fun x => T.d (g x) = 0)
    zero (fun i a => ?_) add x
  rw [map_mul, T.d_mul_deg0, gamma, base, smul_zero, smul_zero, add_zero]

lemma pow_equal (k : (p : T.deg0)^n = 0) {x y} (h : T.red0 x = T.red0 y) :
    x ^ (p ^ n) = y ^ (p ^ n) :=
  pd_pow T.pd n k (T.red_eq.mp h)

lemma pow_equalM (k : (p : T.deg0)^n = 0) {x y} (h : T.redM x = T.redM y) :
    x ^ (p ^ n) = y ^ (p ^ n) := by
  have ht (d : T.J) : T.twist d ^ (p ^ n) = 1 := by
    refine (T.isLog.inj (x := 1) (by simp) ?_).symm
    rw [map_one, map_pow, T.α_twist, pow_equal k (y := 1), one_pow]
    rw [map_add, T.red_zero.mpr d.prop, add_zero]
  rw [T.ratio_spec h, mul_pow, ht, mul_one]

lemma τ_lift (x : P.A) (y)
    (hy : (tray p P s n).red0 y = (anchor p P s n).ring x) :
    equiv p P s n (τ p P.A s.len n x) = y ^ (p ^ n) := by
  obtain ⟨a,ha⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A x)
  rw [τ_of _ ha, map_pow]
  apply pow_equal (fits p P s n).killed0
  rw [red_equiv, hy, anchor_extends p P s n x a ha]

lemma symbol_lift (x : P.M) (y)
    (hy : (tray p P s n).redM y = (anchor p P s n).map x) :
    symbol p P s n x = y ^ (p ^ n) := by
  obtain ⟨x,rfl⟩ := roots.surj n x
  rw [map_pow]
  apply pow_equalM (fits p P s n).killed0
  rw [red_symbol, hy]

section Hom

variable (u : (tray p P s n).Hom T)

/-- Payload of a tray map on the period ring. -/
def payload : PD p P.A s.len n →+* T.deg0 :=
  u.f0.comp (equiv p P s n).toRingHom

lemma payload_val (x) : (payload u x : T) = u.f x := rfl

lemma payload_filtered : (filtration p P.A s n).Map T.toPDFil (payload u) :=
  u.pdfil.comp (iso p P s n).map

lemma res_reduce (x) :
    u.res.ring (reduce p P s n x) = T.red0 (payload u x) :=
  u.res_red_ring (equiv _ _ _ _ x)

lemma payload_extends :
    Extends (u.res.comp (anchor p P s n)).ring (T.red0.comp (payload u)) := by
  intro x a ha
  rw [RingHom.comp_apply, ← res_reduce, anchor_extends p P s n x a ha]
  rfl

lemma symbol_image (x : P.M) (y)
    (h : T.redM y = u.res.map ((anchor p P s n).map x)) :
    u.map (symbol p P s n x) = y ^ (p ^ n) := by
  obtain ⟨z,hz⟩ := (tray p P s n).red_map_surjective ((anchor p P s n).map x)
  rw [symbol_lift x z hz, map_pow]
  apply pow_equalM (kill_map (PD.killed ..) (payload u))
  rw [h, ← u.res_red_map, hz]

end Hom

lemma ext {u v : (tray p P s n).Hom T}
    (h : u.res.comp (anchor p P s n) = v.res.comp (anchor p P s n)) : u = v := by
  have e : payload u = payload v := ring_ext _ (payload_filtered u) (payload_filtered v)
    (payload_extends u) (by rw [h]; exact payload_extends v)
  have m (x : P.M) :
      u.map (symbol p P s n x) = v.map (symbol p P s n x) := by
    obtain ⟨y,hy⟩ := T.red_map_surjective ((u.res.comp (anchor p P s n)).map x)
    rw [symbol_image u x y hy]
    rw [h] at hy
    rw [symbol_image v x y hy]
  let hu : (chart p P s.len n).log.Hom T.log (payload u) :=
    (u.src.comp (src p P s n)).log
  let hv : (chart p P s.len n).log.Hom T.log (payload v) :=
    (v.src.comp (src p P s n)).log
  have hm := congrArg Prelog.Hom.map
    (PowerChart.ext T.isLog (φ := hu) (ψ := hv.ofEq e.symm) m)
  exact Tray.Hom.ext
    (fun x => congrArg (fun f => (f x).val) e)
    (DFunLike.congr_fun hm)

lemma symbol_unit_repr (m : (chart p P s.len n).M) :
    ∃ (x : P.M) (z : (chart p P s.len n).M),
       m = (show (chart p P s.len n).M from symbol p P s n x) * z ∧ IsUnit ((chart p P s.len n).α z) := by
  obtain ⟨x,u,e⟩ := (PowerChart.twists P.log (τ p P.A s.len n)).assoc_surj m
  refine ⟨x, (chart_isLog p P s.len n).unit u, e, ?_⟩
  change IsUnit ((chart p P s.len n).log.α _)
  rw [Prelog.IsLog.α_unit]
  exact u.isUnit

lemma horizontalM {g : PD p P.A s.len n →+* T.deg0}
    (hg : (filtration p P.A s n).Map T.toPDFil g)
    (j : (chart p P s.len n).log.Hom T.log g) (m) :
    T.dlog (j.map m) = 0 := by
  have hk := (kill_iff ..).mp (kill_map (PD.killed ..) g)
  obtain ⟨x,z,rfl,hz⟩ := symbol_unit_repr m
  obtain ⟨x,rfl⟩ := roots.surj n x
  have hu : IsUnit (T.log.α (j.map z)) := by rw [j.comm]; exact hz.map g
  rw [map_mul, map_pow, map_pow, T.dlog_mul, T.dlog_pow, nsmul_eq_mul,
      Nat.cast_pow, hk, zero_mul, zero_add]
  apply hu.smul_eq_zero.mp
  rw [← T.d_α, j.comm, horizontal hg]

lemma exists_log
    (g : PD p P.A s.len n →+* T.deg0) (a : P.Hom T.res)
    (ha : Extends a.ring (T.red0.comp g)) :
    ∃ j : (chart p P s.len n).log.Hom T.log g,
      ∀ x, T.redM (j.map (symbol p P s n x)) = a.map (x ^ (p ^ n)) := by
  have hk := kill_map (PD.killed ..) g
  obtain ⟨w,hw⟩ := descMul_exists T.redM T.red_map_surjective
      (powMonoidHom (p^n)) (fun _ _ => pow_equalM hk)
  have liftEq (x : P.M) (y) (hy : T.redM y = a.map x) :
      (w.comp a.map) x = y ^ (p ^ n) := by
    rw [MonoidHom.comp_apply, ← hy, hw]
    rfl
  have h (x) : T.log.α ((w.comp a.map) x) = g (τ p P.A s.len n (P.α x)) := by
    obtain ⟨y,hy⟩ := T.red_map_surjective (a.map x)
    obtain ⟨b,hb⟩ := Ainf.θmod_surj n (Red.of (p^n) P.A (P.α x))
    rw [liftEq x y hy, τ_of _ hb, map_pow, map_pow]
    apply pow_equal hk
    exact ((T.red.comm y).symm.trans (hy ▸ a.comm x)).trans (ha _ b hb).symm
  refine ⟨PowerChart.extend T.isLog _ h, fun x => ?_⟩
  obtain ⟨y,hy⟩ := T.red_map_surjective (a.map x)
  rw [symbol, PowerChart.extend_symb, liftEq x y hy, map_pow, hy, map_pow]

section

variable (g : PD p P.A s.len n →+* T.deg0)
variable (hg : (filtration p P.A s n).Map T.toPDFil g)
variable (a : P.Hom T.res) (ha : Extends a.ring (T.red0.comp g))

/-- A filtered PD ring map, together with desired residue action, gives a
tray hom. Compatibility input `ha` is stated purely on rings. -/
def realize : (tray p P s n).Hom T :=
  (filtration p P.A s n).onlyLift (chart p P s.len n) (filtration_unitOK ..)
    (chart_isLog p P s.len n) (chart_cancel ..)
    ⟨g,(exists_log g a ha).choose⟩ hg (horizontal hg) (horizontalM hg _)

lemma realize_f (x) : (realize g hg a ha).f x = g x := rfl

lemma payload_realize : payload (realize g hg a ha) = g := rfl

lemma realize_anchor : (realize g hg a ha).res.comp (anchor p P s n) = a := by
  refine PLRing.Hom.ext (Extends.unique (payload_extends _) ha) (MonoidHom.ext fun x => ?_)
  obtain ⟨x,rfl⟩ := roots.surj n x
  change (realize g hg a ha).res.map ((anchor p P s n).map (x ^ (p^n))) = _
  rw [← red_symbol, Tray.Hom.res_red_map]
  exact (exists_log g a ha).choose_spec x

end

section

variable (p s n)

/-- Initiality of the anchored period tray. This is why it computes
arithmetic period evaluation even on log structures. -/
theorem initial (h : Fits p s n T) (a : P.Hom T.res) :
    ∃! u : (tray p P s n).Hom T, u.res.comp (anchor p P s n) = a := by
  obtain ⟨g,hg,ha⟩ := h.exists_ring a.ring
  exact ⟨realize g hg a ha, realize_anchor g hg a ha,
    fun _ hu => ext (hu.trans (realize_anchor g hg a ha).symm)⟩

variable {p s n}

def lift (h : Fits p s n T) (a : P.Hom T.res) : (tray p P s n).Hom T :=
  (initial p s n h a).exists.choose

lemma lift_anchor (h : Fits p s n T) (a : P.Hom T.res) :
    (lift h a).res.comp (anchor p P s n) = a :=
  (initial p s n h a).exists.choose_spec

end

end OAI.NumberTheory.Transcendence.Deep.PM
