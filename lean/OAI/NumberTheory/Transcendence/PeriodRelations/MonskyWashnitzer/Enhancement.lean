module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakRing
public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.Frame

/-!
# Enhancing an algebra according to a frame

Take the prescribed completion `W` (possibly trivial, p=0;
possibly full, with all coefficients admitted; otherwise weak)
and invert denominators. Functoriality, including across frames.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

/-! ## Auxiliary: changing p -/

section

variable {p q : ℕ} {A : Type*} [CommRing A] {S : Subring A}

lemma hausdorff_of_dvd (e : q ∣ p) (h : IsHausdorff (powerIdeal q A) A) :
    IsHausdorff (powerIdeal p A) A := by
  rw [ModPower.hausdorff_iff]
  intro a b hab
  apply ModPower.ext q
  intro n
  rw [ModPower.mk_eq_mk]
  exact dvd_trans (pow_dvd_pow_of_dvd (Nat.cast_dvd_cast e) _)
    ((ModPower.mk_eq_mk p).mp (hab n))

lemma WeaklyComplete.dvd (h : WeaklyComplete q S) (e : q ∣ p) :
    WeaklyComplete p S := by
  refine ⟨hausdorff_of_dvd e h.hausdorff, ?_⟩
  intro x hx
  obtain ⟨c,hc⟩ := e
  have hc' : (p:A) = (q:A) * (c:A) := by rw [hc, Nat.cast_mul]
  have approx (y : ℕ → A) (hy : Growth S y) :
      ∃ a, ∀ m n, m ≤ n → ModPower.mk q m a = ModPower.mk q m (Digits.cut p y n) := by
    obtain ⟨a,ha⟩ := h.exists_sum ((Growth.geom S (c:A)).mul hy)
    refine ⟨a, fun m n le => ?_⟩
    rw [ha, ← Digits.mk_cut _ _ le]
    simp only [Digits.cut, hc', mul_pow, mul_assoc]
  obtain ⟨a,ha⟩ := approx x hx
  refine ⟨a, fun m => ?_⟩
  obtain ⟨b,hb⟩ := approx _ (hx.shift m)
  have ea : a = Digits.cut p x m + (p:A)^m * b := by
    have := h.hausdorff
    apply ModPower.ext q; intro n
    rw [ha _ (m+n) (by omega), Digits.cut_add, map_add, map_add, map_mul, map_mul,
      hb n n le_rfl]
  rw [ea, map_add, Digits.map_pmul, ModPower.pow_eq_zero, zero_mul, add_zero]
  rfl

lemma weaklyComplete_zero (S : Subring A) : WeaklyComplete 0 S := by
  constructor
  · rw [ModPower.hausdorff_iff]
    intro x y h
    simpa [sub_eq_zero] using ((ModPower.mk_eq_mk 0).mp (h 1))
  · intro x _
    refine ⟨Digits.cut 0 x 1, fun n => ?_⟩
    rw [← Digits.mk_cut _ _ (Nat.le_add_left n 1), Digits.cut_add]
    simp

end

namespace Frame

variable {O O' O'' K K' K'' A B C : Type}
  [CommRing O] [CommRing O'] [CommRing O'']
  [CommRing K] [CommRing K'] [CommRing K'']
  [CommRing A] [CommRing B] [CommRing C]
  (F : Frame O K) {G : Frame O' K'} {H : Frame O'' K''}
  {σ : O →+* O'} {μ : K →+* K'} {σ' : O' →+* O''} {μ' : K' →+* K''} (τ : O →+* A)

abbrev W : Type := Weak F.p (F.S τ)

abbrev toW : A →+* F.W τ := inWeak F.p (F.S τ)

def Wden : Submonoid (F.W τ) :=
  F.den.map ((F.toW τ).comp τ).toMonoidHom

def enhance : Type := Localization (F.Wden τ)

instance : CommRing (F.enhance τ) :=
  inferInstanceAs (CommRing (Localization (F.Wden τ)))
instance : Algebra (F.W τ) (F.enhance τ) :=
  inferInstanceAs (Algebra (F.W τ) (Localization (F.Wden τ)))
instance : IsLocalization (F.Wden τ) (F.enhance τ) :=
  inferInstanceAs (IsLocalization (F.Wden τ) (Localization (F.Wden τ)))

def fromW : F.W τ →+* F.enhance τ := algebraMap _ _

def unit : A →+* F.enhance τ := (F.fromW τ).comp (F.toW τ)

lemma den_isUnit (d : F.den) : IsUnit (F.unit τ (τ d)) :=
  IsLocalization.map_units (F.enhance τ) (⟨_, d, d.property,rfl⟩ : F.Wden τ)

def scalars : K →+* F.enhance τ :=
  F.ιLift ((F.unit τ).comp τ) (F.den_isUnit τ)

lemma scalars_comp : (F.scalars τ).comp F.ι = (F.unit τ).comp τ :=
  F.ιLift_comp ..

@[simp] lemma scalars_ι (a : O) : F.scalars τ (F.ι a) = F.unit τ (τ a) :=
  DFunLike.congr_fun (F.scalars_comp τ) a

lemma enhance_ext {T : Type*} [CommRing T] {f g : F.enhance τ →+* T}
    (h : ∀ x, f (F.fromW τ x) = g (F.fromW τ x)) : f = g :=
  IsLocalization.ringHom_ext (F.Wden τ) (RingHom.ext h)

section Lift

variable {T : Type*} [CommRing T]
variable (f : F.W τ →+* T) (hf : ∀ d : F.den, IsUnit (f (F.toW τ (τ d))))

def lift : F.enhance τ →+* T :=
  IsLocalization.lift (M := F.Wden τ) (g := f) (by
    rintro ⟨_, d, hd,rfl⟩
    exact hf ⟨d,hd⟩)

@[simp] lemma lift_fromW (x : F.W τ) : F.lift τ f hf (F.fromW τ x) = f x :=
  IsLocalization.lift_eq ..

end Lift

lemma toW_bijective (h : F.p = 0) : Function.Bijective (F.toW τ) :=
  Weak.inWeak_bijective (by rw [h]; apply weaklyComplete_zero)

lemma fromW_bijective (h : F.den = ⊥) : Function.Bijective (F.fromW τ) := by
  have : IsLocalization (F.Wden τ) (F.W τ) :=
    IsLocalization.of_le_isUnit (by simp [Wden,h])
  exact IsLocalization.bijective (F.Wden τ) _ (RingHom.ext fun _ => rfl)

/-! A convenient universal square with the ring of scalars.
Here K is a localization; in particular maps out of it are
determined by precomposition with F.ι. -/

lemma lift_exists {T : Type} [CommRing T] (f : F.W τ →+* T) (g : K →+* T)
    (h : ∀ a, f (F.toW τ (τ a)) = g (F.ι a)) :
    ∃ u : F.enhance τ →+* T, u.comp (F.fromW τ) = f ∧ u.comp (F.scalars τ) = g := by
  refine ⟨F.lift _ f (fun d => by rw [h]; exact (F.ι_unit d).map g),
    RingHom.ext (fun _ => by rw [RingHom.comp_apply, lift_fromW]), F.ι_ext ?_⟩
  ext a
  rw [RingHom.comp_apply, RingHom.comp_apply, scalars_ι, unit,
    RingHom.comp_apply, lift_fromW, h, RingHom.comp_apply]

variable {F τ}

namespace Compatible

variable (c : F.Compatible G σ μ) {ν : O' →+* B}

include c in
lemma hausdorff (ν : O' →+* B) : IsHausdorff (powerIdeal F.p (G.W ν)) (G.W ν) :=
  hausdorff_of_dvd c.dvd inferInstance

section Extend

variable (f : F.W τ →+* G.W ν)
  (hf : ∀ a, f (F.toW τ (τ a)) = G.toW ν (ν (σ a)))

/-- Extends any compatible (possibly non-algebraic) map of completions. -/
def extend : F.enhance τ →+* G.enhance ν :=
  F.lift _ ((G.fromW ν).comp f) (by
    intro d
    rw [RingHom.comp_apply, hf]
    change IsUnit (G.unit ν (ν (σ d)))
    have e : μ (F.ι d) = G.ι (σ d) := DFunLike.congr_fun c.comm (d:O)
    rw [← scalars_ι, ← e]
    exact ((F.ι_unit d).map μ).map _)

@[simp] lemma extend_fromW (x : F.W τ) :
    c.extend f hf (F.fromW τ x) = G.fromW ν (f x) :=
  lift_fromW ..

@[simp] lemma extend_scalars (x : K) :
    c.extend f hf (F.scalars τ x) = G.scalars ν (μ x) := by
  suffices e : (c.extend f hf).comp (F.scalars τ) = (G.scalars ν).comp μ from
    DFunLike.congr_fun e x
  apply F.ι_ext
  rw [RingHom.comp_assoc, RingHom.comp_assoc, c.comm]
  ext a
  simp only [RingHom.comp_apply, scalars_ι, unit, extend_fromW, hf]

end Extend

section

variable (f : A →+* B) (hf : f.comp τ = ν.comp σ)

def mapW : F.W τ →+* G.W ν :=
  Weak.lift ((G.toW ν).comp f) (((Weak.weaklyComplete _ _).dvd c.dvd).mono (by
    rw [← Subring.map_map]
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨b,c.map_le hf hb,rfl⟩))

@[simp] lemma mapW_toW (x : A) :
    c.mapW f hf (F.toW τ x) = G.toW ν (f x) :=
  Weak.lift_inWeak ..

def map : F.enhance τ →+* G.enhance ν :=
  c.extend (c.mapW f hf) fun a => (mapW_toW ..).trans
    (congrArg (G.toW ν) (DFunLike.congr_fun hf a))

@[simp] lemma map_fromW (x : F.W τ) :
    c.map f hf (F.fromW τ x) = G.fromW ν (c.mapW f hf x) :=
  extend_fromW ..

@[simp] lemma map_unit (x : A) :
    c.map f hf (F.unit τ x) = G.unit ν (f x) := by
  simp only [unit, RingHom.comp_apply, map_fromW, mapW_toW]

@[simp] lemma map_scalars (x : K) :
    c.map f hf (F.scalars τ x) = G.scalars ν (μ x) :=
  extend_scalars ..

end

end Compatible

section

variable {ν : O' →+* B} {π : O'' →+* C}

/-- Criterion uniquely characterizing the map on enhancements, given
the underlying ring map. (Factoring through W matters since the target
may have inverted p.) -/
def Tracks (g : F.enhance τ →+* G.enhance ν) (f : A →+* B) : Prop :=
  G.p ∣ F.p ∧ ∃ m : F.W τ →+* G.W ν,
    (∀ x, m (F.toW τ x) = G.toW ν (f x)) ∧
    ∀ y, g (F.fromW τ y) = G.fromW ν (m y)

lemma Tracks.id (F : Frame O K) (τ : O →+* A) :
    Tracks (RingHom.id (F.enhance τ)) (RingHom.id A) :=
  ⟨dvd_refl _, RingHom.id _, fun _ => rfl, fun _ => rfl⟩

variable {g h : F.enhance τ →+* G.enhance ν} {f : A →+* B}

lemma Tracks.comp {g' : G.enhance ν →+* H.enhance π} {f' : B →+* C}
    (h' : Tracks g' f') (hg : Tracks g f) : Tracks (g'.comp g) (f'.comp f) := by
  obtain ⟨d,m,ma,mb⟩ := hg
  obtain ⟨d',m',ma',mb'⟩ := h'
  exact ⟨dvd_trans d' d, m'.comp m, fun _ => by simp only [RingHom.comp_apply, ma, ma'],
    fun _ => by simp only [RingHom.comp_apply, mb, mb']⟩

lemma Tracks.unique (hg : Tracks g f) (hh : Tracks h f) : g = h := by
  obtain ⟨d,m,ma,mb⟩ := hg
  obtain ⟨_,m',ma',mb'⟩ := hh
  have : IsHausdorff (powerIdeal F.p (G.W ν)) (G.W ν) :=
    hausdorff_of_dvd d inferInstance
  have e : m = m' := Weak.hom_ext fun _ => (ma _).trans (ma' _).symm
  exact F.enhance_ext τ fun _ => by rw [mb, mb', e]

lemma Tracks.congr {f' : A →+* B} (hg : Tracks g f) (hh : Tracks h f') (e : f = f') : g = h :=
  hg.unique (e.symm ▸ hh)

lemma Compatible.tracks (c : F.Compatible G σ μ) (f : A →+* B) (hf : f.comp τ = ν.comp σ) :
    Tracks (c.map f hf) f :=
  ⟨c.dvd, c.mapW f hf, c.mapW_toW f hf, c.map_fromW f hf⟩

lemma Compatible.map_comp (c : F.Compatible G σ μ) (d : G.Compatible H σ' μ')
    (f : A →+* B) (g : B →+* C) (hf : f.comp τ = ν.comp σ) (hg : g.comp ν = π.comp σ')
    (he : (g.comp f).comp τ = π.comp (σ'.comp σ)) :
    (d.comp c).map (g.comp f) he = (d.map g hg).comp (c.map f hf) :=
  ((d.comp c).tracks ..).unique ((d.tracks ..).comp (c.tracks ..))

end

/-! Within one frame -/

variable (F) {ν : O →+* B} {π : O →+* C}

section

variable (f : A →+* B) (hf : f.comp τ = ν)

include hf in
lemma S_le : F.S τ ≤ (F.S ν).comap f :=
  Subring.map_le_iff_le_comap.mp ((Compatible.id F).map_le hf)

def mapW : F.W τ →+* F.W ν :=
  Weak.map F.p f (F.S_le f hf)

def map : F.enhance τ →+* F.enhance ν :=
  (Compatible.id F).map f hf

@[simp] lemma mapW_toW (x : A) : F.mapW f hf (F.toW τ x) = F.toW ν (f x) :=
  Weak.map_inWeak ..

@[simp] lemma map_fromW (x : F.W τ) :
    F.map f hf (F.fromW τ x) = F.fromW ν (F.mapW f hf x) :=
  (Compatible.id F).map_fromW f hf x

@[simp] lemma map_unit (x : A) :
    F.map f hf (F.unit τ x) = F.unit ν (f x) :=
  (Compatible.id F).map_unit ..

@[simp] lemma map_scalars (x : K) :
    F.map f hf (F.scalars τ x) = F.scalars ν x :=
  (Compatible.id F).map_scalars ..

lemma tracks : Tracks (F.map f hf) f :=
  (Compatible.id F).tracks ..

end

@[simp] lemma map_id (τ : O →+* A) :
    F.map (RingHom.id A) (show (RingHom.id A).comp τ = τ from rfl) = RingHom.id _ :=
  (F.tracks ..).unique (Tracks.id ..)

lemma map_comp (f : A →+* B) (g : B →+* C)
    (hf : f.comp τ = ν) (hg : g.comp ν = π) :
    F.map (g.comp f) (show (g.comp f).comp τ = π by rw [RingHom.comp_assoc, hf, hg]) =
      (F.map g hg).comp (F.map f hf) :=
  (F.tracks ..).unique ((F.tracks ..).comp (F.tracks ..))

lemma mapW_bijective (f : A →+* B) (hf : f.comp τ = ν) (he : Function.Bijective f) :
    Function.Bijective (F.mapW f hf) := by
  apply Weak.map_bijective _ _ _ he
  by_cases h : F.full
  · rw [F.S_full h, F.S_full h]
    intro b _
    obtain ⟨a,rfl⟩ := he.2 b
    exact ⟨_, trivial,rfl⟩
  · rw [F.S_weak h, F.S_weak h, Subring.map_map, hf]

lemma Wden_map (f : A →+* B) (hf : f.comp τ = ν) :
    (F.Wden τ).map (F.mapW f hf).toMonoidHom = F.Wden ν := by
  rw [Wden,Wden,Submonoid.map_map]
  congr 1
  ext a
  change F.mapW f hf (F.toW τ (τ a)) = F.toW ν (ν a)
  rw [mapW_toW, ← RingHom.comp_apply f, hf]

lemma map_bijective_of_mapW (f : A →+* B) (hf : f.comp τ = ν)
    (he : Function.Bijective (F.mapW f hf)) : Function.Bijective (F.map f hf) := by
  let e := IsLocalization.ringEquivOfRingEquiv (F.enhance τ) (F.enhance ν)
    (RingEquiv.ofBijective (F.mapW f hf) he) (F.Wden_map f hf)
  have h : F.map f hf = e.toRingHom := by
    apply F.enhance_ext
    intro
    rw [map_fromW]
    symm
    exact IsLocalization.ringEquivOfRingEquiv_eq
      (S := F.enhance τ) (Q := F.enhance ν)
      (j := RingEquiv.ofBijective _ he) (F.Wden_map f hf) _
  rw [h]
  exact e.bijective

lemma map_bijective (f : A →+* B) (hf : f.comp τ = ν) (he : Function.Bijective f) :
    Function.Bijective (F.map f hf) :=
  F.map_bijective_of_mapW f hf (F.mapW_bijective f hf he)

lemma localization_of_bijective (τ : O →+* A) (h : Function.Bijective (F.toW τ)) :
    letI := (F.unit τ).toAlgebra
    IsLocalization (F.den.map τ) (F.enhance τ) := by
  let := (F.unit τ).toAlgebra
  refine IsLocalization.of_ringEquiv_left (RingEquiv.ofBijective (F.toW τ) h)
    (M₁ := F.Wden τ) ?_ (fun _ => rfl)
  change (F.den.map τ.toMonoidHom).map (F.toW τ).toMonoidHom = _
  rw [Submonoid.map_map]; rfl

lemma localization_of_zero (τ : O →+* A) (h : F.p = 0) :
    letI := (F.unit τ).toAlgebra
    IsLocalization (F.den.map τ) (F.enhance τ) :=
  F.localization_of_bijective τ (F.toW_bijective _ h)

lemma scalars_bijective (h : WeaklyComplete F.p (F.S (.id O))) :
    Function.Bijective (F.scalars (.id O)) := by
  let := F.ι.toAlgebra
  let := (F.unit (.id O)).toAlgebra
  have : IsLocalization F.den K := F.loc
  have : IsLocalization F.den (F.enhance (.id O)) := by
    have h₁ : IsLocalization (F.den.map (MonoidHom.id O)) (F.enhance (.id O)) :=
      F.localization_of_bijective _ (Weak.inWeak_bijective h)
    rwa [Submonoid.map_id] at h₁
  exact IsLocalization.bijective F.den _ (F.scalars_comp _)

end Frame
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
