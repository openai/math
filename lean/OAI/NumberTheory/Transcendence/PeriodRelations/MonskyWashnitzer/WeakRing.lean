module

public import OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer.WeakCompletion


@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]
variable (p : ℕ) (S : Subring A)

open Digits

def weakSubalgebra : Subalgebra A (∀ n, ModPower p A n) where
  carrier := {a | ∃ x, Growth S x ∧ read p x = a}
  algebraMap_mem' a := ⟨_, pure_growth S a, funext (read_pure p a)⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, hx.add hy, funext (read_add p x y)⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_, conv_growth hx hy, funext (read_conv p x y)⟩

/-- The weak completion. -/
def Weak : Type _ := weakSubalgebra p S

instance : CommRing (Weak p S) := inferInstanceAs (CommRing (weakSubalgebra p S))

instance : Algebra A (Weak p S) := inferInstanceAs (Algebra A (weakSubalgebra p S))

def inWeak : A →+* Weak p S := algebraMap A _

namespace Weak

lemma algebraMap_eq : algebraMap A (Weak p S) = inWeak p S := rfl

def reduce (n : ℕ) : Weak p S →+* ModPower p A n :=
  (Pi.evalRingHom _ n).comp (weakSubalgebra p S).val.toRingHom

@[simp] lemma reduce_inWeak (n : ℕ) (a : A) :
    reduce p S n (inWeak p S a) = ModPower.mk p n a := rfl

variable {S}

lemma reduce_surjective (n : ℕ) : Function.Surjective (reduce p S n) := by
  intro x
  obtain ⟨a,rfl⟩ := ModPower.mk_surjective p n x
  exact ⟨_, reduce_inWeak p S n a⟩

variable {p}

lemma ext {a b : Weak p S} (h : ∀ n, reduce p S n a = reduce p S n b) : a = b :=
  Subtype.ext (funext h)

/-- An element from weak digits. -/
def series (p : ℕ) {x : ℕ → A} (hx : Growth S x) : Weak p S :=
  ⟨Digits.read p x, _, hx, rfl⟩

variable {x : ℕ → A}

@[simp] lemma reduce_series (p : ℕ) (hx : Growth S x) (n : ℕ) :
    reduce p S n (series p hx) = Digits.read p x n := rfl

lemma exists_series (a : Weak p S) :
    ∃ (x : ℕ → A) (hx : Growth S x), series p hx = a := by
  obtain ⟨a,x,hx,rfl⟩ := a
  exact ⟨x,hx,rfl⟩

lemma down_reduce (a : Weak p S) {m n : ℕ} (h : m ≤ n) :
    ModPower.down p h (reduce p S n a) = reduce p S m a := by
  obtain ⟨x,hx,rfl⟩ := exists_series a
  exact compatible_read p x h

lemma series_split (p : ℕ) (hx : Growth S x) (n : ℕ) :
    series p hx = inWeak p S (cut p x n) + (p : Weak p S)^n * series p (hx.shift n) := by
  apply ext; intro m
  rw [reduce_series, map_add, reduce_inWeak, map_pmul, reduce_series]
  exact read_split ..

lemma map_reduce (a : Weak p S) (n : ℕ) :
    ModPower.map p n (inWeak p S) (reduce p S n a) = ModPower.mk p n a := by
  obtain ⟨x,hx,rfl⟩ := exists_series a
  rw [reduce_series, Digits.read, ModPower.map_mk, series_split p hx n, map_add,
    map_pmul, ModPower.pow_eq_zero, zero_mul, add_zero]

lemma reduce_eq_reduce {a b : Weak p S} {n : ℕ} :
    reduce p S n a = reduce p S n b ↔ ModPower.mk p n a = ModPower.mk p n b := by
  constructor
  · intro h; rw [← map_reduce, ← map_reduce b, h]
  · exact fun h => congrArg (ModPower.factor p (reduce p S n) (ModPower.pow_eq_zero ..)) h

lemma reduce_eq_zero {a : Weak p S} {n : ℕ} :
    reduce p S n a = 0 ↔ (p : Weak p S)^n ∣ a := by
  rw [← map_zero (reduce p S n), reduce_eq_reduce, map_zero, ModPower.mk_eq_zero]

lemma hasDigits_iff (x : ℕ → Weak p S) (a : Weak p S) :
    HasDigits p x a ↔ ∀ n, reduce p S n a = reduce p S n (cut p x n) :=
  forall_congr' fun _ => reduce_eq_reduce.symm

lemma hasDigits_series (p : ℕ) (hx : Growth S x) :
    HasDigits p (fun i => inWeak p S (x i)) (series p hx) := by
  rw [hasDigits_iff]
  intro n
  rw [← map_cut, reduce_series, reduce_inWeak]
  rfl

lemma exists_digits (a : Weak p S) :
    ∃ x : ℕ → A, Growth S x ∧ HasDigits p (fun i => inWeak p S (x i)) a := by
  obtain ⟨x,hx,rfl⟩ := exists_series a
  exact ⟨x,hx,hasDigits_series _ hx⟩

lemma dense (a : Weak p S) (n : ℕ) :
    ∃ b, ModPower.mk p n (inWeak p S b) = ModPower.mk p n a := by
  obtain ⟨b,h⟩ := ModPower.mk_surjective p n (reduce p S n a)
  exact ⟨b, reduce_eq_reduce.mp h⟩

variable (p S)

lemma bijective_modPower (n : ℕ) : Function.Bijective (ModPower.map p n (inWeak p S)) := by
  constructor
  · intro a b
    obtain ⟨a,rfl⟩ := ModPower.mk_surjective p n a
    obtain ⟨b,rfl⟩ := ModPower.mk_surjective p n b
    rw [ModPower.map_mk, ModPower.map_mk, ← reduce_eq_reduce]
    exact id
  · intro z
    obtain ⟨a,rfl⟩ := ModPower.mk_surjective p n z
    exact ⟨_, map_reduce a n⟩

lemma inWeak_injective [IsHausdorff (powerIdeal p A) A] : Function.Injective (inWeak p S) :=
  fun _ _ h => ModPower.ext p fun n => congrArg (reduce p S n) h

instance : IsHausdorff (powerIdeal p (Weak p S)) (Weak p S) :=
  (ModPower.hausdorff_iff p).mpr fun _ _ h => ext fun n => reduce_eq_reduce.mpr (h n)

variable {p S}

/-! Uniqueness out of a weak completion -/

section

variable [IsHausdorff (powerIdeal p B) B]

lemma add_ext {F : Type*} [FunLike F (Weak p S) B] [AddMonoidHomClass F (Weak p S) B]
    {f g : F} (h : ∀ a, f (inWeak p S a) = g (inWeak p S a)) : f = g := by
  apply DFunLike.ext
  intro w
  apply ModPower.ext p
  intro n
  obtain ⟨a,ha⟩ := dense w n
  rw [← Digits.mk_apply p f ha, ← Digits.mk_apply p g ha, h]

lemma hom_ext {f g : Weak p S →+* B}
    (h : ∀ a, f (inWeak p S a) = g (inWeak p S a)) : f = g :=
  add_ext h

end

/-! ### Weak completeness -/

/-- Charge d with respect to s: digits can be chosen with degree ≤ d+i. -/
def Bound (s : Set A) (d : ℕ) (a : Weak p S) : Prop :=
  ∃ x : ℕ → A, (∀ i, Deg S s (d+i) (x i)) ∧ ∀ n, reduce p S n a = Digits.read p x n

variable {s : Set A} {d : ℕ}

namespace Bound

variable {a b : Weak p S} {e : ℕ}

lemma mono (h : Bound s d a) (he : d ≤ e) : Bound s e a := by
  obtain ⟨x,hx,hr⟩ := h
  exact ⟨x,fun i => (hx i).mono (by omega),hr⟩

lemma subset (h : Bound s d a) {t : Set A} (he : s ⊆ t) : Bound t d a := by
  obtain ⟨x,hx,hr⟩ := h
  exact ⟨x,fun i => (hx i).subset he,hr⟩

lemma of_deg {c : A} (h : Deg S s d c) : Bound s d (inWeak p S c) :=
  ⟨_, pure_deg h, fun _ => (read_pure ..).symm⟩

lemma add (h : Bound s d a) (h' : Bound s d b) : Bound s d (a+b) := by
  obtain ⟨x,hx,hax⟩ := h
  obtain ⟨y,hy,hby⟩ := h'
  refine ⟨_, fun i => (hx i).add (hy i), ?_⟩
  intro n
  rw [map_add, hax, hby, read_add]

lemma neg (h : Bound s d a) : Bound s d (-a) := by
  obtain ⟨x,hx,hax⟩ := h
  refine ⟨_, fun i => (hx i).neg, ?_⟩
  intro n
  rw [map_neg, hax, read_neg]

lemma mul (h : Bound s d a) (h' : Bound s e b) : Bound s (d+e) (a*b) := by
  obtain ⟨x,hx,hax⟩ := h
  obtain ⟨y,hy,hby⟩ := h'
  refine ⟨_, conv_deg hx hy, ?_⟩
  intro n
  rw [map_mul, hax, hby, read_conv]

lemma exists_sum (hs : s.Finite) {w : ℕ → Weak p S}
    (hw : ∀ i, Bound s (d+i) (w i)) :
    ∃ a, Bound s d a ∧ HasDigits p w a := by
  choose x hx hr using hw
  have hg : Growth S (diagonal x) :=
    Growth.of_deg hs (d+1) fun i =>
      (diagonal_deg hx i).mono (by rw [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega)
  refine ⟨series p hg, ⟨_, diagonal_deg hx, fun _ => rfl⟩, (hasDigits_iff ..).mpr ?_⟩
  intro n
  rw [reduce_series, read_diagonal, map_cut]
  simp_rw [hr]

lemma exists_bound (a : Weak p S) : ∃ s, s.Finite ∧ Bound s 1 a := by
  obtain ⟨x,⟨s,hs,hx⟩,rfl⟩ := exists_series a
  exact ⟨s,hs,_, fun i => (hx i).mono (by omega), fun _ => rfl⟩

lemma exists_bound_finite {t : Set (Weak p S)} (ht : t.Finite) :
    ∃ s, s.Finite ∧ ∀ a ∈ t, Bound s 1 a := by
  choose u hu hb using fun a : Weak p S => exists_bound a
  refine ⟨_,ht.biUnion (fun a _ => hu a), fun a ha => (hb a).subset ?_⟩
  exact fun z hz => Set.mem_iUnion₂.mpr ⟨a,ha,hz⟩

lemma of_deg_weak {t : Set (Weak p S)} (h : Deg (S.map (inWeak p S)) t d a)
    (ht : ∀ b ∈ t, Bound s 1 b) : Bound s d a := by
  induction h with
  | const ha =>
    obtain ⟨z,hz,rfl⟩ := ha
    exact of_deg (.const hz)
  | step hx _ ih => rw [Nat.add_comm]; exact (ht _ hx).mul ih
  | add _ _ ih jh => exact ih.add jh

end Bound

lemma weaklyComplete (p : ℕ) (S : Subring A) :
    WeaklyComplete p (S.map (inWeak p S)) := by
  refine ⟨inferInstance, ?_⟩
  rintro w ⟨t,ht,hw⟩
  obtain ⟨s,hs,hb⟩ := Bound.exists_bound_finite ht
  obtain ⟨a,_,ha⟩ := Bound.exists_sum hs (w := w) (d := 1)
    (fun i => (Bound.of_deg_weak (hw i) hb).mono (by omega))
  exact ⟨a,ha⟩

lemma isUnit (a : Weak p S) : IsUnit (1 - (p : Weak p S)*a) :=
  (weaklyComplete p S).isUnit a

lemma isUnit_iff (a : Weak p S) :
    IsUnit a ↔ IsUnit (reduce p S 1 a) := by
  refine ⟨fun ha => ha.map _, fun ha => (weaklyComplete p S).isUnit_of_mk ?_⟩
  rw [← map_reduce]
  exact ha.map _

instance adicComplete (p : ℕ) :
    IsAdicComplete (powerIdeal p (Weak p (⊤ : Subring A))) (Weak p (⊤ : Subring A)) := by
  apply WeaklyComplete.adicComplete
  refine ⟨inferInstance, fun {x} _ => ?_⟩
  have hb (i : ℕ) : Bound ∅ (0+i) (x i) := by
    obtain ⟨y,hy,e⟩ := exists_series (x i)
    rw [← e]
    exact ⟨y,fun _ => .const trivial, fun _ => rfl⟩
  obtain ⟨a,_,ha⟩ := Bound.exists_sum Set.finite_empty hb
  exact ⟨a,ha⟩

/-! ### Universal property -/

lemma exists_add_extension [IsHausdorff (powerIdeal p B) B]
    (f : A →+ B) (h : ∀ x, Growth S x → ∃ b, HasDigits p (fun i => f (x i)) b) :
    ∃ g : Weak p S →+ B, ∀ a, g (inWeak p S a) = f a := by
  have start (w : Weak p S) : ∃ b, ∀ n a, reduce p S n w = ModPower.mk p n a →
      ModPower.mk p n b = ModPower.mk p n (f a) := by
    obtain ⟨x,hx,rfl⟩ := exists_series w
    obtain ⟨b,hb⟩ := h x hx
    refine ⟨b, fun n a e => ?_⟩
    rw [hb, Digits.read, ← map_cut]
    exact Digits.mk_apply _ f e
  choose g hg using start
  have eg (a : A) : g (inWeak p S a) = f a := ModPower.ext p fun n => hg _ n a rfl
  refine ⟨⟨⟨g, by simpa using eg 0⟩, ?_⟩, eg⟩
  intro x y
  change g (x+y) = g x + g y
  apply ModPower.ext p; intro n
  obtain ⟨a,ha⟩ := ModPower.mk_surjective p n (reduce p S n x)
  obtain ⟨b,hb⟩ := ModPower.mk_surjective p n (reduce p S n y)
  rw [map_add, hg x n a ha.symm, hg y n b hb.symm, ← map_add, ← map_add]
  exact hg _ _ _ (by rw [map_add, map_add, ha,hb])

lemma exists_ring_extension [IsHausdorff (powerIdeal p B) B]
    (f : A →+* B) (h : ∀ x, Growth S x → ∃ b, HasDigits p (fun i => f (x i)) b) :
    ∃ g : Weak p S →+* B, ∀ a, g (inWeak p S a) = f a := by
  obtain ⟨g,hg⟩ := exists_add_extension f.toAddMonoidHom h
  change ∀ a, g (inWeak p S a) = f a at hg
  refine ⟨{ g with map_one' := ?_, map_mul' := ?_ }, hg⟩
  · simpa using hg 1
  · intro x y
    change g (x*y) = g x * g y
    apply ModPower.ext p; intro n
    obtain ⟨a,ha⟩ := dense x n
    obtain ⟨b,hb⟩ := dense y n
    rw [map_mul (ModPower.mk p n), ← Digits.mk_apply p g ha, ← Digits.mk_apply p g hb, hg, hg,
      ← map_mul, ← map_mul, ← hg]
    apply Digits.mk_apply
    rw [map_mul, map_mul, map_mul, ha, hb]

lemma exists_lift (f : A →+* B) (h : WeaklyComplete p (S.map f)) :
    ∃ g : Weak p S →+* B, ∀ a, g (inWeak p S a) = f a := by
  have := h.hausdorff
  exact exists_ring_extension f fun _ hx =>
    h.exists_sum (hx.map f (fun _ ha => ⟨_,ha,rfl⟩))

def lift (f : A →+* B) (h : WeaklyComplete p (S.map f)) : Weak p S →+* B :=
  (exists_lift f h).choose

@[simp] lemma lift_inWeak (f : A →+* B) (h : WeaklyComplete p (S.map f)) (a : A) :
    lift f h (inWeak p S a) = f a :=
  (exists_lift f h).choose_spec a

lemma inWeak_bijective (h : WeaklyComplete p S) : Function.Bijective (inWeak p S) := by
  have := h.hausdorff
  obtain ⟨g,hg⟩ := exists_lift (S := S) (p := p) (RingHom.id A) (by simpa)
  have e : (inWeak p S).comp g = RingHom.id _ :=
    hom_ext (fun a => congrArg (inWeak p S) (hg a))
  exact ⟨inWeak_injective .., fun w => ⟨g w, DFunLike.congr_fun e w⟩⟩

/-! ### Functoriality -/

variable (p) {T : Subring B} {U : Subring C}

def map (f : A →+* B) (h : S ≤ T.comap f) : Weak p S →+* Weak p T :=
  lift ((inWeak p T).comp f) ((weaklyComplete p T).mono (by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨_, h ha,rfl⟩))

@[simp] lemma map_inWeak (f : A →+* B) (h : S ≤ T.comap f) (a : A) :
    map p f h (inWeak p S a) = inWeak p T (f a) :=
  lift_inWeak ..

lemma map_id (S : Subring A) :
    map p (RingHom.id A) (show S ≤ S.comap _ from fun _ => id) = RingHom.id _ :=
  hom_ext (fun _ => map_inWeak ..)

lemma map_comp (f : A →+* B) (g : B →+* C) (hf : S ≤ T.comap f) (hg : T ≤ U.comap g) :
    map p (g.comp f) (show S ≤ U.comap _ from fun _ ha => hg (hf ha)) =
      (map p g hg).comp (map p f hf) := by
  apply hom_ext; intro
  simp

lemma map_series (f : A →+* B) (h : S ≤ T.comap f) (hx : Growth S x) :
    map p f h (series p hx) = series p (hx.map f h) := by
  have ha := (hasDigits_series p hx).map (map p f h)
  simp only [map_inWeak] at ha
  exact ha.unique (hasDigits_series p (hx.map f h))

lemma reduce_map (f : A →+* B) (h : S ≤ T.comap f) (a : Weak p S) (n : ℕ) :
    reduce p T n (map p f h a) = ModPower.map p n f (reduce p S n a) := by
  obtain ⟨x,hx,rfl⟩ := exists_series a
  rw [map_series, reduce_series, reduce_series, read_map]

lemma map_injective (f : A →+* B) (h : S ≤ T.comap f)
    (hf : ∀ n, Function.Injective (ModPower.map p n f)) :
    Function.Injective (map p f h) := by
  intro a b e
  apply ext; intro n; apply hf n
  rw [← reduce_map p f h, ← reduce_map p f h, e]

lemma map_surjective (f : A →+* B) (h : S ≤ T.comap f) (hf : Function.Surjective f)
    (ht : T ≤ S.map f) :
    Function.Surjective (map p f h) := by
  intro b
  obtain ⟨y,hy,rfl⟩ := exists_series b
  obtain ⟨x,hx,e⟩ := hy.lift f ht hf
  have : y = fun i => f (x i) := (funext e).symm
  subst y
  exact ⟨_, map_series p f h hx⟩

lemma map_bijective (f : A →+* B) (h : S ≤ T.comap f) (hf : Function.Bijective f)
    (ht : T ≤ S.map f) :
    Function.Bijective (map p f h) := by
  refine ⟨map_injective p f h ?_, map_surjective p f h hf.2 ht⟩
  let e := RingEquiv.ofBijective f hf
  have eq : e.symm.toRingHom.comp f = RingHom.id _ :=
    RingHom.ext (fun _ => e.symm_apply_apply _)
  intro n
  have e₁ : (ModPower.map p n e.symm.toRingHom).comp (ModPower.map p n f) = RingHom.id _ := by
    rw [← ModPower.map_comp, eq, ModPower.map_id]
  exact Function.LeftInverse.injective (g := ModPower.map p n e.symm.toRingHom)
    (fun a => DFunLike.congr_fun e₁ a)

def incl {U : Subring A} (h : S ≤ U) : Weak p S →+* Weak p U :=
  map p (RingHom.id A) h

@[simp] lemma incl_inWeak {U : Subring A} (h : S ≤ U) (a : A) :
    incl p h (inWeak p S a) = inWeak p U a :=
  map_inWeak ..

@[simp] lemma reduce_incl {U : Subring A} (h : S ≤ U) (a : Weak p S) (n : ℕ) :
    reduce p U n (incl p h a) = reduce p S n a := by
  erw [incl, reduce_map, ModPower.map_id, RingHom.id_apply]

lemma incl_injective {U : Subring A} (h : S ≤ U) : Function.Injective (incl p h) := by
  intro a b e
  apply ext; intro n
  rw [← reduce_incl p h a, ← reduce_incl p h b, e]

/-! ### Additive maps -/

lemma exists_mapAdd (f : A →+ B) (h : ∀ x, Growth S x → Growth T (fun i => f (x i))) :
    ∃ g : Weak p S →+ Weak p T, ∀ a, g (inWeak p S a) = inWeak p T (f a) :=
  exists_add_extension ((inWeak p T).toAddMonoidHom.comp f)
    (fun x hx => ⟨_, hasDigits_series p (h x hx)⟩)

def mapAdd (f : A →+ B) (h : ∀ x, Growth S x → Growth T (fun i => f (x i))) :
    Weak p S →+ Weak p T :=
  (exists_mapAdd p f h).choose

@[simp] lemma mapAdd_inWeak (f : A →+ B) (h : ∀ x, Growth S x → Growth T (fun i => f (x i))) (a : A) :
    mapAdd p f h (inWeak p S a) = inWeak p T (f a) :=
  (exists_mapAdd p f h).choose_spec a

/-! ### Torsion -/

lemma isRegular (S : Subring A) (h : IsRegular (p:A)) : IsRegular (p : Weak p S) := by
  suffices h₁ : IsLeftRegular (p : Weak p S) by
    refine ⟨h₁, ?_⟩
    intro a b e; apply h₁
    simpa only [mul_comm _ (p : Weak p S)] using e
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro x hx
  apply ext; intro n
  obtain ⟨a,ha⟩ := ModPower.mk_surjective p (n+1) (reduce p S (n+1) x)
  have hd : (p:A)^(n+1) ∣ (p:A)*a := by
    rw [← ModPower.mk_eq_zero, map_mul, ha, map_natCast, ← map_natCast (reduce p S (n+1)),
      ← map_mul, hx, map_zero]
  rw [pow_succ', h.left.dvd_cancel_left] at hd
  rw [map_zero, ← down_reduce x (Nat.le_succ n), ← ha, ModPower.down_mk,
    ModPower.mk_eq_zero]
  exact hd

end Weak
end OAI.NumberTheory.Transcendence.PeriodRelations.MonskyWashnitzer
