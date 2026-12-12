module

public import OAI.NumberTheory.Transcendence.Geo.Smooth.Defs
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs
public import OAI.NumberTheory.Transcendence.Geo.Point.Local
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangent

/-!
# Places and coordinates

Local model for resolution in characteristic zero: a smooth germ.
Every ring used in a test of equivalence will be geometric, i.e.,
the local ring at such a place. We give an elementary account of
order and marked ideals starting from any coordinate system;
here and in the next few files we concentrate on the local ring.

The `Place.A` synonym permits recovering the place automatically
in constructs like `Clean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

open AlgebraicGeometry CategoryTheory

structure Place (k : Type) [Field k] [CharZero k] where
  X : Scheme.{0}
  x : X
  π : X ⟶ Sp k
  smooth : π.SmoothAt x

namespace Place

variable (P : Place k)

def A : Type := P.X.Os P.x

instance : CommRing P.A := inferInstanceAs (CommRing (P.X.Os P.x))
instance : IsLocalRing P.A := inferInstanceAs (IsLocalRing (P.X.Os P.x))

abbrev m : Ideal P.A := IsLocalRing.maximalIdeal P.A

def scalar : k →+* P.A :=
  (P.π.pt (P.X.ptOs P.x)).toRingHom

abbrev dim : ℕ := P.π.rdim P.x

variable {ι : Type}

def Coord (z : ι → P.A) : Prop := P.π.Coord P.x z
def Chart (z : ι → P.A) : Prop := P.π.Chart P.x z

abbrev Diff : Type := P.scalar.Tangent (RingHom.id _)


lemma isUnit_cast {n : ℕ} (hn : n ≠ 0) : IsUnit (n : P.A) := by
  simpa using (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn : (n : k) ≠ 0)).map P.scalar

lemma scalar_eq :
    P.scalar = ((P.π.mapOs P.x).comp ((Sp k).ptOs (P.π P.x)).toRingHom : k →+* P.A) := by
  unfold scalar
  rw [Scheme.pt_ptOs, Sp.toRingHom_map]

omit [CharZero k] in
lemma base_bijective (x : Sp k) :
    Function.Bijective ((Sp k).ptOs x).toRingHom := by
  let e := ((Sp k).ptOs x).toRingHom
  refine ⟨e.injective, ?_⟩
  let p := Sp.pt (RingHom.id k)
  have h : p.support = x := Subsingleton.elim ..
  have h' : p.map e = (Sp k).ptOs x := by
    apply Sp.ptEquiv.injective
    change (p.map _).toRingHom = e
    rw [Sp.toRingHom_map, show p.toRingHom = _ from Sp.toRingHom_pt _, RingHom.comp_id]
  have : e.comp (p.evalOs' x h) = RingHom.id _ := by
    apply Scheme.ptOs_map_injective x
    rw [← Scheme.pt.map_map, Scheme.pt.ptOs_map_evalOs', h', Scheme.pt.map_id]
  exact fun b => ⟨_, RingHom.congr_fun this b⟩

omit [CharZero k] in
lemma base_etale (x : Sp k) :
    ((Sp k).ptOs x).toRingHom.FormallyEtale :=
  RingHom.FormallyEtale.of_bijective (base_bijective x)

lemma eft : P.scalar.EssFiniteType := by
  rw [scalar_eq]
  exact (RingHom.FiniteType.of_surjective _ (base_bijective _).2).essFiniteType.comp
    P.smooth.fpAt.essFiniteType

instance : IsNoetherianRing P.A := by
  let := P.scalar.toAlgebra
  have : Algebra.EssFiniteType k P.A := P.eft
  exact Algebra.EssFiniteType.isNoetherianRing k _

lemma formallySmooth : P.scalar.FormallySmooth := by
  rw [scalar_eq]
  exact (base_etale _).formallySmooth.comp P.smooth.formal

variable {P} {z : ι → P.A} {κ : Type}

lemma coord_iff :
    P.Coord z ↔ P.scalar.FormalCoord z := by
  rw [scalar_eq]
  unfold Coord
  exact ⟨fun h => h.formal.precomp (base_etale _).formallySmooth,
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma chart_iff :
    P.Chart z ↔ P.scalar.FormalChart z := by
  rw [scalar_eq]
  unfold Chart
  exact ⟨fun h => h.formal.precomp (base_etale _),
    fun h => ⟨P.smooth.fpAt, h.of_precomp (base_etale _).formallyUnramified⟩⟩

lemma Chart.coord (h : P.Chart z) : P.Coord z :=
  Scheme.Hom.Chart.coord h

lemma Coord.restrict (h : P.Coord z) {f : κ → ι} (hf : Function.Injective f) :
    P.Coord (z ∘ f) :=
  Scheme.Hom.Coord.restrict h hf

lemma coord_empty [IsEmpty ι] (z : ι → P.A) : P.Coord z :=
  Scheme.Hom.coord_empty.mpr P.smooth

lemma Coord.left {w : κ → P.A} (h : P.Coord (Sum.elim z w)) : P.Coord z :=
  h.restrict Sum.inl_injective

lemma Coord.right {w : κ → P.A} (h : P.Coord (Sum.elim z w)) : P.Coord w :=
  h.restrict Sum.inr_injective

lemma Coord.diff (h : P.Coord z) (d : ι → P.A) :
    ∃ δ : P.Diff, ∀ i, δ (z i) = d i := by
  obtain ⟨δ, e⟩ := (coord_iff.mp h).surjective_evalPi (RingHom.id _) d
  exact ⟨δ, congrFun e⟩

lemma Chart.unique {R : Type} [CommRing R] {f : P.A →+* R}
    (h : P.Chart z) {D D' : P.scalar.Tangent f} (eq : ∀ i, D (z i) = D' (z i)) :
    D = D' :=
  ((chart_iff.mp h).bijective_evalPi f).1 (funext eq)

lemma Diff.mul (δ : P.Diff) (a b : P.A) :
    δ (a * b) = a * δ b + b * δ a := δ.leibniz a b

lemma Diff.pow_step (δ : P.Diff) (a : P.A) (n : ℕ) :
    δ (a ^ (n+1)) = ((n+1 : ℕ) : P.A) * a ^ n * δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, δ.mul, ih, pow_succ]; push_cast; ring

end Place

section Ideal

variable {R S : Type} [CommRing R] [CommRing S] {ι κ : Type}
  {z : ι → R} {I : Ideal R} {a : R}

/-- Ideal generated by a family (short notation). -/
def gen (z : ι → R) := Ideal.span (Set.range z)

/-- Principal ideal. -/
def van (a : R) := Ideal.span ({a} : Set R)

lemma mem_gen (z : ι → R) (i : ι) : z i ∈ gen z :=
  Ideal.subset_span (Set.mem_range_self i)

lemma gen_le : gen z ≤ I ↔ ∀ i, z i ∈ I :=
  Ideal.span_le.trans Set.range_subset_iff

lemma gen_comp {f : κ → ι} (hf : Function.Surjective f) (z : ι → R) :
    gen (z ∘ f) = gen z := by rw [gen, hf.range_comp]; rfl

lemma map_gen (f : R →+* S) (z : ι → R) :
    (gen z).map f = gen (f ∘ z) := by rw [gen, Ideal.map_span, ← Set.range_comp]; rfl

lemma gen_elim (z : ι → R) (w : κ → R) : gen (Sum.elim z w) = gen z ⊔ gen w := by
  refine eq_of_forall_ge_iff fun J => ?_
  simp [gen_le, Sum.forall]

lemma gen_empty [IsEmpty ι] (z : ι → R) : gen z = ⊥ :=
  bot_unique (gen_le.mpr isEmptyElim)

lemma gen_const [Nonempty ι] (a : R) : gen (fun _ : ι => a) = van a := by
  rw [gen, Set.range_const]; rfl

lemma van_le : van a ≤ I ↔ a ∈ I := Ideal.span_singleton_le_iff_mem _

lemma mem_van (a : R) : a ∈ van a := van_le.mp le_rfl

lemma mem_van_iff {b : R} : b ∈ van a ↔ a ∣ b := Ideal.mem_span_singleton

lemma van_mul (a b : R) : van (a*b) = van a * van b :=
  (Ideal.span_singleton_mul_span_singleton ..).symm

lemma van_pow (a : R) (n : ℕ) : van (a^n) = van a ^ n :=
  (Ideal.span_singleton_pow ..).symm

lemma van_eq_top : van a = ⊤ ↔ IsUnit a := Ideal.span_singleton_eq_top

lemma van_one : van (1 : R) = ⊤ := van_eq_top.mpr isUnit_one

lemma map_van (f : R →+* S) (a : R) : (van a).map f = van (f a) := by
  rw [van, Ideal.map_span, Set.image_singleton]; rfl

lemma sup_proper [IsLocalRing R] {J : Ideal R}
    (hi : I ≠ ⊤) (hj : J ≠ ⊤) : I ⊔ J ≠ ⊤ :=
  ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal R).ne_top
    (sup_le (IsLocalRing.le_maximalIdeal hi) (IsLocalRing.le_maximalIdeal hj))

lemma proper_of_le {J : Ideal R}
    (h : I ≤ J) (hj : J ≠ ⊤) : I ≠ ⊤ := ne_top_of_le_ne_top hj h

end Ideal

variable {P : Place k} {H C : Ideal P.A} {c : ℕ} {ι : Type}

lemma Place.proper (P : Place k) : P.m ≠ ⊤ := (IsLocalRing.maximalIdeal.isMaximal _).ne_top

lemma le_m (h : H ≠ ⊤) : H ≤ P.m := IsLocalRing.le_maximalIdeal h

lemma le_m_iff : H ≤ P.m ↔ H ≠ ⊤ := ⟨fun h => proper_of_le h P.proper, le_m⟩

/-- Ideal of a smooth center of codimension `c`.
True for all `c` for the unit ideal. -/
def Clean (H : Ideal P.A) (c : ℕ) : Prop :=
  H ≠ ⊤ → ∃ z : Fin c → P.A, P.Coord z ∧ gen z = H

def Neat (H : Ideal P.A) : Prop := ∃ c, Clean H c

lemma Clean.neat (h : Clean H c) : Neat H := ⟨_, h⟩

lemma Place.Coord.clean [Finite ι] {z : ι → P.A} (hz : P.Coord z) :
    Clean (gen z) (Nat.card ι) := by
  let e := (Finite.equivFin ι).symm
  exact fun _ => ⟨z ∘ e, hz.restrict e.injective, gen_comp e.surjective _⟩

lemma Place.Coord.clean_fin {z : Fin c → P.A} (hz : P.Coord z) : Clean (gen z) c :=
  fun _ => ⟨z, hz, rfl⟩

lemma clean_top : Clean (P := P) ⊤ c := fun h => (h rfl).elim
lemma neat_top : Neat (P := P) ⊤ := ⟨0, clean_top⟩

lemma clean_bot : Clean (P := P) ⊥ 0 :=
  fun _ => ⟨_, P.coord_empty 0, gen_empty _⟩

lemma neat_bot : Neat (P := P) ⊥ := clean_bot.neat

lemma Clean.exists_generator (h : Clean H 1) : ∃ t, van t = H := by
  by_cases he : H = ⊤
  · exact ⟨1, van_one.trans he.symm⟩
  obtain ⟨z, _, rfl⟩ := h he
  refine ⟨z 0, le_antisymm (van_le.mpr (mem_gen _ _)) (gen_le.mpr fun i => ?_)⟩
  rw [Subsingleton.elim i 0]; exact mem_van _

/-- Differential preserves ideal. -/
def Logs (δ : P.Diff) (H : Ideal P.A) : Prop :=
  ∀ ⦃x⦄, x ∈ H → δ x ∈ H

lemma gen_induction {R : Type} [CommRing R] {z : ι → R} {p : R → Prop}
    (gen : ∀ i, p (z i))
    (zero : p 0)
    (add : ∀ x y, p x → p y → p (x+y))
    (mul : ∀ a x, x ∈ Resolution.gen z → p x → p (a*x))
    {x} (hx : x ∈ Resolution.gen z) : p x :=
  Submodule.span_induction (p := fun x _ => p x) (by rintro _ ⟨i, rfl⟩; exact gen i)
    zero (fun x y _ _ => add x y) mul hx

lemma diff_gen {z : ι → P.A} {δ : P.Diff}
    (h : gen z ≤ H) (d : ∀ i, δ (z i) ∈ H)
    {x} (hx : x ∈ gen z) : δ x ∈ H := by
  refine gen_induction (p := fun x => δ x ∈ H) d (by simp) ?_ ?_ hx
  · intro x y hx hy
    rw [map_add]; exact H.add_mem hx hy
  · intro a x hx ih
    rw [δ.mul]
    exact H.add_mem (H.mul_mem_left _ ih) (H.mul_mem_right _ (h hx))

lemma logs_gen {z : ι → P.A} {δ : P.Diff}
    (d : ∀ i, δ (z i) ∈ gen z) : Logs δ (gen z) :=
  fun _ hx => diff_gen le_rfl d hx

lemma card_ne_add_one [Finite ι] (i : ι) :
    Nat.card {j // j ≠ i} + 1 = Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← Fintype.card_option]
  exact Fintype.card_congr (Equiv.optionSubtypeNe i)

/-! ## Exchange -/

variable [Finite ι]

private lemma exchange_one {a : P.A} (w : ι → P.A)
    (h : H ⊔ gen w ≤ P.m) (ha : a ∈ H ⊔ gen w)
    {δ : P.Diff} (dH : Logs δ H) (da : δ a ∉ P.m) :
    ∃ i : ι, gen w ≤ H ⊔ van a ⊔ gen (fun j : {j // j ≠ i} => w j) := by
  classical
  cases nonempty_fintype ι
  obtain ⟨x, hx, y, hy, e⟩ := Submodule.mem_sup.mp ha
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun P.A).mp hy
  simp only [smul_eq_mul] at e
  have : ∃ i, IsUnit (b i) := by
    by_contra! hb
    apply da
    rw [← e, map_add, map_sum]
    refine P.m.add_mem (h (Submodule.mem_sup_left (dH hx))) (P.m.sum_mem fun i _ => ?_)
    rw [δ.mul]
    exact P.m.add_mem (P.m.mul_mem_right _ (hb i))
      (P.m.mul_mem_right _ (h (Submodule.mem_sup_right (mem_gen w i))))
  obtain ⟨i, hi⟩ := this
  let v : {j // j ≠ i} → P.A := fun j => w j
  let J := H ⊔ van a ⊔ gen v
  refine ⟨i, gen_le.mpr fun j => ?_⟩
  have hh : ∀ j : {j // j ≠ i}, w j ∈ J :=
    fun j => Submodule.mem_sup_right (mem_gen v j)
  by_cases hji : j ≠ i
  · exact hh ⟨j, hji⟩
  rw [not_ne_iff.mp hji]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i] at e
  have ha' : a ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_right (mem_van _))
  have hx' : x ∈ J := Submodule.mem_sup_left (Submodule.mem_sup_left hx)
  have hs : ∑ j : {j // j ≠ i}, b j * w j ∈ J :=
    J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
  rwa [← e, J.add_mem_iff_right hx', J.add_mem_iff_left hs,
    J.unit_mul_mem_iff_mem hi] at ha'

private lemma exchange_fin (w : ι → P.A) (h : gen w ≤ P.m)
    {n : ℕ} {z : Fin n → P.A} (hz : P.Coord z) (le : gen z ≤ gen w) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      n + Nat.card κ = Nat.card ι ∧ gen z ⊔ gen v = gen w := by
  induction n with
  | zero => exact ⟨ι, inferInstance, w, zero_add _, sup_eq_right.mpr le⟩
  | succ n ih =>
    let z' := z ∘ Fin.succ
    have hzz : gen z' ≤ gen z := gen_le.mpr fun i => mem_gen z _
    obtain ⟨κ, _, v, card, eq⟩ := ih (hz.restrict (Fin.succ_injective n)) (hzz.trans le)
    change gen z' ⊔ gen v = _ at eq
    obtain ⟨δ, hδ⟩ := hz.diff (fun i => if i = 0 then 1 else 0)
    have hd : Logs δ (gen z') := logs_gen fun i => by simp [z', hδ]
    have hu : δ (z 0) ∉ P.m := by
      rw [hδ, ite_eq_left rfl]
      exact fun hh => hh isUnit_one
    rw [← eq] at h le ⊢
    obtain ⟨i, hi⟩ := exchange_one v h (le (mem_gen _ _)) hd hu
    refine ⟨{j // j ≠ i}, inferInstance, fun j => v j, ?_, ?_⟩
    · rw [← card, ← card_ne_add_one i]; omega
    refine le_antisymm (sup_le le (le_trans (gen_le.mpr fun j => mem_gen v j.val) (le_sup_right (b := gen v))))
      (sup_le (hzz.trans le_sup_left) (hi.trans (sup_le_sup ?_ le_rfl)))
    exact sup_le hzz (van_le.mpr (mem_gen z _))

lemma Clean.extend_gen (h : Clean C c) (ne : C ≠ ⊤)
    {z : ι → P.A} (hz : P.Coord z) (le : gen z ≤ C) :
    ∃ (κ : Type) (_ : Finite κ) (v : κ → P.A),
      Nat.card ι + Nat.card κ = c ∧ gen z ⊔ gen v = C := by
  obtain ⟨w, _, rfl⟩ := h ne
  let e := (Finite.equivFin ι).symm
  simpa only [Nat.card_fin, gen_comp e.surjective] using
    exchange_fin w (le_m ne) (hz.restrict e.injective) (by rw [gen_comp e.surjective]; exact le)

lemma Clean.codim_le {d : ℕ} (h : Clean H d) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : d ≤ c := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, _⟩ := hc.extend_gen ne hz le
  rw [← card, Nat.card_fin]; exact Nat.le_add_right _ _

lemma Clean.eq_of_le (h : Clean H c) (hc : Clean C c)
    (le : H ≤ C) (ne : C ≠ ⊤) : H = C := by
  obtain ⟨z, hz, rfl⟩ := h (proper_of_le le ne)
  obtain ⟨κ, _, v, card, eq⟩ := hc.extend_gen ne hz le
  have : IsEmpty κ := by
    by_contra! dn
    have : 0 < Nat.card κ := Nat.card_pos
    rw [Nat.card_fin] at card
    omega
  rwa [gen_empty v, sup_bot_eq] at eq

lemma Clean.codim_unique {d : ℕ} (h : Clean H c) (h' : Clean H d)
    (ne : H ≠ ⊤) : c = d :=
  (h.codim_le h' le_rfl ne).antisymm (h'.codim_le h le_rfl ne)

end OAI.NumberTheory.Transcendence.Resolution
