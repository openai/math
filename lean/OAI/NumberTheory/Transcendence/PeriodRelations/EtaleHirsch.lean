module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Hirsch
public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum

/-!
# Leray–Hirsch for a finite basis

Extends `Deep/ProjectiveLine/Hirsch` from a pair to a finite family of classes.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.EtaleHirsch

open Et Et.Hirsch

variable {X X' S : Scheme.{0}}

section sum

variable {I : Type*} {K : Cx} {L : Cx} {i : ℤ}

lemma pushK_sum (s : Finset I) (f : I → (K ⟶ₖ L)) (x : coeH X K i) :
    pushK X (∑ a ∈ s, f a) x = ∑ a ∈ s, pushK X (f a) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pushK_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pushK_add, ih]

variable [Fintype I]

open Cx.sum in
lemma bijective_sum (X : Scheme.{0}) (K : I → Cx) (i : ℤ) :
    Function.Bijective (fun x : ∀ a, coeH X (K a) i => ∑ a, pushK X (ι K a) (x a)) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y a => pushK X (π K a) y, ?_, ?_⟩
  · intro x
    funext a
    simp only [map_sum, pushK_comp]
    rw [Finset.sum_eq_single a, π_ι, pushK_id]
    · intro b _ h
      rw [π_ι_ne (Ne.symm h), pushK_zero]
    · simp
  · intro x
    simp only [pushK_comp, ← pushK_sum]
    convert pushK_id X x
    apply Cx.Hom.ext
    intro j y
    rw [Cx.Hom.sum_f, AddMonoidHom.finsetSum_apply]
    exact sum_ι_π Finset.univ y (by simp)

end sum

variable {I : Type*} (R : Type*) [CommRing R] (d : I → ℤ)

/-- The split complex with one generator per i. -/
abbrev formal := Cx.sum fun a => Cx.single (d a) R

lemma formal_bounded [Finite I] : (formal R d).BoundedBelow := by
  obtain ⟨i, hi⟩ := (Set.finite_range d).bddBelow
  exact ⟨i, Cx.sum.isGE (fun a _ h => Cx.single.isGE _ (h.trans_le (hi ⟨a,rfl⟩)))⟩

def gen (a : I) : (formal R d).H (d a) :=
  (Cx.sum.ι _ a).H _ (one R (d a))

variable {R d}

/-- Any classes admit linear realization. -/
lemma realize {K : Cx} [K.Scalar R] (x : ∀ a, K.H (d a)) :
    ∃ k : formal R d ⟶ₖ K, k.Linear R ∧ ∀ a, k.H _ (gen R d a) = x a := by
  choose k hk e using fun a => realize_one (R := R) (x a)
  refine ⟨Cx.sum.desc k, Cx.sum.linear_iff.mpr ?_, ?_⟩
  · simpa only [Cx.sum.desc_ι]
  · simpa only [gen, Cx.sum.desc_ι_H]

variable [Fintype I]

-- Factor the definition to avoid costly definitional reductions
-- on the particular cohomology groups during kernel replay.
abbrev pairingSum
    {A : I → Type*} {B : I → Type*} {C : Type*}
    [∀ a, AddCommGroup (A a)] [∀ a, AddCommGroup (B a)] [AddCommGroup C]
    (μ : ∀ a, A a →+ B a →+ C) (b : ∀ a, B a) :
    (∀ a, A a) →+ C :=
  .mk' (fun x => ∑ a, μ a (x a) (b a)) (fun _ _ => by simp [Finset.sum_add_distrib])

def join (X : Scheme.{0}) (R : Type*) [CommRing R] (d : I → ℤ) (i : ℤ) :
    (∀ a, cohom R X (i - d a)) →+ coeH X (formal R d) i :=
  pairingSum (fun a => act (sub_add_cancel i (d a))) (fun a => constant X (gen R d a))

lemma join_apply (i : ℤ) (x : ∀ a, cohom R X (i - d a)) :
    join X R d i x =
      ∑ a, act (sub_add_cancel i (d a)) (x a) (constant X (gen R d a)) :=
  rfl

lemma join_bijective (X : Scheme.{0}) (R : Type*) [CommRing R] (d : I → ℤ) (i : ℤ) :
    Function.Bijective (join X R d i) := by
  convert (bijective_sum X _ i).comp
    (Function.Bijective.piMap fun a => act_bijective R X (sub_add_cancel i (d a))) using 1
  funext x
  simp only [join_apply, gen, Function.comp_apply, Pi.map_apply,
    pushK_act _ Cx.sum.linear_ι, pushK_constant]

/-- Leray-Hirsch map on left coefficients (class pulled from base, times fiber class). -/
def expand (f : X ⟶ S) (c : ∀ a, cohom R X (d a)) (i : ℤ) :
    (∀ a, cohom R S (i - d a)) →ₗ[R] cohom R X i where
  toFun x := ∑ a, cupH (sub_add_cancel i (d a)) (pullH R f _ (x a)) (c a)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private lemma expand_apply (f : X ⟶ S) (c : ∀ a, cohom R X (d a))
    (i : ℤ) (x : ∀ a, cohom R S (i - d a)) :
    expand f c i x = ∑ a, cupH (sub_add_cancel i (d a)) (pullH R f _ (x a)) (c a) :=
  rfl

lemma send_join (f : X ⟶ S) {c : ∀ a, cohom R X (d a)}
    {k : formal R d ⟶ₖ cochain R X} (hk : k.Linear R)
    (hc : ∀ a, k.H _ (gen R d a) = c a)
    (i : ℤ) (x : ∀ a, cohom R S (i - d a)) :
    send f k i (join S R d i x) = expand f c i x := by
  rw [join_apply, expand_apply, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [send_act f k hk, send_constant, hc]

lemma send_pushK_join (f : X ⟶ S) {K : Cx} [K.Scalar R] {c : ∀ a, cohom R X (d a)}
    {k : K ⟶ₖ cochain R X} (hk : k.Linear R)
    {l : formal R d ⟶ₖ K} (hl : l.Linear R)
    (hc : ∀ a, k.H _ (l.H _ (gen R d a)) = c a)
    (i : ℤ) (x : ∀ a, cohom R S (i - d a)) :
    send f k i (pushK S l (join S R d i x)) = expand f c i x := by
  rw [join_apply, expand_apply, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [pushK_act l hl, pushK_constant, send_act f k hk, send_constant, hc]

lemma expand_bijective_iff (f : X ⟶ S) {c : ∀ a, cohom R X (d a)}
    {k : formal R d ⟶ₖ cochain R X} (hk : k.Linear R)
    (hc : ∀ a, k.H _ (gen R d a) = c a) (i : ℤ) :
    Function.Bijective (expand f c i) ↔ Function.Bijective (send f k i) := by
  rw [← (join_bijective S R d i).of_comp_iff]
  apply iff_of_eq
  congr 1
  exact funext fun x => (send_join f hk hc i x).symm

universe u

/-- Proper case: test the splitting on geometric fibers. -/
lemma expand_bijective {R : Type u} [CommRing R] [EtProperBaseChange.{u}]
    (f : X ⟶ S) [IsProper f] (t : IsAddTorsion R)
    (c : ∀ a, cohom R X (d a))
    (h : ∀ {L : Type} [Field L] [IsAlgClosed L] (z : Sp L ⟶ S),
      ∃ (Y : Scheme.{0}) (g : Y ⟶ Sp L) (l : Y ⟶ X),
        IsPullback l g f z ∧
        ∀ i, Function.Bijective (expand g (fun a => pullH R l _ (c a)) i))
    (i : ℤ) :
    Function.Bijective (expand f c i) := by
  obtain ⟨k,hk,hc⟩ := realize (R := R) c
  rw [expand_bijective_iff f hk hc]
  refine bijective_send_of_fiber t k ?_ i
  intro L _ _ z
  obtain ⟨Y,g,l,sq,a⟩ := h z
  refine ⟨Y,g,l,sq,fun j => ?_⟩
  let p := OAI.NumberTheory.Transcendence.OverPoint.ofPoint (default : Sp L)
  have e : ∀ b, ((pull R l).comp k).H _ (gen R d b) = pullH R l _ (c b) := by
    intro b
    rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply, hc]
    rfl
  convert ((expand_bijective_iff g ((pull_linear R R l).comp hk) e j).mp (a j)).comp
    (qiso_constant (formal_bounded R d) (isStrictCenter_field p.center).etCenter j) using 1
  exact funext fun x => (send_constant g _ x).symm

/-! ### Coordinates for formal basis -/

open Cx

def pack (R : Type*) [CommRing R] (d : I → ℤ) (i : ℤ) :
    ({a // d a = i} → R) →ₗ[R] (formal R d).H i where
  toFun x := ∑ a, x a • ((formal R d).reindexH a.2 (gen R d a.1))
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [mul_smul, Finset.smul_sum]

omit [Fintype I] in
private def coord (a : I) {i} (h : d a = i) : (formal R d).H i →ₗ[R] R where
  toFun x := single.HEquiv _ _ ((sum.π _ a).H _ ((formal R d).reindexH h.symm x))
  map_add' _ _ := by rw [map_add, map_add, map_add]
  map_smul' := by
    subst i
    intro r x
    change (single.HEquiv _ _) ((sum.π _ a).H (d a) (r • x)) = _
    rw [sum.linear_π.H_smul, single.HEquiv_smul]
    rfl

omit [Fintype I] in
private lemma coord_ext {i} {x y : (formal R d).H i}
    (h : ∀ a e, coord a e x = coord a e y) : x = y := by
  apply sum.H_ext
  intro a
  by_cases e : d a = i
  · subst i
    exact (single.HEquiv ..).injective (h a rfl)
  · have : Subsingleton ((single (d a) R).E i) := single.subsingleton (Ne.symm e)
    exact Subsingleton.elim ..

omit [Fintype I] in
private lemma coord_zero (a b : I) (hab : a ≠ b) {i} (h : d a = i) (h' : d b = i) :
    coord a h ((formal R d).reindexH h' (gen R d b)) = 0 := by
  have hx : (sum.π _ a).H (d b) (gen R d b) = 0 := sum.π_ι_H_ne hab _
  have he : ∀ {i} (e : d b = i), (sum.π _ a).H _ ((formal R d).reindexH e (gen R d b)) = 0 := by
    rintro _ rfl
    exact hx
  subst i
  exact (congrArg (single.HEquiv _ _) (he h')).trans (map_zero _)

private lemma coord_pack (a : I) {i} (h : d a = i) (x) :
    coord a h (pack R d i x) = x ⟨a,h⟩ := by
  subst i
  have hx : coord a (rfl : d a = _) (gen R d a) = 1 := by
    change single.HEquiv _ _ ((sum.π _ a).H _ (gen R d a)) = _
    rw [gen, sum.π_ι_H, one, AddEquiv.apply_symm_apply]
  simp only [pack, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul]
  rw [Finset.sum_eq_single ⟨a,rfl⟩]
  · exact (congrArg (x ⟨a,rfl⟩ * ·) hx).trans (mul_one _)
  · rintro ⟨b,hb⟩ _ h
    rw [coord_zero, smul_zero]
    exact fun e => h (Subtype.ext e.symm)
  · simp

lemma pack_bijective (R : Type*) [CommRing R] (d : I → ℤ) (i) :
    Function.Bijective (pack R d i) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨fun x a => coord a.val a.2 x,
      fun x => funext fun a => coord_pack a.val a.2 x,
      fun _ => coord_ext fun a e => coord_pack a e _⟩

lemma H_pack {K : Cx} [K.Scalar R] {c : ∀ a, K.H (d a)}
    {k : formal R d ⟶ₖ K} (hk : k.Linear R)
    (hc : ∀ a, k.H _ (gen R d a) = c a)
    (i : ℤ) (x) :
    k.H i (pack R d i x) = ∑ a, x a • (K.reindexH a.2 (c a.1)) := by
  have (a : I) {j} (e : d a = j) :
      k.H j ((formal R d).reindexH e (gen R d a)) = K.reindexH e (c a) := by
    subst j
    exact hc a
  simp only [pack, LinearMap.coe_mk, AddHom.coe_mk, map_sum, hk.H_smul, this]

end OAI.NumberTheory.Transcendence.PeriodRelations.EtaleHirsch
