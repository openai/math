module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Continuity
public import OAI.NumberTheory.Transcendence.Geo.Topos.BaseChangeMore
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
import OAI.NumberTheory.Transcendence.Geo.Topos.CxShConst
import OAI.NumberTheory.Transcendence.Geo.Topos.AbSingle
import OAI.NumberTheory.Transcendence.Geo.Cx.FiberColim
import OAI.NumberTheory.Transcendence.Geo.Cx.Trunc

/-!
# The comparison defect

Formalize the properties of this functor used for dévissage. A first
consequence: reduce comparisons with finite coefficients to primes.

* `Test` is an additive exact test functor preserving quasi-isomorphisms
  and lower bounds. The comparison question is vanishing of the homology
  of such a functor, the `defect`.
* `Test.finite` reduces single-degree finite constant coefficients
  to ℤ/p by extensions. Hence `Geom.Compare.finite`, `Et.qiso_pull_zmod`.
* `continuous_defect`: if both sites are cohomologically compact, defect
  is continuous (commutes, on homology, with filtered colimits on stalk
  homology; complexes uniformly bounded below).
* `Test.Continuous.const`: then the prime-field tests suffice also for
  general bounded below complexes of constants, for a fixed torsion
  bound n. Use exact sequences for shifts, finite subgroups for the
  single-term reduction, and exact sequences of stupid truncations
  to pass to arbitrary complexes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence

universe s t u v w
variable {S : Site.{s}} {T : Site.{t}}

namespace Deep.PBC

/-- A test functor on complexes. -/
structure Test (S : Site.{s}) where
  obj : CxSh.{s, u} S → Cx.{v}
  map : ∀ {A B : CxSh.{s, u} S}, A.Hom B → (obj A ⟶ₖ obj B)
  id (A) : map (.id A) = .id _
  comp {A B C : CxSh.{s, u} S} (g : B.Hom C) (f : A.Hom B) : map (g.comp f) = (map g).comp (map f)
  add {A B : CxSh.{s, u} S} (f g : A.Hom B) : map (f+g) = map f + map g
  qiso {A B : CxSh.{s, u} S} {f : A.Hom B} : f.Qiso → (map f).Qiso
  shortExact {A B C : CxSh.{s, u} S} {f : A.Hom B} {g : B.Hom C} :
    CxSh.ShortExact f g → Cx.ShortExact (map f) (map g)
  isGE {A : CxSh.{s, u} S} {d} : A.IsGE d → (obj A).IsGE d

namespace Test
variable (D : Test.{s, u, v} S)

def Continuous : Prop :=
  ∀ {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{s, u} S} {F : CxSh.{s, u} S}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom F)
    (_refl : ∀ i, f (le_refl i) = .id _)
    (_trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (_comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (_bdA : ∀ i, (A i).IsGE d) (_bdF : F.IsGE d)
    (_stalk : ∀ p, Cx.IsHColim (fun _ _ h => (f h).app p) (fun i => (g i).app p)),
    Cx.IsHColim (fun _ _ h => D.map (f h)) (fun i => D.map (g i))

/-- The property tested. -/
def Good (A : CxSh.{s, u} S) : Prop := (D.obj A).Acyclic

variable {A B C : CxSh.{s, u} S}

lemma zero : D.map (0 : A.Hom B) = 0 :=
  add_right_cancel ((D.add 0 0).symm.trans (by rw [add_zero, zero_add]))

lemma iff_qiso (f : A.Hom B) (hf : f.Qiso) :
    D.Good A ↔ D.Good B := (D.qiso hf).acyclic_iff

lemma of_acyclic (ha : ∀ p, (A.stalk p).Acyclic) :
    D.Good A := by
  have h : (0 : A.Hom A).Qiso := fun p i =>
    ⟨fun _ _ _ => (ha p i).elim .., fun _ => ⟨0, (ha p i).elim ..⟩⟩
  have q := D.qiso h
  rw [D.zero] at q
  exact fun i => ⟨fun x y => (q i).1 (by simp)⟩

lemma of_shortExact {f : A.Hom B} {g : B.Hom C} (h : CxSh.ShortExact f g)
    (ha : D.Good A) (hc : D.Good C) :
    D.Good B :=
  fun i => Cx.zero_of_exact_zero ((D.shortExact h).exact_mid i) (ha i) (hc i)

lemma shortExact_iff {f : A.Hom B} {g : B.Hom C} (h : CxSh.ShortExact f g)
    (hb : D.Good B) :
    D.Good A ↔ D.Good C :=
  ⟨fun ha => ((D.shortExact h).qiso_g_iff.mpr ha).acyclic_iff.mp hb,
   fun hc => ((D.shortExact h).qiso_f_iff.mpr hc).acyclic_iff.mpr hb⟩

lemma Continuous.of_colim {D : Test.{s, u, v} S} (hD : Continuous.{s, u, v, w} D)
    {I : Type w} [Preorder I] [IsDirectedOrder I] [Nonempty I]
    {A : I → CxSh.{s, u} S} {F : CxSh.{s, u} S}
    (f : ∀ ⦃i j⦄, i ≤ j → (A i).Hom (A j)) (g : ∀ i, (A i).Hom F)
    (refl : ∀ i, f (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h))
    (comm : ∀ {i j} (h : i ≤ j), (g j).comp (f h) = g i)
    (d : ℤ) (bdA : ∀ i, (A i).IsGE d) (bdF : F.IsGE d)
    (stalk : ∀ p, Cx.IsHColim (fun _ _ h => (f h).app p) (fun i => (g i).app p))
    (ha : ∀ i, D.Good (A i)) :
    D.Good F := by
  intro n
  constructor
  intro x y
  obtain ⟨i, x', y', rfl, rfl⟩ := (hD f g refl trans comm d bdA bdF stalk n).surj₂ x y
  rw [(ha i n).elim x' y']

end Test

attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg

/-- The defect of comparison, as test functor. -/
def defect (j : Geom T S) : Test.{s, u, max s t u} S where
  obj A := Cx.fiber (j.pullCxArrow A).rg
  map f := Cx.fiber.map _ _ (j.compare_naturality f).symm
  id A := by
    refine Eq.trans ?_ Cx.fiber.map_id
    exact Cx.fiber.map_congr_sq (by simp) (by simp)
  comp g f := by
    rw [Cx.fiber.map_comp]
    apply Cx.fiber.map_congr_sq
    · exact CxSh.Hom.rg_comp ..
    · rw [Geom.pullCxHom_comp, CxSh.Hom.rg_comp]
  add f g := by
    ext n x <;> simp [CxSh.Hom.rg_add, Geom.pullCxHom_add]
  qiso h := Cx.fiber.qiso_map _ h.rg (h.pullCxHom j).rg
  shortExact h := by exact Cx.fiber.shortExact_map _ _ h.rg (h.pullCx j).rg
  isGE {A d} h := by
    simpa only [min_eq_left (show d ≤ d+1 by omega)] using Cx.fiber.isGE
      (f := (j.pullCxArrow A).rg) h.Rsections (h.pullCx j).Rsections

lemma defect_good (j : Geom T S) (A : CxSh S) :
    (defect j).Good A ↔ j.Compare A := Cx.fiber.acyclic_iff

lemma continuous_defect (j : Geom T S)
    (hS : CohCompactSite.{s, w, u} S) (hT : CohCompactSite.{t, w, u} T) :
    Test.Continuous.{s, u, _, w} (defect j) := by
  intro I _ _ _ A F f g hr ht hc d b b' hs
  have hs₁ := hS f g hr ht hc d b b' hs
  have hs₂ := hT (fun _ _ h => j.pullCxHom (f h)) (fun i => j.pullCxHom (g i))
    (fun i => by rw [hr, Geom.pullCxHom_id])
    (fun h e => by rw [ht h e, Geom.pullCxHom_comp])
    (fun h => by rw [← Geom.pullCxHom_comp, hc])
    d (fun i => (b i).pullCx j) (b'.pullCx j) (fun p => hs (j p))
  exact hs₁.fiber hs₂ _ _
    (fun h => (j.compare_naturality (f h)).symm) (fun i => (j.compare_naturality (g i)).symm)
    (fun i => show (defect j).map _ = _ by rw [hr, Test.id]; rfl)
    (fun h e => show (defect j).map _ = _ by rw [ht h e, Test.comp]; rfl)
    (fun h => show _ = (defect j).map _ by rw [← hc h, Test.comp]; rfl)

lemma single_equiv {A : Type*} {B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (i : ℤ) :
    (Cx.single.map i e.toAddMonoidHom).Qiso :=
  Cx.Hom.qiso_of_bijective _ fun _ =>
    ⟨Cx.single.map_f_injective _ _ _ e.injective, Cx.single.map_f_surjective _ _ _ e.surjective⟩

namespace Test

variable (D : Test.{s, u, v} S)

/-- Prime-field tests (in degree zero). -/
def PrimeTests (n : ℕ) : Prop :=
  ∀ (p : ℕ), p.Prime → p ∣ n →
  ∀ (A : Type u) [AddCommGroup A], (ZMod p ≃+ A) → D.Good (.const S (Cx.single 0 A))

lemma finite {n : ℕ} (test : D.PrimeTests n)
    {A : Type u} [AddCommGroup A] [Finite A] (h : ∀ x : A, n • x = 0) :
    D.Good (.const S (Cx.single 0 A)) := by
  induction hA : Nat.card A using Nat.strong_induction_on generalizing A with | _ d ih =>
  by_cases hA₁ : Nat.card A = 1
  · have : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hA₁).1
    refine D.of_acyclic fun _ i => ?_
    have : Subsingleton ((Cx.single 0 A).E i) :=
      ⟨fun _ _ => Cx.single.ext (Subsingleton.elim ..)⟩
    exact inferInstanceAs (Subsingleton ((Cx.single 0 A).H i))
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hA₁
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card' p hpd
  let H := AddSubgroup.zmultiples x
  have hcard : Nat.card H = p := (Nat.card_zmultiples x).trans hx
  have he : Function.Exact H.subtype (QuotientAddGroup.mk' H) := by
    intro y
    exact (QuotientAddGroup.eq_zero_iff ..).trans
      ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.2⟩
  refine D.of_shortExact ((Cx.single.shortExact_map 0 _ _ H.subtype_injective he
    (QuotientAddGroup.mk'_surjective H)).const S) ?_ ?_
  · exact test p hp (hx ▸ addOrderOf_dvd_of_nsmul_eq_zero (h x)) H
      (hcard ▸ zmodAddCyclicAddEquiv (G := H) inferInstance)
  · have hd : Nat.card (A ⧸ H) < d := by
      rw [← hA, H.card_eq_card_quotient_mul_card_addSubgroup, hcard]
      exact lt_mul_of_one_lt_right Nat.card_pos hp.one_lt
    refine ih _ hd (fun y => ?_) rfl
    obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective H y
    rw [← map_nsmul, h, map_zero]

end Test
end Deep.PBC

open Deep.PBC

lemma Geom.Compare.finite (j : Geom T S) {n : ℕ}
    (test : ∀ (p : ℕ), p.Prime → p ∣ n → j.Compare (.const S (Cx.single 0 (ZMod p))))
    {A : Type u} [AddCommGroup A] [Finite A] (h : ∀ x : A, n • x = 0) :
    j.Compare (.const S (Cx.single 0 A)) := by
  rw [← defect_good]
  refine Test.finite _ ?_ h
  intro p hp hd B _ e
  rw [defect_good]
  exact (of_qiso j _ ((single_equiv e 0).const S)).mp (test p hp hd)

namespace Et
open AlgebraicGeometry CategoryTheory

variable {X Y : Scheme.{0}}

lemma qiso_pull_finite (f : X ⟶ Y) {n : ℕ}
    (test : ∀ (p : ℕ), p.Prime → p ∣ n → (pull (ZMod p) f).Qiso)
    {A : Type u} [AddCommGroup A] [Finite A] (h : ∀ x : A, n • x = 0) :
    (pull A f).Qiso :=
  compare_pull_iff.mp (Geom.Compare.finite _
    (fun p hp hd => compare_pull_iff.mpr (test p hp hd)) h)

lemma qiso_pull_zmod (f : X ⟶ Y) {n : ℕ} (hn : 0 < n)
    (test : ∀ (p : ℕ), p.Prime → p ∣ n → (pull (ZMod p) f).Qiso) :
    (pull (ZMod n) f).Qiso := by
  have : NeZero n := ⟨hn.ne'⟩
  exact qiso_pull_finite f test fun x => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

end Et

namespace Deep.PBC.Test

variable (D : Test.{s, u, v} S)
variable (A : Type u) [AddCommGroup A]

open Cx

private lemma shifted_single (i : ℤ) :
    ∃ f : single i A ⟶ₖ (single (i+(-1)) A).shift (-1), f.Qiso := by
  let g := (shift.mk (show i+(-1) = i+(-1) from rfl)).comp (single.mk (i+(-1)) (A := A))
  have h (x : A) : ((single (i+(-1)) A).shift (-1)).Cycle (g x) :=
    (shift.cycle_val _).mp (single.cycle _)
  refine ⟨single.desc g h, Hom.qiso_of_bijective _ (fun n => ?_)⟩
  by_cases e : n = i
  · subst n
    rw [single.desc_f]
    constructor
    · intro x y hy
      exact single.ext (congrArg (fun z => single.val (shift.val z)) hy)
    · exact fun x => ⟨single.mk i (single.val (shift.val x)), rfl⟩
  · exact bijective_of_subsingletons _ (single.subsingleton e)
      (single.subsingleton (by omega : n+(-1) ≠ i+(-1)))

lemma single_shift (i : ℤ) :
    D.Good (.const S (Cx.single i A)) ↔ D.Good (.const S (Cx.single 0 A)) := by
  have step (j : ℤ) : D.Good (.const S (Cx.single j A)) ↔
      D.Good (.const S (Cx.single (j-1) A)) := by
    obtain ⟨f, q⟩ := shifted_single A j
    exact (D.iff_qiso _ (q.const S)).trans (D.shortExact_iff
      ((fiber.shortExact (.id _)).const S)
      (D.of_acyclic (fun _ => fiber.acyclic_iff.mpr Hom.qiso_id)))
  induction i using Int.inductionOn' (b := 0) with
  | zero => exact Iff.rfl
  | succ i _ ih => rw [step, add_sub_cancel_right]; exact ih
  | pred i _ ih => exact (step i).symm.trans ih

variable {A D}

lemma Continuous.single (hD : Continuous.{s, u, v, u} D)
    {n : ℕ} (hn : 0 < n) (test : D.PrimeTests n)
    (h : ∀ x : A, n • x = 0) (i : ℤ) :
    D.Good (.const S (Cx.single i A)) := by
  classical
  rw [D.single_shift A i]
  let I := {H : AddSubgroup A // Finite H}
  have covered (x : A) : ∃ H : I, x ∈ H.1 := by
    refine ⟨⟨AddSubgroup.zmultiples x, Nat.finite_of_card_ne_zero ?_⟩, AddSubgroup.mem_zmultiples x⟩
    rw [Nat.card_zmultiples]
    exact (Nat.pos_of_dvd_of_pos (addOrderOf_dvd_of_nsmul_eq_zero (h x)) hn).ne'
  have : Nonempty I := ⟨(covered 0).choose⟩
  have : IsDirectedOrder I := by
    constructor
    rintro ⟨H, hH⟩ ⟨J, hJ⟩
    refine ⟨⟨H ⊔ J, ?_⟩, le_sup_left (a := H), le_sup_right (b := J)⟩
    refine Finite.of_surjective (fun z : H × J =>
      ⟨z.1.1 + z.2.1, AddSubgroup.mem_sup.mpr ⟨_, z.1.2, _, z.2.2, rfl⟩⟩) ?_
    intro x
    obtain ⟨a, ha, b, hb, e⟩ := AddSubgroup.mem_sup.mp x.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext e⟩
  let f := fun ⦃H J : I⦄ (e : H ≤ J) =>
    Cx.single.map 0 (AddSubgroup.inclusion (show H.1 ≤ J.1 from e))
  let g := fun H : I => Cx.single.map 0 H.1.subtype
  refine hD.of_colim (fun _ _ e => .const S (f e)) (fun H => .const S (g H))
    (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl)
    0 (fun _ _ => Cx.single.isGE) (fun _ => Cx.single.isGE) ?_ ?_
  · intro _
    change Cx.IsHColim f g
    refine IsEColim.isHColim fun j =>
      ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
    · intro x
      obtain ⟨H, hH⟩ := covered (single.val x)
      exact ⟨H, single.mk' ⟨_, hH⟩ (fun hj => Subtype.ext (x.2 hj)), rfl⟩
    · intro H x y e
      exact ⟨H, le_rfl, single.map_f_injective _ _ _ H.1.subtype_injective e⟩
  · rintro ⟨H, hH⟩
    exact D.finite test (fun x : H => Subtype.ext (h x.1))

lemma of_single (X : Cx.{u}) (hb : X.BoundedBelow)
    (h : ∀ i, D.Good (.const S (Cx.single i (X.E i)))) :
    D.Good (.const S X) := by
  obtain ⟨d, hd⟩ := hb
  have q : (X.cut d).ι.Qiso := by
    rw [cut.eq_top hd]
    exact Hom.qiso_of_bijective _ fun _ =>
      ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
  rw [← D.iff_qiso _ (q.const S)]
  intro j
  suffices aux : ∀ b, Subsingleton ((D.obj (.const S (X.cut b).cx)).H j) from aux d
  intro b
  induction b using Int.inductionOn' (b := j+1) with
  | zero => exact (D.isGE (cut.isGE.const S)).H _ (by omega)
  | succ i hi _ => exact (D.isGE (cut.isGE.const S)).H _ (by omega)
  | pred i _ ih =>
    exact zero_of_exact_zero
      ((D.shortExact ((cut.shortExact X (sub_add_cancel i 1)).const S)).exact_mid j)
      ih (h _ j)

lemma Continuous.const (hD : Continuous.{s, u, v, u} D)
    {n : ℕ} (hn : 0 < n) (test : D.PrimeTests n)
    {X : Cx.{u}} (hb : X.BoundedBelow) (h : X.KilledBy n) :
    D.Good (.const S X) :=
  of_single _ hb fun i => hD.single hn test (h.eq i) i

end Deep.PBC.Test
end OAI.NumberTheory.Transcendence
