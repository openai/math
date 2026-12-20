module

public import OAI.NumberTheory.Transcendence.Geo.Cx.HomScalar

public import OAI.NumberTheory.Transcendence.Geo.Topos.ScalarPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Leray–Hirsch

For sites with points. We give a criterion to freely generate
the cohomology of the total space over that of the base with
a finite list of classes. Via centered tests in a proper-base-change
situation. Generalizing `Deep/ProjectiveLine/Hirsch`.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Hirsch

open CxSh

universe u v

variable {R : Type v} [CommRing R]
  {X Y X' Y' : Site.{u}}
  {ι : Type} [Fintype ι] {d : ι → ℤ}

abbrev cf (X : Site) (R : Type*) [CommRing R] := const X (Cx.single 0 R)

abbrev h (X : Site) (R : Type*) [CommRing R] := (cf X R).Rsections.H

abbrev pull (f : Geom X Y) := Arrow.const f (.id (Cx.single 0 R))

abbrev pullH (f : Geom X Y) (i : ℤ) := (pull (R := R) f).rg.H i

abbrev cup {i j k : ℤ} (e : i + j = k) :=
  (Pairing.const X (Cx.single.mul R)).rg.H e

def Basis (f : Geom X Y) (c : ∀ a : ι, h X R (d a)) : Prop :=
  ∀ n : ℤ, Function.Bijective (fun t : ∀ a : ι, h Y R (n - d a) =>
    ∑ a, cup (sub_add_cancel n (d a)) (pullH f _ (t a)) (c a))

/-- One local test. -/
def TestAt (f : Geom X Y) (c : ∀ a : ι, h X R (d a)) (y : Y.pt) : Prop :=
  ∃ (X' Y' : Site.{u}) (g : Geom X' Y')
    (l : Geom X' X) (r : Geom Y' Y) (w : r.comp g = f.comp l)
    (y' : Y'.pt),
    r y' = y ∧ Y'.IsCenter y' ∧
    (((pull (R := R) l).Rpush f g r w).app y').Qiso ∧
    Basis g (d := d) (fun a => pullH l _ (c a))

/-! ## Finite products of constant coefficients -/

section

variable {A B : Cx.{v}}

abbrev F (X : Site) (A : Cx) := (const X A).Rsections.H

def post (X : Site) (n : ℤ) : (A ⟶ₖ B) →+ (F X A n →+ F X B n) where
  toFun t := (Hom.const X t).rg.H n
  map_zero' := by simp
  map_add' := by intros; simp [Hom.const_add, Hom.rg_add]

lemma post_id {n : ℤ} (x : F X A n) : post X n (.id A) x = x := by
  simp [post]

lemma post_comp {n : ℤ} {C : Cx.{v}} (g : B ⟶ₖ C) (f : A ⟶ₖ B) (x : F X A n) :
    post X n g (post X n f x) = post X n (g.comp f) x := by
  simp [post, Hom.const_comp, Hom.rg_comp]

variable (K : ι → Cx.{v})
open Cx.pi

lemma post_pi (X : Site) (n : ℤ) :
    Function.Bijective (fun x : F X (Cx.pi K) n => fun a => post X n (π K a) x) := by
  classical
  let i (a : ι) : K a ⟶ₖ Cx.pi K :=
    lift (Pi.single a (.id (K a)))
  have pos a : (π K a).comp (i a) = .id _ := by simp [i]
  have neg {a b} (h : b ≠ a) : (π K a).comp (i b) = 0 := by simp [i,h.symm]
  have tot : ∑ a, (i a).comp (π K a) = .id _ := by
    suffices t : ∀ b, (π K b).comp (∑ a, (i a).comp (π K a)) = π K b by
      exact Cx.Hom.ext fun n x => Cx.pi.ext fun b => Cx.Hom.congr_f (t b) x
    intro b
    rw [Cx.Hom.comp_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [← Cx.Hom.comp_assoc, pos, Cx.Hom.id_comp]
    · intro j _ hj
      rw [← Cx.Hom.comp_assoc, neg hj, Cx.Hom.zero_comp]
  refine Function.bijective_iff_has_inverse.mpr ⟨fun t => ∑ a, post X n (i a) (t a), ?_, ?_⟩
  · intro x
    dsimp only
    simp_rw [post_comp]
    rw [← AddMonoidHom.finsetSum_apply, ← map_sum, tot, post_id]
  · intro t
    funext b
    dsimp only
    rw [map_sum, Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · rw [post_comp, pos, post_id]
    · intro j _ hj
      rw [post_comp, neg hj, map_zero]; rfl

end

/-! ## Leray map out of constant coefficients -/

attribute [local irreducible]
  CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

lemma bounded : (cf X R).BoundedBelow :=
  (show (Cx.single 0 R).BoundedBelow from ⟨0,Cx.single.isGE⟩).const _

lemma aug_qiso : (cf X R).augment.rg.Qiso :=
  ((cf X R).augment_qiso bounded).rg

section

variable (f : Geom X Y) {K : Cx.{v}} (k : K ⟶ₖ (cf X R).Rsections)

def alpha : (const Y K).Hom (f.Rpush (cf X R)) :=
  constCounit _ |>.comp (.const _ ((f.globalToPush _).comp k))

def beta : (const Y K).Arrow (cf X R).god :=
  (f.Rcounit _).comp (alpha f k).arrow

lemma beta_rg :
    (beta f k).rg = (f.Rcounit (cf X R)).rg.comp (alpha f k).rg := by
  rw [beta, Arrow.rg_comp, Hom.rg_arrow]

lemma alpha_app (p : Y.pt) :
    (alpha f k).app p = (f.toStalk _ p).comp k := rfl

lemma beta_app (p : X.pt) :
    (beta f k).app p = ((cf X R).god.globalEval p).comp k := by
  rw [← f.Rcounit_toStalk]
  rfl

lemma beta_linear [K.Scalar R] (hk : k.Linear R) : (beta f k).Linear R := by
  intro p
  rw [beta_app]
  exact ((cf X R).god.globalEval_linear p).comp hk

lemma beta_unit :
    (beta f k).rg.comp (constRUnit Y K) =
      (cf X R).god.intoRsections.comp k := by
  rw [constRUnit, ← Cx.Hom.comp_assoc, ← Arrow.intoRsections, Cx.Hom.comp_assoc]
  congr 1
  exact Cx.Hom.ext fun i x => section_ext fun p _ =>
    congrArg (fun u => u.f i x) (beta_app f k p)

lemma beta_constant (i : ℤ) (x) :
    (beta f k).rg.H i ((constRUnit _ _).H i x) =
      (cf X R).augment.rg.H i (k.H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    beta_unit, Cx.Hom.comp_H, (cf X R).augment_rg_H bounded]
  rfl

lemma qiso_of_center {y : Y.pt} (hy : Y.IsCenter y) (hK : K.BoundedBelow)
    (b : (beta f k).rg.Qiso) : k.Qiso := by
  have q : (constRUnit Y K).Qiso :=
    ((const Y K).god.globalEval_qiso hy).cancel_left
      (by
        have e : ((const Y K).god.globalEval y).comp (constRUnit Y K) =
            (const Y K).augment.app y := Cx.Hom.ext fun _ _ => rfl
        rw [e]
        exact (const Y K).augment_qiso (hK.const _) y)
  intro i
  apply (Function.Bijective.of_comp_iff' (aug_qiso (X := X) (R := R) i) _).mp
  rw [← show ⇑((beta f k).rg.H i) ∘ ⇑((constRUnit Y K).H i) =
    ⇑((cf X R).augment.rg.H i) ∘ ⇑(k.H i)
    from funext (beta_constant f k i)]
  exact (b i).comp (q i)

end

def shift (i n : ℤ) (x : h X R (n-i)) : F X (Cx.single i R) n :=
  (scalarPair R (const X (Cx.single i R))).rg.H (sub_add_cancel n i) x (weighted X i 1)

def gen (R : Type*) [CommRing R] (i : ℤ) := (Cx.single.HEquiv i R).symm 1

lemma beta_shift (f : Geom X Y) {i : ℤ}
    {k : Cx.single i R ⟶ₖ (cf X R).Rsections} (hk : k.Linear R) (n : ℤ) (x) :
    (beta f k).rg.H n (shift i n x) =
      (cf X R).augment.rg.H n
        (cup (sub_add_cancel n i) (pullH f _ x) (k.H i (gen R i))) := by
  have a := ((cf X R).augment_linear (K := R)).maps_scalarPair.rg.H
    (sub_add_cancel n i) (pullH f _ x) (k.H i (gen R i))
  rw [Hom.rg_id, Cx.Hom.id_H, AddMonoidHom.id_apply, scalarPair_self] at a
  have b := (beta_linear f k hk).maps_scalarPair.rg.H (sub_add_cancel n i)
    x (weighted Y i 1)
  rw [show (beta f k).base = f from Geom.id_comp _, weighted_eq, beta_constant] at b
  exact b.trans a.symm

section

variable (f : Geom X Y) {K L : Cx.{v}} (n : ℤ)

lemma beta_comp (k : K ⟶ₖ (cf X R).Rsections) (p : L ⟶ₖ K) (x) :
    (beta f (k.comp p)).rg.H n x = (beta f k).rg.H n (post Y n p x) := by
  have e : alpha f (k.comp p) = (alpha f k).comp (Hom.const Y p) := by
    refine Hom.ext fun y => ?_
    rw [Hom.comp_app, alpha_app, alpha_app]
    rfl
  rw [beta_rg, beta_rg, e, Hom.rg_comp, ← Cx.Hom.comp_assoc, Cx.Hom.comp_H]
  rfl

lemma beta_add (k l : K ⟶ₖ (cf X R).Rsections) :
    (beta f (k+l)).rg.H n = (beta f k).rg.H n + (beta f l).rg.H n := by
  have e : alpha f (k+l) = alpha f k + alpha f l := by
    refine Hom.ext fun y => ?_
    rw [Hom.add_app, Pi.add_apply, alpha_app, alpha_app, alpha_app, Cx.Hom.comp_add]
  rw [beta_rg, beta_rg, beta_rg, e, Hom.rg_add, Cx.Hom.comp_add, Cx.Hom.add_H]

lemma beta_sum (k : ι → (K ⟶ₖ (cf X R).Rsections)) (x) :
    (beta f (∑ a, k a)).rg.H n x = ∑ a, (beta f (k a)).rg.H n x := by
  rw [← AddMonoidHom.finsetSum_apply]
  exact DFunLike.congr_fun (map_sum (AddMonoidHom.mk' (fun k => (beta f k).rg.H n) (beta_add f n)) k Finset.univ) x

end

abbrev K (R : Type*) [CommRing R] (d : ι → ℤ) :=
  Cx.pi (fun a => Cx.single (d a) R)

abbrev proj (a : ι) : K R d ⟶ₖ Cx.single (d a) R := Cx.pi.π _ a

lemma bounded_K : (K R d).BoundedBelow := by
  obtain ⟨b,h⟩ := (Set.finite_range d).bddBelow
  refine ⟨b, fun i hi => ⟨fun _ _ => Cx.pi.ext fun a =>
    (Cx.single.isGE _ (hi.trans_le (h (Set.mem_range_self a)))).allEq ..⟩⟩

def inject (X : Site) (R : Type*) [CommRing R] (d : ι → ℤ) (n : ℤ) :
    (∀ a, h X R (n - d a)) ≃ F X (K R d) n :=
  (Equiv.ofBijective _ (Function.Bijective.piMap
    (fun a => scalarPair_bijective X R (sub_add_cancel n (d a))))).trans
      (Equiv.ofBijective _ (post_pi _ X n)).symm

lemma proj_inject (a : ι) (n : ℤ) (t) :
    post X n (proj a) (inject X R d n t) = shift (d a) n (t a) :=
  congrFun ((Equiv.ofBijective _ (post_pi _ X n)).apply_symm_apply _) a

variable (k : ∀ a : ι, Cx.single (d a) R ⟶ₖ (cf X R).Rsections)

def pack : K R d ⟶ₖ (cf X R).Rsections := ∑ a, (k a).comp (proj a)

lemma criterion (f : Geom X Y) (c : ∀ a : ι, h X R (d a))
    (hk : ∀ a, (k a).Linear R)
    (hc : ∀ a, (k a).H (d a) (gen R _) = c a) :
    Basis f c ↔ (beta f (pack k)).rg.Qiso := by
  refine forall_congr' fun n => ?_
  rw [← Function.Bijective.of_comp_iff' (aug_qiso (X := X) (R := R) n),
    ← (inject Y R d n).bijective.of_comp_iff ⇑((beta f (pack k)).rg.H n)]
  refine iff_of_eq (congrArg Function.Bijective (funext fun x => ?_))
  simp only [Function.comp_apply, pack, beta_sum, beta_comp, proj_inject,
    beta_shift f (hk _), map_sum, hc]

variable {k}

lemma lift_gen {A : Cx} [A.Scalar R] {i : ℤ} (x : A.H i) :
    ∃ k : Cx.single i R ⟶ₖ A, k.Linear R ∧ k.H i (gen R i) = x := by
  obtain ⟨a,ha,rfl⟩ := Cx.cl_surj x
  let p : R →+ A.E i := .mk' (fun r => r • a) (fun _ _ => add_smul _ _ _)
  have hp : ∀ r, A.Cycle (p r) := fun _ => ha.smul _
  refine ⟨Cx.single.desc p hp,
    AbSh.single.semilinear_desc (σ := RingHom.id R) _ (fun _ _ => mul_smul _ _ _), ?_⟩
  rw [gen, Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _),
    Cx.single.desc_f p, AddMonoidHom.comp_apply, Cx.single.val_mk]
  exact congrArg A.cl (one_smul R _)

/-- Leray–Hirsch, with local tests at a conservative set of points. -/
theorem basis_of_tests_on (f : Geom X Y) (c : ∀ a : ι, h X R (d a)) (P : Y.pt → Prop)
    (det : ∀ u : (const Y (K R d)).Hom (f.Rpush (cf X R)),
      (∀ y, P y → (u.app y).Qiso) → u.Qiso)
    (tests : ∀ y, P y → TestAt f c y) :
    Basis f c := by
  choose k hk hc using fun a => lift_gen (R := R) (c a)
  rw [criterion k f c hk hc, beta_rg]
  refine (f.Rcounit_rg_qiso bounded).comp ((det _ ?_).rg)
  intro y py
  obtain ⟨X', Y', g, l, r, w, y', rfl, hy, sq, basis⟩ := tests y py
  have pk : ((pull l).rg.comp (pack k)).Qiso := by
    let k' := fun a => (pull l).rg.comp (k a)
    rw [show (pull l).rg.comp (pack k) = pack k' by
      simp [pack, Cx.Hom.comp_sum, k', Cx.Hom.comp_assoc]]
    refine qiso_of_center g _ hy bounded_K ((criterion k' g _ ?_ ?_).mp basis)
    · exact fun a => (Arrow.Linear.rg (fun _ => Cx.Hom.linear_id)).comp (hk a)
    · intro a
      unfold k'
      rw [Cx.Hom.comp_H, AddMonoidHom.comp_apply, hc]
  apply sq.cancel_left
  rw [alpha_app, ← Cx.Hom.comp_assoc, Arrow.toStalk, Cx.Hom.comp_assoc]
  exact (g.toStalk_qiso _ hy).comp pk

theorem basis_of_tests (f : Geom X Y) (c : ∀ a : ι, h X R (d a))
    (tests : ∀ y, TestAt f c y) :
    Basis f c :=
  basis_of_tests_on f c (fun _ => True) (fun _ h y => h y trivial) (fun y _ => tests y)

end OAI.NumberTheory.Transcendence.PeriodRelations.Hirsch
