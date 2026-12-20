module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Finiteness
public import OAI.NumberTheory.Transcendence.PeriodRelations.EtaleHirsch
import OAI.NumberTheory.Transcendence.Deep.Et.FiniteCell
import OAI.NumberTheory.Transcendence.Deep.ATower.Pi
import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
import OAI.NumberTheory.Transcendence.Geo.Topos.Cart

/-!
# Rational Künneth with one proper factor

Pass to the limit using bounded-power isogenies from a finite tuple of
classes, chosen integrally. Proper base change is applied at finite level.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.KProof
open Function (Injective Surjective Bijective Exact)
open AlgebraicGeometry CategoryTheory Et Deep

/-- An exponent killing kernel and cokernel. -/
structure Defect (e : ℕ) {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop where
  ker : ∀ a, f a = 0 → e • a = 0
  lift : ∀ b, ∃ a, f a = e • b

variable {Y : Scheme.{0}} {l : ℕ} [Fact l.Prime]

section ML

/-- The exactness condition giving strictness of a tower also gives
a uniform bound on the cokernel of projection from the limit. -/
lemma lift_bound {A : ATower l} [∀ n, Finite (A n)]
    (h : ∀ a b c (_ : a + b = c),
      ∃ f : A a →+ A c, Exact f (A.map (show b ≤ c by omega)) ∧
        ∀ x, A.map (show a ≤ c by omega) (f x) = l ^ b • x) :
    ∃ r : ℕ, ∀ n (x : A n), ∃ y : A.Lim, y n = l ^ r • x := by
  obtain ⟨r, hr, hr'⟩ := A.range_stabilizes 1
  have aux (n : ℕ) (x : A (n+r)) :
      ∃ y : A.Lim, y n = A.map (Nat.le_add_right n r) x := by
    induction n with
    | zero =>
      exact ⟨0, by simpa using (A.kill 0 (A.map (Nat.le_add_right 0 r) x)).symm⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := hr' (A.map (Nat.le_add_left ..) x)
      obtain ⟨f,hf,ef⟩ := h (n+r) 1 (n+1+r) (by omega)
      simp only [ATower.proj_apply, ATower.map_map] at hy
      obtain ⟨w,hw⟩ := (hf (x - y _)).mp (by simp only [map_sub, ATower.Lim.compat,hy,sub_self])
      obtain ⟨z,hz⟩ := ih w
      have hz' : l • z (n+1) = l • A.map (show n+1 ≤ n+r by omega) w := by
        obtain ⟨g,hg,_⟩ := h 1 n (n+1) (by omega)
        rw [← sub_eq_zero, ← smul_sub]
        obtain ⟨t,ht⟩ := (hg (z _ - A.map (show n+1 ≤ n+r by omega) w)).mp (by simp [hz])
        rw [← ht, ← map_nsmul, show l • t = 0 by simpa using A.kill 1 t, map_zero]
      refine ⟨l • z + y, ?_⟩
      rw [ATower.Lim.add_apply, ATower.Lim.nsmul_apply, hz', ← map_nsmul,
        ← (show A.map (show n+r ≤ n+1+r by omega) (f w) = l • w by simpa using ef w),
        ATower.map_map, hw, map_sub, ATower.Lim.compat, sub_add_cancel]
  refine ⟨r, fun n x => ?_⟩
  obtain ⟨f,_,ef⟩ := h n r _ rfl
  simpa only [ef] using aux n (f x)

open ATower in
lemma et_lift_bound (hy : IsFinite Y l) (i : ℤ) :
    ∃ r : ℕ, ∀ n (x : cohom (ZMod (l^n)) Y i), ∃ y : cohomZ Y l i, y n = l ^ r • x := by
  have := hy.tower i
  refine lift_bound (A := tower Y l i) ?_
  rintro a b _ rfl
  refine ⟨(post Y (inc l a b)).H i, (shortExact_post Y
    (inc_injective ..) (inc_exact l a b) (base_surjective l _)).exact_mid i, fun x => ?_⟩
  change (post Y ((base l).map (Nat.le_add_right a b))).H i
    ((post Y (inc l a b)).H i x) = _
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, base_inc,
    post_smul, Cx.smulMap_H_apply, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul]

end ML

section Frame

variable {I : Type} {d : I → ℤ}

def slots (b : ∀ a, cohomZ Y l (d a)) (i : ℤ) (a : {a // d a = i}) : cohomZ Y l i :=
  a.2 ▸ b a.1

abbrev fold [Fintype I] (b : ∀ a, cohomZ Y l (d a)) (i : ℤ) :=
  Fintype.linearCombination ℤ_[l] (slots b i)

/-- Integral classes giving a basis over ℚ_ℓ. -/
structure Frame [Fintype I] (b : ∀ a, cohomZ Y l (d a)) : Prop where
  nonneg (a : I) : 0 ≤ d a
  inj (i) : Injective (fold b i)
  bounded (i) : ∃ r : ℕ, ∀ y, ∃ x, fold b i x = l ^ r • y

private def groupSlot (r : ℤ → Type) (i : ℤ) : r i ≃ {a : Sigma r // a.1 = i} where
  toFun x := ⟨⟨_,x⟩,rfl⟩
  invFun a := a.2 ▸ a.1.2
  left_inv _ := rfl
  right_inv := by rintro ⟨a,rfl⟩; rfl

lemma exists_frame (hy : IsFinite Y l) :
    ∃ (I : Type) (_ : Fintype I) (d : I → ℤ) (b : ∀ a, cohomZ Y l (d a)), Frame b := by
  have := hy.finiteZ
  choose r S hS h using fun i => adic_free_open l (cohomZ Y l i)
  let R := fun i => Fin (Module.finrank ℤ_[l] (S i))
  let d : Sigma R → ℤ := Sigma.fst
  obtain ⟨N,hN⟩ := hy.bdd
  have hd (a) : d a ∈ Set.Icc 0 N := by
    obtain ⟨i,a⟩ := a
    by_contra h'
    have : Subsingleton (cohomZ Y l i) := by
      apply vanZ
      rcases lt_or_ge i 0 with h | h
      · exact fun _ => neg _ h
      · exact hN i (not_le.mp (fun e => h' ⟨h,e⟩))
    simpa only [Module.finrank_zero_of_subsingleton, Nat.not_lt_zero] using a.isLt
  have : Finite (Sigma R) :=
    .of_surjective (fun a : Σ i : Set.Icc 0 N, R i => (⟨_,a.2⟩ : Sigma R))
      (fun a => ⟨⟨⟨_,hd a⟩,a.2⟩,rfl⟩)
  let := Fintype.ofFinite (Sigma R)
  let B := fun i => (Module.finBasis ℤ_[l] (S i)).reindex (groupSlot R i)
  let b := fun a => (B (d a) ⟨a,rfl⟩).val
  have e (i) (x) : fold b i x = (S i).subtype ((B i).equivFun.symm x) := by
    rw [Module.Basis.equivFun_symm_apply, map_sum, Fintype.linearCombination_apply]
    exact Finset.sum_congr rfl (by rintro ⟨a,rfl⟩ _; rfl)
  refine ⟨_,inferInstance,d,b,(fun a => (hd a).1),fun i x y h => ?_,fun i => ⟨r i,fun y => ?_⟩⟩
  · rw [e,e] at h; exact (B i).equivFun.symm.injective (Subtype.ext h)
  · exact ⟨(B i).equivFun ⟨_,h i y⟩, by rw [e, LinearEquiv.symm_apply_apply]; rfl⟩

private lemma coeff_smul (A : ATower l) (n : ℕ) [Module (ZMod (l^n)) (A n)]
    (z : ℤ_[l]) (x : A n) :
    (algebraMap _ (ZMod (l^n)) z) • x = z • x := by
  simpa [Algebra.algebraMap_eq_smul_one] using
    adic_smul (LinearMap.toSpanSingleton (ZMod (l^n)) (A n) x).toAddMonoidHom z 1

open EtaleHirsch

variable [Fintype I] {b : ∀ a, cohomZ Y l (d a)}

/-- The realization of the frame has bounded defect on cohomology,
uniform in the level. -/
lemma defect_realize (hy : IsFinite Y l) (h : Frame b) (i : ℤ) :
    ∃ e : ℕ, ∀ n (k : formal (ZMod (l^n)) d ⟶ₖ cochain (ZMod (l^n)) Y),
      k.Linear (ZMod (l^n)) → (∀ a, k.H _ (gen (ZMod (l^n)) d a) = b a n) →
      Defect (l^e) (k.H i) := by
  obtain ⟨t,ht⟩ := et_lift_bound hy i
  obtain ⟨r,hr⟩ := h.bounded i
  have := hy.tower i
  refine ⟨r+t, fun n k hk hg => ?_⟩
  let R := ZMod (l^n)
  let ev : ({a // d a = i} → ℤ_[l]) →+ (formal R d).H i :=
    .mk' (fun x => pack R d i (fun a => algebraMap _ R (x a))) (by
      intro x y; rw [← map_add]; congr 1; ext a; exact map_add _ _ _)
  let π : cohomZ Y l i →ₗ[ℤ_[l]] cohom R Y i := (tower _ _ _).proj n
  have sq (x) : k.H i (ev x) = π (fold b i x) := by
    change k.H i (pack R d i _) = _
    rw [H_pack hk hg,
      Fintype.linearCombination_apply, map_sum]
    refine Finset.sum_congr rfl ?_
    rintro ⟨a,rfl⟩ -
    rw [map_smul]
    exact @coeff_smul l _ (tower Y l (d a)) n (inferInstance : Module R (cohom R Y (d a))) _ _
  constructor
  · intro x hx
    have hs : Surjective ev :=
      (pack_bijective ..).2.comp (Surjective.piMap fun _ => ZMod.ringHom_surjective _)
    obtain ⟨x,rfl⟩ := hs x
    rw [sq] at hx
    obtain ⟨y,hy⟩ := strict_tower Y l i n (fold b i x) hx
    obtain ⟨z,hz⟩ := hr y
    have hm : l ^ r • x = l ^ n • z := by
      apply h.inj
      rw [map_nsmul,map_nsmul,hz,← hy,smul_comm]
    rw [add_comm,pow_add,mul_smul,← map_nsmul,hm,map_nsmul,
      ← Nat.cast_smul_eq_nsmul R (l^n),ZMod.natCast_self,zero_smul,smul_zero]
  · intro y
    obtain ⟨z,hz⟩ := ht n y
    obtain ⟨x,hx⟩ := hr z
    exact ⟨ev x, by rw [sq,hx,map_nsmul,show π z = _ from hz,pow_add,mul_smul]⟩

end Frame

section BoundsRG

open CxSh
variable {S : Site}

private lemma single_bound (A : AbSh S) {m : ℕ} (h : ∀ p (x : A.stalk p), m • x = 0)
    (i j : ℤ) (x : (A.single j).Rsections.H i) : m • x = 0 := by
  have ha : (A.single j).KilledBy m := by
    rw [killedBy_iff]
    exact fun p => Cx.killedBy_iff.mpr fun _ x => Cx.single.ext (by
      rw [map_nsmul,map_zero]; exact h p _)
  let := ha.scalar
  rw [← Nat.cast_smul_eq_nsmul (ZMod m), ZMod.natCast_self, zero_smul]

/-- Bounded ℓ-powers killing cohomology sheaves give bounded ℓ-powers killing
global cohomology. -/
lemma rg_bound (l : ℕ) (A : ℕ → CxSh S) (ha : ∀ n, (A n).IsGE 0)
    (h : ∀ j, ∃ k : ℕ, ∀ n p (x : ((A n).stalk p).H j), l ^ k • x = 0) (i : ℤ) :
    ∃ k : ℕ, ∀ n (x : (A n).Rsections.H i), l ^ k • x = 0 := by
  have aux (j) : ∃ k : ℕ, ∀ n (x : ((A n).truncLE j).cx.Rsections.H i), l ^ k • x = 0 := by
    induction w : (j+1).toNat generalizing j with
    | zero =>
      exact ⟨0, fun n _ => (cochains_H_zero _ _ _ (fun p _ a _ =>
        truncLE.acyclic_of_lt (ha n).H (by omega) p a)).elim _ _⟩
    | succ _ ih =>
      obtain ⟨a,ha⟩ := ih (j-1) (by omega)
      obtain ⟨b,hb⟩ := h j
      refine ⟨a+b, fun n x => ?_⟩
      obtain ⟨y,hy⟩ := ((truncLE.shortExact _ _).rg.exact_mid i (l ^ b • x)).mp
        (by rw [map_nsmul]; exact single_bound _ (hb n) ..)
      obtain ⟨z,rfl⟩ := ((truncGEKer.qiso_inclusion (sub_add_cancel j 1)).rg i).2 y
      rw [pow_add,mul_smul,← hy,← map_nsmul,← map_nsmul,ha,map_zero,map_zero]
  obtain ⟨k,hk⟩ := aux i
  refine ⟨k,fun n x => ?_⟩
  obtain ⟨z,rfl⟩ := (truncLE.qisoLE.rg i le_rfl).2 x
  rw [← map_nsmul,hk,map_zero]

private lemma fiber_bound {A : CxSh S} {B : CxSh S}
    (f : A.Hom B) (i : ℤ) (m : ℕ)
    (h : ∀ x : (fiber f).Rsections.H i, m • x = 0)
    (y : (Cx.fiber f.rg).H i) : m • y = 0 := by
  unfold Hom.rg at *
  obtain ⟨z,rfl⟩ := ((fiber.isCart_onCochains_toPath f (Sh.const _ Unit)).qiso i).2 y
  rw [← map_nsmul]
  suffices m • z = 0 by rw [this,map_zero]
  apply Cx.inj_of_exact_zero ((Cx.fiber.les _).left (sub_add_cancel i 1))
    (cochains_H_zero _ _ _ (fun p _ a _ => fiber.acyclic_zeroPath B p a))
  rw [map_nsmul,h,map_zero]

private lemma fiber_kill {A : Cx} {B : Cx} (f : A ⟶ₖ B) (i : ℤ) (m n : ℕ)
    (a : Defect m (f.H (i-1))) (b : Defect n (f.H i))
    (x : (Cx.fiber f).H i) : (m*n) • x = 0 := by
  have e := Cx.fiber.les f
  obtain ⟨y,hy⟩ := (e.left (sub_add_cancel i 1) (n • x)).mp
    (by rw [map_nsmul]; exact b.ker _ ((e.mid _ _).mpr ⟨x,rfl⟩))
  rw [mul_smul,← hy,← map_nsmul]
  exact (e.right _ _).mpr (a.lift y)

/-- Bounded defect propagates from cohomology sheaves to global cohomology. -/
lemma defect_rg (l : ℕ) {A : ℕ → CxSh S} {B : ℕ → CxSh S} (f : ∀ n, (A n).Hom (B n))
    (ha : ∀ n, (A n).IsGE 0) (hb : ∀ n, (B n).IsGE 0)
    (h : ∀ j, ∃ k : ℕ, ∀ n p, Defect (l^k) (((f n).app p).H j)) (i : ℤ) :
    ∃ k : ℕ, ∀ n, Defect (l^k) ((f n).rg.H i) := by
  have aux := rg_bound l (fun n => fiber (f n)) (fun n => (ha n).fiber (hb n)) (by
    intro j
    obtain ⟨a,ha⟩ := h (j-1)
    obtain ⟨b,hb⟩ := h j
    exact ⟨a+b,fun n p x => by rw [pow_add]; exact fiber_kill _ _ _ _ (ha n p) (hb n p) x⟩)
  obtain ⟨a,ha⟩ := aux i
  obtain ⟨b,hb⟩ := aux (i+1)
  refine ⟨b+a,fun n => ?_⟩
  have e := Cx.fiber.les (f n).rg
  constructor
  · intro x hx
    obtain ⟨y,rfl⟩ := (e.mid i x).mp hx
    rw [pow_add,mul_smul,← map_nsmul,fiber_bound _ _ _ (ha n) y,map_zero,smul_zero]
  · intro y
    apply (e.right rfl _).mp
    rw [pow_add,map_nsmul,mul_smul]
    exact fiber_bound _ _ _ (hb n) _

end BoundsRG

variable {I : Type} [Fintype I] {d : I → ℤ}
variable {X Z : Scheme.{0}}
variable {K : Type} [Field K] [IsAlgClosed K]
variable {f : Z ⟶ X} {g : Z ⟶ Y} {x : X ⟶ Sp K} {y : Y ⟶ Sp K}
variable {b : ∀ a, cohomZ Y l (d a)}

lemma Defect.transfer {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    {m : ℕ} {f : B → C} (h : Defect m f) {i : A →+ B} {j : C →+ D} {g : A → D}
    (hi : Bijective i) (hj : Bijective j) (hg : ∀ x, j (f (i x)) = g x) : Defect m g := by
  constructor
  · intro x hx
    apply hi.1
    rw [map_nsmul,map_zero]
    exact h.ker _ (hj.1 (by rw [hg,hx,map_zero]))
  · intro d
    obtain ⟨c,rfl⟩ := hj.2 d
    obtain ⟨b,hb⟩ := h.lift c
    obtain ⟨a,rfl⟩ := hi.2 b
    exact ⟨a, by rw [← hg,hb,map_nsmul]⟩

open Hirsch EtaleHirsch

lemma defect_expand [EtProperBaseChange.{0}] (h : Frame b) (hy : IsFinite Y l)
    [IsProper y] (sq : IsPullback f g x y) (i : ℤ) :
    ∃ e : ℕ, ∀ n : ℕ, Defect (l^e)
      (expand f (fun a => pullH (ZMod (l^n)) g (d a) (b a n)) i) := by
  choose k hk hg using fun n => realize (R := ZMod (l^n)) (d := d)
    (K := cochain (ZMod (l^n)) Y) (fun a => b a n)
  have aux : ∃ e : ℕ, ∀ n, Defect (l^e) (pushK X (k n) (i := i)) := by
    refine defect_rg l (fun n => CxSh.Hom.const (EtSite X) (k n)) (fun n _ => ?_)
      (fun n _ => (coeff_isGE _ _).Rsections) (fun j => ?_) i
    · change (formal _ d).IsGE 0
      apply Cx.sum.isGE
      exact fun a j hj => Cx.single.isGE j (hj.trans_le (h.nonneg a))
    · obtain ⟨e,he⟩ := defect_realize hy h j
      exact ⟨e,fun n _ => he n _ (hk n) (hg n)⟩
  obtain ⟨e,he⟩ := aux
  refine ⟨e,fun n => (he n).transfer (join_bijective ..)
    (bijective_send_pull (fun _ => isOfFinAddOrder_of_finite _) sq.flip
      (fun _ => (isStrictCenter_field _).etCenter) i) ?_⟩
  exact send_pushK_join _ (pull_linear _ _ g) (hk n) (fun a => by rw [hg]; rfl) i

open scoped nonZeroDivisors

lemma rat_bijective {A : ATower l} {B : ATower l} [∀ n, Finite (A n)]
    (f : A.Hom B) {m : ℕ} (hm : m ≠ 0) (h : ∀ n, Defect m (f.f n)) : Bijective f.rat := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    obtain ⟨r,a,rfl⟩ := A.exists_smul_toRat a
    rw [map_smul, ATower.Hom.rat_toRat, smul_eq_zero] at ha
    rw [smul_eq_zero]
    refine ha.imp_right (fun he => ?_)
    obtain ⟨s,hs⟩ := (IsLocalizedModule.eq_iff_exists (ℤ_[l])⁰ B.toRat).mp
      (he.trans (map_zero _).symm)
    have hf : f.lim (s.val • a) = 0 := (map_smul ..).trans (hs.trans (smul_zero _))
    rw [← map_zero A.toRat, IsLocalizedModule.eq_iff_exists (ℤ_[l])⁰]
    refine ⟨(⟨m,mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hm)⟩ : (ℤ_[l])⁰) * s, ?_⟩
    rw [smul_zero,mul_smul]
    change (m : ℤ_[l]) • (s.val • a) = 0
    rw [Nat.cast_smul_eq_nsmul]
    ext n
    exact (h n).ker _ (congrArg (B.proj n) hf)
  · intro y
    obtain ⟨r,y,rfl⟩ := B.exists_smul_toRat y
    obtain ⟨a,ha⟩ := (f.mem_range_lim (m • y)).mpr (fun n => (h n).lift _)
    apply (LinearMap.range f.rat).smul_mem r
    apply ((LinearMap.range _).smul_mem_iff (show (m : ℚ_[l]) ≠ 0 by exact_mod_cast hm)).mp
    exact ⟨A.toRat a, by rw [ATower.Hom.rat_toRat, ha,map_nsmul,Nat.cast_smul_eq_nsmul]⟩

private lemma sum_f {A : ATower l} {B : ATower l} (w : I → A.Hom B) (n) (x) :
    (∑ a, w a).f n x = ∑ a, (w a).f n x :=
  map_sum (AddMonoidHom.mk' (fun v : A.Hom B => v.f n x) (fun _ _ => rfl)) _ _

private abbrev src (l) [Fact (Nat.Prime l)] (X : Scheme.{0}) (d : I → ℤ) (i : ℤ) :=
  ATower.pi (fun a => tower X l (i - d a))

private def expTow (f : Z ⟶ X) (g : Z ⟶ Y) (b : ∀ a, cohomZ Y l (d a)) (i : ℤ) :
    (src l X d i).Hom (tower Z l i) :=
  ∑ a, ((cupTower l (sub_add_cancel i (d a))).flip.applyHom
    ((pullTower l _ g).lim (b a))).comp ((pullTower l _ f).comp (ATower.eval _ a))

private lemma rat_expand [EtProperBaseChange.{0}] (h : Frame b)
    (hx : IsFinite X l) (hy : IsFinite Y l)
    [IsProper y] (sq : IsPullback f g x y) (i : ℤ) :
    Bijective (expTow f g b i).rat := by
  have fin (n) : Finite (src l X d i n) := by
    have := hx.tower
    change Finite (∀ a, tower X l (i - d a) n)
    infer_instance
  obtain ⟨e,he⟩ := defect_expand h hy sq i
  apply rat_bijective _ (pow_ne_zero e (Fact.out (p := l.Prime)).ne_zero)
  intro n
  convert he n using 1
  funext x
  rw [expTow,sum_f]
  rfl

private def slotMap {i j t : ℤ} (h : i+j=t) :
    cohomQ X l i →ₗ[ℚ_[l]] cohomQ Y l j →ₗ[ℚ_[l]] KSum l X Y t :=
  (show t-i=j by omega) ▸ kInc l X Y t i

private lemma slot_apply {i j t : ℤ} (h : i+j=t)
    (x : cohomQ X l i) (y : cohomQ Y l j) (f : Z ⟶ X) (g : Z ⟶ Y) :
    kMap l f g t (slotMap h x y) =
      cupQ l h (pullQ l _ f x) (pullQ l _ g y) := by
  obtain rfl : t-i=j := by omega
  exact kMap_inc ..

private def assemble (X : Scheme.{0}) (b : ∀ a, cohomZ Y l (d a)) (i : ℤ) :
    (src l X d i).Rat →ₗ[ℚ_[l]] KSum l X Y i :=
  ∑ a, (slotMap (sub_add_cancel i (d a))).flip
    ((tower _ _ _).toRat (b a)) ∘ₗ (ATower.eval _ a).rat

private lemma cmp (f : Z ⟶ X) (g : Z ⟶ Y) (b : ∀ a, cohomZ Y l (d a)) (i : ℤ) (x) :
    kMap l f g i (assemble X b i x) = (expTow f g b i).rat x := by
  rw [assemble,LinearMap.sum_apply,map_sum,← ATower.Hom.ratLinear_apply,expTow,
    map_sum,LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  simp [slot_apply,pullQ]

private lemma slot_mem {j k i : ℤ} (e : j+k=i) (x : cohomQ X l j) (a : {a // d a = k}) :
    slotMap e x ((tower Y l k).toRat (slots b k a)) ∈ LinearMap.range (assemble X b i) := by
  classical
  obtain ⟨a,rfl⟩ := a
  obtain rfl : i - d a = j := by omega
  obtain ⟨r,x,rfl⟩ := ATower.exists_smul_toRat _ x
  rw [map_smul,LinearMap.smul_apply]
  apply Submodule.smul_mem
  let w : (src l X d i).Lim := (ATower.piLim _).symm (Pi.single a x)
  have eval (a') : (ATower.eval _ a').lim w = (Pi.single (M := fun a => cohomZ X l (i-d a)) a x) a' :=
    congrFun ((ATower.piLim _).apply_symm_apply _) _
  refine ⟨(src l X d i).toRat w, ?_⟩
  rw [assemble,LinearMap.sum_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ a)]
  · rw [LinearMap.comp_apply, ATower.Hom.rat_toRat, eval, Pi.single_eq_same]; rfl
  · intro a' _ h
    rw [LinearMap.comp_apply, ATower.Hom.rat_toRat, eval, Pi.single_eq_of_ne h,map_zero,map_zero]

private lemma total (h : Frame b) (k) (S : Submodule ℚ_[l] (cohomQ Y l k))
    (hs : ∀ a, (tower Y l k).toRat (slots b k a) ∈ S) (x) : x ∈ S := by
  obtain ⟨m,hm⟩ := h.bounded k
  obtain ⟨r,x,rfl⟩ := ATower.exists_smul_toRat _ x
  apply S.smul_mem
  obtain ⟨w,hw⟩ := hm x
  have : (((l^m : ℕ) : ℚ_[l])) ≠ 0 := by exact_mod_cast pow_ne_zero m (Fact.out (p := l.Prime)).ne_zero
  apply (S.smul_mem_iff this).mp
  rw [Nat.cast_smul_eq_nsmul, ← map_nsmul,← hw,Fintype.linearCombination_apply,map_sum]
  apply S.sum_mem
  intro a _
  rw [map_smul]
  exact S.smul_of_tower_mem _ (hs a)

private lemma assemble_surjective (X : Scheme.{0}) (h : Frame b) (i) :
    Surjective (assemble X b i) := by
  intro x
  let S := LinearMap.range (assemble X b i)
  change x ∈ S
  induction x using kSum_induction with
  | zero => exact S.zero_mem
  | add _ _ h g => exact S.add_mem h g
  | inc j x y =>
    exact total h (i-j) (S.comap (kInc l X Y i j x))
      (fun a => slot_mem (i := i) (by omega) x a) y

lemma product [EtProperBaseChange.{0}] [IsProper y]
    (sq : IsPullback f g x y) (hx : IsFinite X l) (hy : IsFinite Y l) :
    IsProduct l f g := by
  obtain ⟨I,_,d,b,h⟩ := exists_frame hy
  intro i
  have : Bijective (kMap l f g i ∘ assemble X b i) := by
    rw [Function.comp_def, funext (cmp f g b i)]
    exact rat_expand h hx hy sq i
  refine ⟨?_, this.2.of_comp⟩
  intro x y e
  obtain ⟨x,rfl⟩ := assemble_surjective X h i x
  obtain ⟨y,rfl⟩ := assemble_surjective X h i y
  exact congrArg _ (this.1 e)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.KProof

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization

theorem Kunneth.assemblyStep [EtProperBaseChange.{0}] [Finiteness] : Kunneth where
  proper := by
    intro _ _ _ _ _ _ _ _ _ y _ sq _ _ hl hx
    exact KProof.product sq hx (Finiteness.proper y hl)

end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
