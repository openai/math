module

public import OAI.NumberTheory.Transcendence.PeriodRelations.BettiCycles.Normalization
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BettiTrace
public import OAI.NumberTheory.Transcendence.PeriodRelations.Hirsch
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Rdim
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelHyperplane
public import OAI.NumberTheory.Transcendence.Geo.PD.ThomAPI
public import OAI.NumberTheory.Transcendence.Geo.An.AffSpace
public import OAI.NumberTheory.Transcendence.Geo.An.Proper
public import OAI.NumberTheory.Transcendence.Geo.TopSite.BaseChange
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Coprod

/-!
# Projective bundle formula for Betti

For a single projective space use the purity sequence of a coordinate
hyperplane, and that its class is c₁. Then relative using Leray–Hirsch.
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits AlgebraicGeometry
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Projective

open CycleClass SFT PSpace Betti Analytic

variable (R : Type) [CommRing R]

section
variable {X U : Type} [TopologicalSpace X] [TopologicalSpace U] [ContractibleSpace U] (j : C(U, X))

lemma contract_surj (i : ℤ) : Function.Surjective (pullH R j i) := by
  intro y
  by_cases h : i = 0
  · subst i
    obtain ⟨x,rfl⟩ := constClass_bijective.surjective y
    exact ⟨constClass X x, pullH_constClass ..⟩
  · have := cohom_subsingleton_contractible (A := R) (X := U) h
    exact ⟨0,Subsingleton.elim ..⟩

lemma contract_π (i : ℤ) (hi : i ≠ 0) : Bijective (πH R j i) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨y,rfl⟩ := (exact_δH_πH R j (sub_add_cancel i 1) x).mp hx
    obtain ⟨z,rfl⟩ := contract_surj R j _ y
    exact (exact_pullH_δH R j _).apply_apply_eq_zero z
  · intro x
    have := cohom_subsingleton_contractible (A := R) (X := U) hi
    exact (exact_πH_pullH R j i x).mp (Subsingleton.elim ..)

lemma contract_one (h : Subsingleton (relCohom R j 0)) :
    Bijective (fun r : R => r • constClass X (1:R)) := by
  have b : Bijective (pullH R j 0) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr (fun x hx => ?_), contract_surj R j _⟩
    obtain ⟨y,rfl⟩ := (exact_πH_pullH R j 0 x).mp hx
    rw [Subsingleton.elim y 0, map_zero]
  rw [← Function.Bijective.of_comp_iff' b, show ⇑(pullH R j 0) ∘
      (fun r : R => r • constClass X (1:R)) = ⇑(constClass U) from ?_]
  · exact constClass_bijective
  funext r
  rw [Function.comp_apply, map_smul, pullH_constClass,
    ← constClass_smul, smul_eq_mul, mul_one]

end

lemma card_ne {ι : Type} [Finite ι] (i : ι) :
    Nat.card ι = Nat.card {j // j ≠ i} + 1 := by
  classical
  let := Fintype.ofFinite ι
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (· = i)]
  let : Nonempty ι := ⟨i⟩
  simp [Nat.sub_add_cancel Fintype.card_pos]

lemma pair {ι : Type} [Finite ι] (i : ι) (S : Scheme.{0}) :
    ThomPair (relEmb S (.subtype (· ≠ i))) (relChartIncl S i) 1 where
  closed := isClosedImmersion_relEmb ..
  openImm := inferInstance
  range := rel_hyperplane ..
  smooth := inferInstance
  smooth_closed := inferInstance
  codim x := by
    obtain ⟨j,_⟩ := exists_mem_relChart S x
    rw [rdim_rel, rdim_rel, card_ne i, card_ne j]
    omega

lemma even_comm {X : Type} [TopologicalSpace X] {a b d : ℤ} (h : a+b=d) (e : Even a)
    (x : cohom R X a) (y : cohom R X b) :
    cupH h x y = cupH (by omega) y x := by
  rw [cupH_comm, Cx.sign_eq_of_even (j := 0) (by rw [sub_zero]; exact e.mul_right _),
    Cx.sign_zero, one_smul]

attribute [local implicit_reducible] PSpace.rel

open BettiCycles

abbrev S := Sp ℂ
abbrev τ := Sp.pt (RingHom.id ℂ)

section

variable (ι : Type) [Finite ι]

abbrev η : cohom R ((rel ι S).pt τ) 2 :=
  extendH ℤ R _ 2 ((rel ι S).c1 τ (relO1 S _))

variable {ι}
variable [AnRegular] [Purity]

lemma rel_bij (i : ι) {a b : ℤ} (w : a + 2*(1:ℕ) = b) (hb : b ≠ 0) :
    Bijective (fun x => πH R _ _ ((pair i S).thom τ R w x)) := by
  have := contractibleSpace_affSpace {j // j ≠ i} τ
  exact (contract_π R _ _ hb).comp ((pair i S).thom τ R w).bijective

lemma rel_out (ι : Type) [Finite ι] (m : ℤ)
    (h : ∀ a : ℕ, a < Nat.card ι → 2*(a:ℤ) ≠ m) :
    Subsingleton (cohom R ((rel ι S).pt τ) m) := by
  induction hm : Nat.card ι generalizing ι m with
  | zero =>
    have : IsEmpty ((rel ι S).pt τ) := ⟨fun x => by
      obtain ⟨i,_⟩ := exists_mem_relChart S x.val.support
      rw [card_ne i] at hm; omega⟩
    infer_instance
  | succ n ih =>
    obtain ⟨i⟩ : Nonempty ι := (Nat.card_pos_iff.mp (hm.symm ▸ Nat.succ_pos n)).1
    have ne : m ≠ 0 := by simpa using (h 0 (by omega)).symm
    have g := card_ne i
    have := ih {j // j ≠ i} (m - 2*(1:ℕ)) (fun a ha => by
      have := h (a+1) (by omega)
      omega) (by omega)
    exact (rel_bij R i (sub_add_cancel m _) ne).surjective.subsingleton

variable [ChernLaws] [ChernThom]

lemma rel_in (ι : Type) [Finite ι] (a : ℕ) (h : a < Nat.card ι) :
    Bijective (fun r : R => r • cupPow (η R ι) a) := by
  induction a generalizing ι with
  | zero =>
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp ((Nat.zero_le _).trans_lt h)).1
    have := contractibleSpace_affSpace {j // j ≠ i} τ
    exact contract_one R ((relChartIncl S i).an τ) ((pair i S).subsingleton τ R (by decide))
  | succ a ih =>
    obtain ⟨i⟩ := (Nat.card_pos_iff.mp ((Nat.zero_le _).trans_lt h)).1
    let J := {j // j ≠ i}
    have ha : a < Nat.card J := by rw [card_ne i] at h; exact Nat.lt_of_succ_lt_succ h
    have w : 2*(a:ℤ) + 2*(1:ℕ) = 2*((a+1:ℕ):ℤ) := by omega
    have p : η R J =
        pullH R ((relEmb S (.subtype (· ≠ i))).an τ) 2 (η R ι) := by
      unfold η
      rw [extendH_eq, extendH_eq, ← postH_pullH, ← c1_pull, c1_eq _ _ (lineMap_relEmb S _)]
    have q : η R ι = πH R _ (2*(1:ℕ)) ((pair i S).theta τ R) := by
      unfold η
      rw [ChernThom.c1_eq_theta (pair i S) τ (reg_relX S i) (ker_relEmb S i)]
      change extendH ℤ R _ (2*(1:ℕ)) _ = _
      rw [extendH_eq, postH_πH, (pair i S).relPostH_theta]
    rw [show (fun r : R => r • cupPow (η R ι) (a+1)) =
      (fun x => πH R _ _ ((pair i S).thom τ R w x)) ∘
        (fun r : R => r • cupPow (η R J) a) from ?_]
    · exact (rel_bij R i w (by omega)).comp (ih J ha)
    funext r
    rw [Function.comp_apply, map_smul, map_smul, p, ← pull_cupPow, (pair i S).thom_pullH,
      πH_relCupRightH, ← q, even_comm R _ (even_two_mul _), cupPow_succ]

end

section LH

variable {R} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type} [Fintype ι] {d : ι → ℤ}

/-- Basis over base-space cohomology, singular case. -/
def Basis (f : C(X, Y)) (c : ∀ a : ι, cohom R X (d a)) : Prop :=
  ∀ n : ℤ, Bijective (fun t : ∀ a : ι, cohom R Y (n - d a) =>
    ∑ a, cupH (sub_add_cancel n (d a)) (pullH R f _ (t a)) (c a))

attribute [local irreducible] CxSh.god CxSh.sectionCx CxSh.Arrow.rg Cx.Hom.H

lemma basis_iff (hx : BettiRegular X) (hy : BettiRegular Y) (f : C(X, Y))
    {c : ∀ a : ι, cohom R X (d a)} {c' : ∀ a : ι, Hirsch.h (TopSite X) R (d a)}
    (z : ∀ a, ClassZig (c a) (c' a)) :
    Basis f c ↔ Hirsch.Basis (TopSite.map f) c' := by
  refine forall_congr' fun n => ?_
  rw [← (Function.Bijective.piMap (fun a => show Bijective (shBet R Y (n-d a)) from
    hy.bijective_shBet)).of_comp_iff]
  refine Iff.trans ?_ (Function.Bijective.of_comp_iff' (show Bijective (shBet R X n) from
    hx.bijective_shBet) _)
  refine iff_of_eq (congrArg Bijective (funext fun t => Eq.symm ?_))
  simp only [Function.comp_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => (hx.shBet_eq ..).mpr ?_
  exact ((hy.zig_shBet (t a)).pull f).cup (z a) AddMonoidHom.mul _

lemma hirsch (hx : BettiRegular X) (hy : BettiRegular Y) (f : C(X, Y))
    (hp : IsProperMap f) (hs : IsSeparatedMap f)
    (c : ∀ a : ι, cohom R X (d a))
    (test : ∀ y : Y, ∃ (Z : Type) (_ : TopologicalSpace Z) (j : C(Z, X)),
        CompactSpace Z ∧ T2Space Z ∧
        BettiRegular Z ∧ Function.Injective j ∧ Set.range j = f ⁻¹' {y} ∧
        Basis (ContinuousMap.const Z ()) (d := d) (fun a => pullH R j _ (c a))) :
    Basis f c := by
  rw [basis_iff hx hy _ (fun a => hx.zig_betSh (c a))]
  apply Hirsch.basis_of_tests
  intro y
  obtain ⟨Z,_,j,_,_,hz,hj,e,t⟩ := test y
  let g := ContinuousMap.const Z ()
  let r := ContinuousMap.const Unit y
  have w : (TopSite.map r).comp (TopSite.map g) = (TopSite.map f).comp (TopSite.map j) :=
    TopSite.geom_ext fun x => (show j x ∈ f ⁻¹' {y} by rw [← e]; exact ⟨x,rfl⟩ : f (j x) = y).symm
  refine ⟨_, _, _, _, _, w, (), rfl, TopSite.isCenter_subsingleton (), ?_, ?_⟩
  · refine CxSh.Arrow.Rpush_app_qiso_proper _ w hp g.continuous.isProperMap hs
      (T2Space.isSeparatedMap _) _ ?_ Hirsch.bounded Hirsch.bounded (fun _ _ => Cx.Hom.qiso_id)
    change Set.BijOn j (g ⁻¹' {()}) (f ⁻¹' {y})
    rw [show g ⁻¹' {()} = Set.univ from Set.eq_univ_of_forall fun _ => rfl,
      ← e, ← Set.image_univ]
    exact hj.injOn.bijOn_image
  · have : StronglyLocallyContractibleSpace Unit := by
      refine ⟨fun x => ⟨fun U => ⟨fun h => ?_, fun ⟨_,⟨h,_⟩,le⟩ => Filter.mem_of_superset h le⟩⟩⟩
      have : Nonempty U := ⟨⟨x, mem_of_mem_nhds h⟩⟩
      exact ⟨U,⟨h,inferInstance⟩,le_rfl⟩
    exact (basis_iff hz ⟨inferInstance,inferInstance⟩ g
      (fun a => (hx.zig_betSh _).pull j)).mp t

lemma basis_point (c : ∀ a : ι, cohom R X (d a)) (hd : Function.Injective d)
    (good : ∀ a, Bijective (fun r : R => r • c a))
    (out : ∀ n ∉ Set.range d, Subsingleton (cohom R X n)) :
    Basis (ContinuousMap.const X ()) c := by
  let f := ContinuousMap.const X ()
  have single (a : ι) (j : ℤ) (hj : j + d a = d a) :
      Bijective (fun x => cupH hj (pullH R f j x) (c a)) := by
    obtain rfl : j = 0 := by omega
    rw [← constClass_bijective.of_comp_iff]
    simpa only [Function.comp_def, pullH_constClass, constClass_cupH] using good a
  intro n
  by_cases h : n ∈ Set.range d
  · obtain ⟨a,rfl⟩ := h
    have sub b (ne : b ≠ a) : Subsingleton (cohom R Unit (d a - d b)) :=
      cohom_subsingleton_contractible (sub_ne_zero.mpr (fun e => ne (hd e.symm)))
    have b : Bijective (fun t : ∀ i, cohom R Unit (d a - d i) => t a) := by
      refine ⟨fun _ _ ht => funext fun i => ?_, ?_⟩
      · by_cases e : i = a
        · subst i; exact ht
        · exact (sub i e).allEq ..
      · classical
        exact fun x => ⟨Pi.single a x, Pi.single_eq_same ..⟩
    refine Eq.mp (congrArg Bijective ?_) ((single a _ (sub_add_cancel ..)).comp b)
    funext t
    rw [Function.comp_apply, Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    intro i _ ne
    rw [(sub i ne).allEq (t i) 0, map_zero, map_zero]
    rfl
  · have sub i : Subsingleton (cohom R Unit (n - d i)) :=
      cohom_subsingleton_contractible (sub_ne_zero.mpr (fun e => h ⟨i,e.symm⟩))
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, (out n h).allEq ..⟩⟩

end LH

abbrev weight {n : ℕ} (i : Fin n) : ℤ := 2*i.val

lemma basis_proj [AnRegular] [Purity] [ChernLaws] [ChernThom] (n : ℕ) :
    Basis (ContinuousMap.const ((rel (Fin n) S).pt τ) ()) (d := weight)
      (fun i : Fin n => cupPow (η R _) i.val) := by
  refine basis_point _ ?_ (fun i => rel_in R _ _ (by simp))
    (fun d h => rel_out R _ d (fun a ha e => h ⟨⟨a,by simpa using ha⟩,e⟩))
  intro a b e
  unfold weight at e
  omega

section

variable {P X : Scheme.{0}} {π : P ⟶ X} {n : ℕ} {L : P.Line}

private lemma family_proper (h : FamilySpace π n L) : IsProper π := by
  refine IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := @IsProper)
    (fun x => ?_)
  obtain ⟨U,hx,e⟩ := h x
  obtain ⟨j,sq,_⟩ := e U U.ι U.range_ι.le
  refine ⟨U,hx,?_⟩
  rw [← IsPullback.isoIsPullback_hom_fst _ _ (isPullback_morphismRestrict π U) sq.flip]
  infer_instance

lemma fiber {K : Type} [Field K] (h : FamilySpace π n L) (x : Sp K ⟶ X) :
    ∃ j : (rel (Fin n) (Sp K)).X ⟶ P,
      IsPullback j (rel (Fin n) (Sp K)).π π x ∧
      (j.lineMap L).Isomorphic (relO1 (Sp K) (Fin n)) := by
  obtain ⟨U,hx,e⟩ := h (x default)
  exact e _ x (by rintro _ ⟨y,rfl⟩; rw [Subsingleton.elim y default]; exact hx)

end

section

variable {T : Scheme.{0}} (s : T.pt ℂ) {P X : SFT T} {n : ℕ} {L : P.X.Line}

lemma tau_id : τ.hom = 𝟙 S := (Sp.hom_pt _).trans Sp.map_id

lemma basis_family [AnRegular] [Purity] [ChernLaws] [ChernThom]
    (π : P ⟶ X) (h : FamilySpace π.hom n L) :
    Basis (π.an s) (d := weight) (fun i : Fin n => cupPow
      (extendH ℤ R _ 2 (P.c1 s L)) i.val) := by
  have := family_proper h
  refine hirsch (P.bettiRegular s) (X.bettiRegular s) _ (π.hom.isProperMap_an π.over)
    (π.hom.isSeparatedMap_an π.over) _ (fun x => ?_)
  let F := rel (Fin n) S
  obtain ⟨j,sq,iso⟩ := fiber h x.val.hom
  have w : j ≫ P.π = F.π ≫ s.hom := by
    have hx := congrArg Scheme.pt.hom x.property
    rw [Scheme.pt.hom_pt] at hx
    rw [← π.over, ← Category.assoc, sq.w, Category.assoc, hx]
  have e : s.hom.pt τ = s :=
    Scheme.pt.ext (by rw [Scheme.pt.hom_pt, tau_id, Category.id_comp])
  let a : C(F.pt τ, P.pt s) :=
    ⟨j.anSq _ w e,j.continuous_anSq ..⟩
  have proj (y : F.pt τ) : y.val.hom ≫ F.π = 𝟙 S :=
    (congrArg Scheme.pt.hom y.property).trans tau_id
  have pt (y : F.pt τ) : (a y).val.hom = y.val.hom ≫ j := rfl
  have hf (p : P.pt s) : (π.an s p).val.hom = p.val.hom ≫ π.hom := rfl
  refine ⟨_, _, a, inferInstance, inferInstance, F.bettiRegular τ, ?_, ?_, ?_⟩
  · intro y z ha
    exact Subtype.ext (Scheme.pt.ext (sq.hom_ext (by rw [← pt, ← pt, ha])
      ((proj y).trans (proj z).symm)))
  · ext p
    change (∃ y, a y = p) ↔ π.an s p = x
    constructor
    · rintro ⟨y,rfl⟩
      exact Subtype.ext (Scheme.pt.ext (by
        rw [hf, pt, Category.assoc, sq.w, ← Category.assoc, proj, Category.id_comp]))
    · intro hp
      have hw : p.val.hom ≫ π.hom = 𝟙 S ≫ x.val.hom := by rw [← hf, hp, Category.id_comp]
      exact ⟨⟨⟨sq.lift _ _ hw⟩, Scheme.pt.ext ((sq.lift_snd ..).trans tau_id.symm)⟩,
        Subtype.ext (Scheme.pt.ext (sq.lift_fst ..))⟩
  · have hc : pullH ℤ a 2 (P.c1 s L) = F.c1 τ (relO1 S _) :=
      (ChernLaws.pull_sq F P j s.hom w e L).symm.trans (F.c1_eq τ iso)
    simp_rw [pull_cupPow, extendH_eq, ← postH_pullH, hc]
    exact basis_proj R _

end

variable {k : Type} [CommRing k] (s : k →+* ℂ)

lemma pow_eq (X : SchFT k) (x : (betti s R).g X 2) (a : ℕ) :
    (betti s R).pow X x a (mul_comm _ 2) = cupPow x a := by
  induction a with
  | zero =>
    exact (betti s R).pow_zero X x (by simp)
  | succ a ih =>
    rw [Coh.pow_succ _ _ _ _ _ (mul_comm _ 2), ih, cupPow_succ]
    rfl

lemma partition {X : SchFT k} {ι : Type} {U : ι → SchFT k}
    (f : ∀ i, U i ⟶ X) (hp : Partition (fun i => (f i).hom)) (n : ℤ) :
    Bijective (fun x i => (betti s R).pull (f i) n x) := by
  refine bijective_pull_H_of_sigma R (fun i => (f i).an (Sp.pt s)) ?_ _
  have := hp.isOpenImmersion
  refine ⟨continuous_sigma_iff.mpr (fun i => ((f i).an _).continuous),
    isOpenMap_sigma.mpr (fun i => ((f i).isOpenEmbedding_pt _).isOpenMap),
    ⟨?_, ?_⟩⟩
  · rintro ⟨i,x⟩ ⟨j,y⟩ e
    obtain rfl : i = j := (hp.partition _).unique
      (((f i).mem_range_analytic_pt _).mp ⟨x,rfl⟩)
      (((f j).mem_range_analytic_pt _).mp ⟨y,e.symm⟩)
    exact congrArg _ (((f i).isOpenEmbedding_pt _).injective e)
  · intro x
    obtain ⟨i,h,_⟩ := hp.partition x.val.support
    obtain ⟨y,rfl⟩ := ((f i).mem_range_analytic_pt _).mpr h
    exact ⟨⟨i,y⟩,rfl⟩

theorem pbf [AnRegular] [Purity] [ChernLaws] [ChernThom] (good : SchFT k → Prop) :
    (betti s R).BundleFormula (betti.c1 s R) good where
  toLaw := betti.law ..
  toC1Law := betti.c1Law ..
  neg {X} _ i hi := by
    change Subsingleton ((Betti.cochain R (X.pt (Sp.pt s))).H _)
    have := Betti.isGE (X := X.pt (Sp.pt s)) (A := R) _ hi
    exact inferInstance
  partition _ _ _ _ _ := partition R s
  pbf {X P} _ _ π n L h i := by
    refine Eq.mp (congrArg Bijective ?_) (basis_family R (Sp.pt s) π h i)
    funext t
    rw [Coh.pbfMap_apply]
    refine Finset.sum_congr rfl fun j _ => Eq.symm ?_
    rw [betti.cup_eq, pow_eq, betti.c1_eq,
      even_comm R _ (even_two_mul _)]
    rfl

theorem assemblyStep [AnRegular] [Purity] [ChernLaws] [ChernThom] : betti.BundleFormula where
  pbf t A _ := pbf A t

end OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Projective
