module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneCross
public import OAI.NumberTheory.Transcendence.Geo.Betti.StdTheta
import OAI.NumberTheory.Transcendence.Geo.Betti.Units
import OAI.NumberTheory.Transcendence.Geo.Betti.ZoneSupport

/-!
# Standard orientation class in zones

Characterize `stdTheta` as a product of one-dimensional orientation
classes, proving it generates and multiplies across coordinate blocks.
-/

@[expose] public section
noncomputable section

open Set Function

namespace OAI.NumberTheory.Transcendence.Cx

variable {R : Type*} [CommRing R]
  {X Y Z : Cx} [X.Scalar R] [Y.Scalar R] [Z.Scalar R]
  {i j k : ℤ}

/-- A single basis element for all cohomology. -/
structure SingleGen (R : Type*) [CommRing R] [X.Scalar R] (x : X.H i) : Prop where
  van (j : ℤ) : j ≠ i → Subsingleton (X.H j)
  gen : Bijective (fun c : R => c • x)

namespace SingleGen

variable {x : X.H i} {y : Y.H j}

def equiv (hx : SingleGen R x) : R ≃ₗ[R] X.H i :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _ x) hx.gen

lemma equiv_apply (hx : SingleGen R x) (c : R) : hx.equiv c = c • x := rfl

lemma flat (hx : SingleGen R x) (j : ℤ) : Module.Flat R (X.H j) := by
  by_cases e : j = i
  · subst e; exact Module.Flat.of_linearEquiv hx.equiv.symm
  · have := hx.van j e
    infer_instance

lemma map_iff {x : X.H i} {y : Y.H i} (f : ∀ i, X.H i →ₗ[R] Y.H i)
    (hf : ∀ i, Bijective (f i)) (e : f i x = y) :
    SingleGen R x ↔ SingleGen R y := by
  have g : Bijective (fun c : R => c • x) ↔ Bijective (fun c : R => c • y) := by
    rw [← (hf i).of_comp_iff']
    simp [comp_def,e]
  constructor
  · exact fun hx => ⟨fun j ne => have := hx.van j ne; (hf j).2.subsingleton,g.mp hx.gen⟩
  · exact fun hy => ⟨fun j ne => have := hy.van j ne; (hf j).1.subsingleton,g.mpr hy.gen⟩

lemma pair {p : Pairing X Y Z} (hx : SingleGen R x) (hy : SingleGen R y)
    (hp : p.Kunneth R) (e : i+j=k) :
    SingleGen R (p.H e x y) := by
  obtain ⟨bij,van⟩ := (Pairing.kunneth_iff_concentrated hp.bilinear e hx.van hy.van).mp hp
  rw [Pairing.kunnethPiece_bijective_iff_left _ hx.equiv, equiv_apply, one_smul] at bij
  change Bijective (p.HLinear hp.bilinear e x) at bij
  exact ⟨van, by simpa [comp_def] using bij.comp hy.gen⟩

end SingleGen

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.NumberTheory.Transcendence.Betti

open Zone

variable (R : Type) [CommRing R]
  {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {i j k : ℤ}

lemma singleGen_const [ContractibleSpace X] :
    Cx.SingleGen R (constClass X (1 : R)) :=
  ⟨fun _ => cohom_subsingleton_contractible,by
    simpa [← constClass_smul] using constClass_bijective (A := R) (X := X)⟩

namespace StdTheta

/-! ## Line -/

abbrev nz : Set ℂ := {0}ᶜ

def valUnit : C(ℂˣ, ℂ) :=
  ⟨_, Units.isEmbedding_val₀.continuous⟩

lemma regular_unit : RegularPair valUnit nz := by
  have op : IsOpen nz := isOpen_compl_singleton
  exact ⟨.normed,(BettiRegular.normed.isOpen op).homeomorph unitsHomeomorphNeZero.symm,
    Units.isEmbedding_val₀, Set.ext fun _ =>
      ⟨by rintro ⟨x,rfl⟩; exact x.ne_zero, fun h => ⟨Units.mk0 _ h,rfl⟩⟩⟩

def circle : H R (ord nz) 1 :=
  ((regular_unit.abs_bij 1).2 (windClass 1)).choose

lemma read_circle :
    readAbs _ valUnit regular_unit.model.mem (circle R) = windClass 1 :=
  ((regular_unit.abs_bij 1).2 _).choose_spec

def line : H R (rel nz) 2 :=
  (shortExact (rel nz)).δ rfl (circle R)

lemma read_line :
    readRel (rel nz) valUnit (.id _) (fun _ => trivial) regular_unit.model.mem (line R) =
      δH R valUnit rfl (windClass 1) := by
  rw [← read_circle R]
  exact readRel_δ (r := rel nz) valUnit (.id _) (fun _ => trivial)
    regular_unit.model.mem rfl (circle R)

lemma gen_line : Cx.SingleGen R (line R) := by
  apply (Cx.SingleGen.map_iff _ regular_unit.rel_bij (read_line R)).mpr
  have l := Cx.fiber.les (pull R valUnit)
  have zero : Bijective (pullH R valUnit 0) := by
    rw [← constClass_bijective.of_comp_iff]
    simpa [comp_def] using constClass_bijective (X := ℂˣ) (A := R)
  constructor
  · intro j ne
    obtain ⟨i,e⟩ : ∃ i, i+1=j := ⟨_,sub_add_cancel j 1⟩
    apply Cx.zero_of_exact_surj_inj (l.right e) (l.left e) (l.mid _)
    · by_cases h : i = 0
      · subst i; exact zero.2
      · exact fun _ => ⟨0,(cohom_subsingleton_units h (by omega)).allEq ..⟩
    · by_cases h : j = 0
      · cases h; exact zero.1
      · exact fun _ _ _ => (cohom_subsingleton_contractible h).allEq ..
  · have bij : Bijective (δH R valUnit (show 1+1=2 by rfl)) :=
      ⟨Cx.inj_of_exact_zero (l.right _) (cohom_subsingleton_contractible (by decide)),
       Cx.surj_of_exact_zero (l.left _) (cohom_subsingleton_contractible (by decide))⟩
    simp [← map_smul, ← windClass_smul]
    exact bij.comp windClass.bijective

/-! ## Recursion -/

variable (n : ℕ)

def top : C(Vec (n+1), ℂ) := ⟨_,continuous_apply 0⟩

def uncons : Vec (n+1) ≃L[ℂ] ℂ × Vec n where
  __ := (Fin.consEquiv (fun _ : Fin (n+1) => ℂ)).symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := ((top n).prodMk (tail n)).continuous
  continuous_invFun := by
    change Continuous (fun p : ℂ × Vec n => (Fin.cons p.1 p.2 : Vec (n+1)))
    apply continuous_pi
    refine Fin.cases ?_ ?_
    · simp only [Fin.cons_zero]; exact continuous_fst
    · intro i
      simp only [Fin.cons_succ]
      exact (continuous_apply i).comp continuous_snd

lemma punct_rec : punct (n+1) = top n ⁻¹' nz ∪ tail n ⁻¹' punct n :=
  Set.ext fun z =>
    calc
      (_ : Prop) ↔ uncons n z ≠ 0 := (uncons n).map_ne_zero_iff.symm
      _ ↔ _ := (not_congr Prod.ext_iff).trans not_and_or

lemma pre_rec :
    pre (top n) (rel nz) * pre (tail n) (rel (punct n)) ≤ rel (punct (n+1)) :=
  pre_rel_cross _ _ (punct_rec n).le

lemma punctPair : RegularPair (subVal (punct n)) (punct n) :=
  .sub .normed (.isOpen .normed isOpen_compl_singleton)

lemma punct_bij (i : ℤ) :
    Bijective (readSub (A := R) (S := punct n) (i := i)) :=
  bijective_readSub (punctPair n).model _

def orient : H R (rel (punct n)) (2*n) :=
  ((punct_bij R n _).2 (stdTheta R n)).choose

lemma readSub_orient : readSub (orient R n) = stdTheta R n :=
  ((punct_bij R n _).2 (stdTheta R n)).choose_spec

set_option backward.isDefEq.respectTransparency false in
lemma read_stage :
    readOrd (crossZH _ _ (pre_ord_cross (top n) (tail n) (punct_rec n).le) rfl
      (circle R) (orient R n)) = stage n R (stdTheta R n) := by
  let r := pre (top n) (ord nz)
  let s := pre (tail n) (rel (punct n))
  let a : H R r 1 := pullZH (top n) le_rfl (circle R)
  let b : H R s (2*n) := pullZH (tail n) le_rfl (orient R n)
  let p := subVal (punct (n+1))
  let j := subVal (patch n)
  have hr : ∀ z, p (j z) ∈ r.dom := fun z => z.2
  have hs : ∀ z, p z ∈ s.dom := fun _ => trivial
  have bs : ∀ z : cut n, p z ∈ s.bd := fun z => z.2
  have ht : ∀ z, p z ∈ (r*s).dom :=
    fun z => (pre_ord_cross (top n) (tail n) (punct_rec n).le).1 z.2
  have ha : readAbs r (p.comp j) hr a = pullH R (head n) 1 (windClass 1) := by
    rw [← read_circle R,pullH_readAbs]
    exact readAbs_pullZH (top n) le_rfl (p.comp j) hr (circle R)
  have hb : readRel s (subVal (cut n)) p hs bs b =
      subPull R (punctTail n) (mapsTo_preimage _ (punct n)) _ (stdTheta R n) := by
    rw [← readSub_orient,subPull_readSub,readSub_pullZH]
    exact readRel_pullZH (tail n) le_rfl _ p hs bs (orient R n)
  have e := pre_ord_cross (top n) (tail n) (punct_rec n).le
  rw [stage,← ha,← hb,(near n).read_cup _ le_rfl p hr hs ht bs (fun z => .inr (bs z)),
    πH_readRel, crossZH_eq, ← relaxH_cup le_rfl e,readOrd,readAbs_relax]

lemma orient_succ :
    orient R (n+1) = crossZH _ _ (pre_rec n) (by omega) (line R) (orient R n) := by
  apply (punct_bij R (n+1) _).1
  rw [readSub_orient,stdTheta_succ, ← read_stage, ← readSub_δ]
  exact congrArg _ (δ_cross (top n) (tail n) rfl (punct_rec n).le rfl
    (show 1+1=2 by rfl) (by omega) (circle R) (orient R n))

lemma orient_zero :
    relaxH (rel_le_one (punct 0)) (orient R 0) = unitZ R (Vec 0) := by
  have e := πH_readSub (orient R 0)
  rw [readSub_orient,πH_stdTheta_zero] at e
  exact (allEquiv_readAbs (.id _) _ (orient R 0)).symm.trans (congrArg _ e.symm)

lemma gen_orient : Cx.SingleGen R (orient R n) := by
  induction n with
  | zero =>
    apply (Cx.SingleGen.map_iff _ (punct_bij R 0) (readSub_orient R 0)).mpr
    exact (Cx.SingleGen.map_iff _ (πH_isEmpty R (subVal (punct 0)))
      (πH_stdTheta_zero R)).mpr (singleGen_const R)
  | succ n ih =>
    rw [orient_succ]
    apply (gen_line R).pair ih (p := crossZ R _ _ (pre_rec n))
    exact kun_comb_pull
      (regular_unit.kun_comb (punctPair n) .contractible .complex_units ih.flat
        (.inl ⟨isOpen_compl_singleton,isOpen_compl_singleton⟩))
      (uncons n).toHomeomorph (punct_rec n)

end StdTheta

theorem gen_stdTheta (n : ℕ) : Cx.SingleGen R (stdTheta R n) :=
  (Cx.SingleGen.map_iff _ (StdTheta.punct_bij R n) (StdTheta.readSub_orient R n)).mp
    (StdTheta.gen_orient R n)

/-! ## Blocks -/

namespace StdTheta

variable {n m d : ℕ}

def block (L : (Vec n × Vec m) ≃L[ℂ] Vec d)
    (f : C(X, Vec n)) (g : C(X, Vec m)) : C(X, Vec d) :=
  ⟨_,L.continuous.comp (f.prodMk g).continuous⟩

abbrev tag (f : C(X, Vec n)) := pre f (rel (punct n))

lemma tag_block (L : (Vec n × Vec m) ≃L[ℂ] Vec d)
    (f : C(X, Vec n)) (g : C(X, Vec m)) :
    tag (block L f g) = tag f * tag g :=
  Zone.ext (by simp [tag]) (Set.ext fun _ =>
    (L.map_ne_zero_iff.trans (not_congr Prod.ext_iff)).trans not_and_or)

lemma tag_zero (f : C(X, Vec 0)) : tag f = 1 :=
  Zone.ext rfl (eq_empty_of_forall_notMem fun _ hx => hx (Subsingleton.elim ..))

lemma pull_zero (f : C(X, Vec 0)) :
    pullZH f (tag_zero f).le (orient R 0) = unitZ R X := by
  rw [← pullZH_relax (rel_le_one _) f (preOne f),orient_zero]
  exact pullZH_unit f

def IsBlock (e : n+m=d) (L : (Vec n × Vec m) ≃L[ℂ] Vec d) : Prop :=
  ∀ {X : Type} [TopologicalSpace X] (f : C(X, Vec n)) (g : C(X, Vec m))
    (r : Zone X) (p : tag f * tag g ≤ r),
    crossZH f g p (by omega) (orient R n) (orient R m) =
      pullZH (block L f g) ((tag_block L f g).le.trans p) (orient R d)

def blockStep (L : (Vec n × Vec m) ≃L[ℂ] Vec d) :
    (Vec (n+1) × Vec m) ≃L[ℂ] Vec (d+1) :=
  (((uncons n).prodCongr (.refl ℂ (Vec m))).trans (.prodAssoc ..)).trans
    ((ContinuousLinearEquiv.prodCongr (.refl ℂ ℂ) L).trans (uncons d).symm)

lemma isBlock_step {e : n+m=d} {L : (Vec n × Vec m) ≃L[ℂ] Vec d}
    (h : IsBlock R e L) : IsBlock R (by omega) (blockStep L) := by
  intro X _ f g r p
  let b := block (blockStep L) f g
  have eq x : uncons d (b x) = (top n (f x), L (tail n (f x), g x)) :=
    (uncons d).apply_symm_apply _
  have head : (top d).comp (block (blockStep L) f g) = (top n).comp f :=
    ContinuousMap.ext fun x => congrArg Prod.fst (eq x)
  have back : (tail d).comp (block (blockStep L) f g) = block L ((tail n).comp f) g :=
    ContinuousMap.ext fun x => congrArg Prod.snd (eq x)
  rw [orient_succ R n,crossZH_eq,pullZH_cross,crossZH_eq,orient_succ R d,pullZH_cross]
  simp only [head,back]
  rw [crossZH_eq,← h _ _ _ (tag_block L _ _).ge, crossZH_eq]
  exact cupZH_assoc ..

lemma isBlock_zero (m : ℕ) :
    IsBlock R (zero_add m) (.uniqueProd ℂ (Vec m) (Vec 0)) := by
  intro X _ f g r p
  have q : tag g ≤ r := by simpa [tag_zero] using p
  rw [crossZH_eq' _ _ _ _ _ _ (tag_zero f).le q (one_mul_le r),pull_zero]
  exact unit_cupZH _

lemma exists_block (e : n+m=d) : ∃ L, IsBlock R e L := by
  induction n generalizing d with
  | zero =>
    obtain rfl : d = m := by omega
    exact ⟨_,isBlock_zero R _⟩
  | succ n ih =>
    obtain rfl : d = n+m+1 := by omega
    obtain ⟨L,h⟩ := ih rfl
    exact ⟨_,isBlock_step R (e := rfl) h⟩

end StdTheta

end OAI.NumberTheory.Transcendence.Betti
