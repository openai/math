module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreHyper

/-!
# Projective bundle formula and detection via the top Segre operation

Assemble the operations of `HP` into an isomorphism; project to the top
component to get a Segre class. This is functorial at fixed rank and gauge
equivariant. Finally we give the key lemma lifting this class across a cone
with gauge control; the remaining hypothesis will be provided by the geometry
of linear bundles, after shrinking an affine base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Cell LB Function

variable {k : Type} [Field k] (s : k →+* ℂ)
variable {A B C : BundleCell k} {i t : ℤ} {r d : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Stairs (A : BundleCell k) := Floors s (ground A)
abbrev downstairs (r : ℕ) (i : ℤ) (f : A ⟶ B) :
    Stairs s B r i →ₗ[ℂ] Stairs s A r i :=
  LinearMap.piMap (fun _ => resG s _ f)

namespace HP
variable {s} [KunB] (p : HP s)

def assemble (A : BundleCell k) (r : ℕ) (i : ℤ) :
    Stairs s A r i →ₗ[ℂ] P s A i where
  toFun x := ∑ j : Fin r, p.phi (sub_add_cancel i (2*j.val)) (x j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

lemma assemble_apply (x : Stairs s A r i) :
    p.assemble A r i x = ∑ j, p.phi (sub_add_cancel ..) (x j) := rfl

lemma assemble_nat (f : A ⟶ B) (x : Stairs s B r i) :
    resP s i f (p.assemble B r i x) =
      p.assemble A r i (downstairs s r i f x) := by
  simp only [assemble_apply, map_sum, phi_nat]
  rfl

lemma assemble_single (j : Fin r) (x : G s A (i-2*j.val)) :
    p.assemble A r i (Pi.single j x) = p.phi (sub_add_cancel ..) x := by
  rw [assemble_apply, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro a _ h; rw [Pi.single_eq_of_ne h, map_zero]
  · simp

variable (ι) in
lemma assemble_plain (X : Cell (SchFT k)) (x : Floors s X r i) :
    p.assemble (trivialize ι X) r i
      (fun j => res s _ (groundPlain ι X).hom (x j)) =
    res s i (plainFrame ι X).hom (p.kun ι X r i x) := by
  simp only [assemble_apply, phi_plain, plainHP_apply, kun_apply, map_sum]

theorem bijective (h : Rank A r) (i : ℤ) : Bijective (p.assemble A r i) := by
  let F := ConeCoh.pi fun j : Fin r => ConeCoh.via s (mapDG (base k)) (i-2*j.val)
  let T := ConeCoh.via s (mapDG (proj k)) i
  let a (A) := p.assemble A r i
  refine rank_induction (· = r) (fun X => Bijective (a X)) ?_ ⟨r,rfl⟩
    (fun e => ConeCoh.transport F T a p.assemble_nat e)
    (fun f => ConeCoh.step F T a p.assemble_nat f) A h
  intro ι _ _ card X
  let u (x : Floors s X r i) : Stairs s (trivialize ι X) r i :=
    fun j => res s _ (groundPlain ι X).hom (x j)
  have hu : Bijective u := Bijective.piMap (fun _ => res_iso s (groundPlain ι X) _)
  apply (hu.of_comp_iff _).mp
  have he : a (trivialize ι X) ∘ u =
      res s i (plainFrame ι X).hom ∘ (p.kun ι X r i) :=
    funext (p.assemble_plain ι X)
  rw [he]
  exact (res_iso ..).comp (p.kun_bijective (by rw [Nat.card_eq_fintype_card,card]))

def expand (h : Rank A r) (i : ℤ) : P s A i ≃ₗ[ℂ] Stairs s A r i :=
  (LinearEquiv.ofBijective _ (p.bijective h i)).symm

lemma expand_assemble (h : Rank A r) (x : Stairs s A r i) :
    p.expand h i (p.assemble A r i x) = x :=
  (p.expand h i).apply_symm_apply x

lemma assemble_expand (h : Rank A r) (x : P s A i) :
    p.assemble A r i (p.expand h i x) = x :=
  (p.expand h i).symm_apply_apply x

lemma expand_nat (f : A ⟶ B) (a : Rank A r) (b : Rank B r) (x : P s B i) (j) :
    p.expand a i (resP s i f x) j =
      resG s _ f (p.expand b i x j) := by
  obtain ⟨x,rfl⟩ := (p.bijective b i).2 x
  rw [assemble_nat,expand_assemble,expand_assemble]
  rfl

lemma act_expand [HBFinite] {g : Gauge s} (hg : FixLine g)
    (a : Rank A r) (x : P s A i) (j) :
    act g _ _ (p.expand a i x j) =
      p.expand a i (act g _ _ x) j := by
  obtain ⟨x,rfl⟩ := (p.bijective a i).2 x
  have eq : act g _ _ (p.assemble A r i x) =
      p.assemble A r i (fun l => act g _ _ (x l)) := by
    simp only [assemble_apply,map_sum,p.act_phi hg]
  rw [eq,expand_assemble,expand_assemble]

include p in
lemma resP_injective (f : A ⟶ B) (a : Rank A r) (b : Rank B r)
    (inj : ∀ i, Injective (resG s i f)) (i) :
    Injective (resP s i f) := by
  intro x y h
  apply (p.expand b i).injective
  funext j
  exact inj _ (by rw [← p.expand_nat f a, ← p.expand_nat f a,h])

include p in
lemma vanishP (a : Rank A r) (h : ∀ j : Fin r, Subsingleton (G s A (i-2*j.val))) :
    Subsingleton (P s A i) :=
  ⟨fun _ _ => (p.expand a i).injective (funext (fun j => (h j).elim ..))⟩

lemma bijective_low (a : Rank A r) (e : d ≤ r)
    (low : ∀ j : ℕ, d ≤ j → Subsingleton (G s A (i-2*j))) :
    Bijective (p.assemble A d i) := by
  let u (x : Stairs s A r i) : Stairs s A d i := fun j => x ((Fin.castLEEmb e) j)
  have hu : Bijective u := by
    constructor
    · intro x y h
      funext j
      by_cases l : d ≤ j.val
      · exact (low _ l).elim ..
      · exact congrFun h ⟨j.val, by omega⟩
    · intro x
      refine ⟨fun j => if l : j.val < d then x ⟨j.val,l⟩ else 0, ?_⟩
      funext j
      simp [u]
  have eq : p.assemble A d i ∘ u = p.assemble A r i := by
    funext x
    rw [comp_apply,assemble_apply,assemble_apply]
    refine Fintype.sum_of_injective _ (Fin.castLEEmb e).injective _ _ ?_ (fun _ => rfl)
    intro j h
    have l : d ≤ j.val := le_of_not_gt (fun l => h ⟨⟨j.val,l⟩,rfl⟩)
    rw [(low _ l).elim (x j) 0,map_zero]
  rw [← hu.of_comp_iff,eq]
  exact p.bijective a i

end HP

def Nonneg (A : BundleCell k) : Prop := ∀ j, 0 ≤ A.deg j

lemma Nonneg.vanishG (a : Nonneg A) (h : i < 0) : Subsingleton (G s A i) :=
  low_van s (fun j => lt_of_lt_of_le h (a j))

lemma resG_of_iso (f : A ⟶ B) (h : IsIso (groundMap f)) (i) :
    Bijective (resG s i f) :=
  res_iso s (asIso (groundMap f)) i

lemma downstairs_iso (f : A ⟶ B) (h : IsIso (groundMap f)) (r i) :
    Bijective (downstairs s r i f) :=
  Bijective.piMap (fun _ => resG_of_iso s f h _)

lemma HP.bijective_side {s} [KunB] (p : HP s) (a : Rank A r) (nn : Nonneg A)
    (hi : i < 2 * Fintype.card ι) :
    Bijective (resP s i (side ι A)) := by
  have nu : Nonneg (high ι A) := nn
  have ub : Bijective (p.assemble (high ι A) (Fintype.card ι) i) :=
    p.bijective_low (a.high ι) (by omega) (fun _ _ => nu.vanishG s (by omega))
  rw [← ub.of_comp_iff]
  have eq :
      resP s i (side ι A) ∘ p.assemble (high ι A) (Fintype.card ι) i =
      p.assemble _ _ _ ∘ downstairs s (Fintype.card ι) i (side ι A) :=
    funext (p.assemble_nat _)
  rw [eq]
  exact (p.bijective (rank_trivialize ι (ground A)) i).comp
    (downstairs_iso s _ (isIso_ground_side ..) _ _)

namespace HP

variable {s} [KunB] (p : HP s)

def tip (pos : 0 < r) : Fin r := ⟨r-1,by omega⟩

def castG (A : BundleCell k) (e : i=t) : G s A i ≃ₗ[ℂ] G s A t :=
  e ▸ LinearEquiv.refl ℂ (G s A _)

omit [KunB] in
lemma castG_refl (x : G s A i) : castG A rfl x = x := rfl

def topComponent (a : Rank A r) (pos : 0 < r) (e : i-2*(r-1 : ℕ)=t)
    (x : P s A i) : G s A t :=
  castG A e (p.expand a i x (tip pos))

lemma topComponent_nat (f : A ⟶ B) (a : Rank A r) (b : Rank B r)
    (pos : 0 < r) (e : i-2*(r-1 : ℕ)=t) (x) :
    resG s t f (p.topComponent b pos e x) =
      p.topComponent a pos e (resP s i f x) := by
  subst t
  exact (p.expand_nat f a b x (tip pos)).symm

lemma act_topComponent [HBFinite] {g : Gauge s} (hg : FixLine g) (a : Rank A r)
    (pos : 0 < r) (e : i-2*(r-1 : ℕ)=t) (x) :
    act g _ _ (p.topComponent a pos e x) =
      p.topComponent a pos e (act g _ _ x) := by
  subst t
  exact p.act_expand hg a x (tip pos)

omit [KunB] in
lemma segre_degree (n r : ℕ) :
    2 * (↑(n + (r-1)) : ℤ) - 2 * (r-1 : ℕ) = 2*n := by omega

def segre (a : Rank A r) (pos : 0 < r) (n : ℕ) (x : G s A 0) : G s A (2*n) :=
  p.topComponent a pos (segre_degree n r) (p.phi (zero_add _) x)

lemma segre_nat (f : A ⟶ B) (a : Rank A r) (b : Rank B r)
    (pos : 0 < r) (n : ℕ) (x) :
    resG s _ f (p.segre b pos n x) = p.segre a pos n (resG s _ f x) := by
  rw [segre, p.topComponent_nat f a b,phi_nat,← segre]

/-- To compute the top component, one may present the result as a
degree-indexed family. -/
lemma topComponent_eq (a : Rank A r) (pos : 0 < r) (e : i-2*(r-1 : ℕ)=t)
    (x : P s A i) (z : ∀ i, G s A i)
    (h : p.expand a i x (tip pos) = z _) :
    p.topComponent a pos e x = z t := by subst t; exact h

end HP

lemma exactP_left (f : A ⟶ B) (i : ℤ) :
    Exact (resP s i (shiftMap f 1)) (resP s i (πCone f)) :=
  exact_left s (mapDG (proj k)) f i

lemma exactP_center (f : A ⟶ B) (i : ℤ) :
    Exact (resP s i (πCone f)) (resP s i (inCone f)) :=
  exact_center s (mapDG (proj k)) f i

lemma exactP_right (f : A ⟶ B) (i : ℤ) :
    Exact (resP s i (inCone f)) (resP s i f) :=
  exact_right s (mapDG (proj k)) f i

def prevP (A : BundleCell k) (i : ℤ) : P s A (i-1) ≃ₗ[ℂ] P s (A.shift 1) i :=
  enter s (mapDG (proj k)) A (add_sub_cancel ..)

lemma prevP_res (f : A ⟶ B) (x) :
    prevP s A i (resP s (i-1) f x) = resP s i (shiftMap f 1) (prevP s B i x) :=
  enter_res s (mapDG (proj k)) f _ x

lemma resP_shift_injective (f : A ⟶ B) (h : Injective (resP s (i-1) f)) :
    Injective (resP s i (shiftMap f 1)) := by
  rintro x y
  obtain ⟨x,rfl⟩ := (prevP s B i).surjective x
  obtain ⟨y,rfl⟩ := (prevP s B i).surjective y
  rw [← prevP_res, ← prevP_res]
  exact fun e => congrArg _ (h ((prevP s A i).injective e))

lemma resP_in_injective (f : A ⟶ B) (h : Surjective (resP s (i-1) f)) :
    Injective (resP s i (inCone f)) := by
  rw [injective_iff_map_eq_zero ..]
  intro x hx
  obtain ⟨y,rfl⟩ := (exactP_center s f i x).mp hx
  obtain ⟨y,rfl⟩ := (prevP s A i).surjective y
  obtain ⟨z,rfl⟩ := h y
  rw [prevP_res]
  exact (exactP_left s f i _).mpr ⟨_,rfl⟩

lemma van_cone (f : A ⟶ B) (h : Surjective (resP s (i-1) f)) (g : Injective (resP s i f)) :
    Subsingleton (P s (cone f) i) := by
  constructor
  intro x y
  apply resP_in_injective s f h
  apply g
  rw [(exactP_right s f i _).mpr ⟨x,rfl⟩,(exactP_right s f i _).mpr ⟨y,rfl⟩]

/-- Detection on a cone using its value on the head and comparison to another cone. -/
lemma cone_detect {D : BundleCell k}
    (f : A ⟶ B) (g : C ⟶ D) (a : A ⟶ C) (b : B ⟶ D)
    (w : a ≫ g = f ≫ b) (van : Subsingleton (P s B (i-1)))
    (inj : Injective (resP s (i-1) a))
    {x y : P s (cone g) i}
    (head : resP s i (inCone g) x = resP s i (inCone g) y)
    (test : resP s i (coneMap f g a b w) x = resP s i (coneMap f g a b w) y) :
    x = y := by
  obtain ⟨z,hz⟩ := (exactP_center s g i (x-y)).mp (by rw [map_sub,head,sub_self])
  have : z = 0 := by
    apply resP_shift_injective s a inj
    apply injEx (exactP_left s f i) ((prevP s B i).toEquiv.subsingleton_congr.mp van)
    rw [map_zero,map_zero,← resP_comp,← coneMap_πCone f g a b w,resP_comp,hz,map_sub,test,
        sub_self]
  rw [this,map_zero] at hz
  exact sub_eq_zero.mp hz.symm

/-- Quotient used to lift the Segre operation of index d. -/
abbrev DCore (d : ℕ) (A : BundleCell k) : BundleCell k :=
  cone (side (Fin d) A)

def toCore (d : ℕ) (A : BundleCell k) : A ⟶ DCore d A :=
  enterHigh (Fin d) A ≫ inCone _

def coreMap (d : ℕ) (f : A ⟶ B) : DCore d A ⟶ DCore d B :=
  coneMap _ _ _ _ (side_nat _ f)

lemma toCore_nat (d : ℕ) (f : A ⟶ B) :
    toCore d A ≫ coreMap d f = f ≫ toCore d B := by
  rw [toCore,coreMap,toCore,Category.assoc,inCone_coneMap,
    ← Category.assoc,← enterHigh_nat,Category.assoc]

abbrev TestCore (d : ℕ) (A : BundleCell k) : BundleCell k :=
  cone (toCore d A)

namespace HP

variable {s} [KunB] (p : HP s)

include p in
lemma low_core (a : Rank A r) (nn : Nonneg A) (d : ℕ) :
    Subsingleton (P s (DCore d A) (2*d-1)) :=
  van_cone s _ (p.bijective_side a nn (by rw [Fintype.card_fin]; omega)).2
    (p.bijective_side a nn (by rw [Fintype.card_fin]; omega)).1

variable [HBFinite] {g h : Gauge s}

/-- The core lift: realize the class representing phi(x) already on D,
with gauge control there. -/
lemma lift_core (a : Rank A r) (nn : Nonneg A) (d : ℕ)
    (hg : FixLine g) (hh : FixLine h) {x : G s A 0} (ex : act g _ _ x = act h _ _ x) :
    ∃ u : P s (DCore d A) (2*d), resP s _ (toCore d A) u = p.phi (zero_add _) x ∧
      act g _ _ u = act h _ _ u := by
  have b := resG_of_iso s _ (isIso_ground_enterHigh (Fin d) A) 0
  obtain ⟨w,hw⟩ := b.2 x
  have ew : act g _ _ w = act h _ _ w := by
    apply b.1
    rw [← act_resG,← act_resG,hw,ex]
  have z : resP s _ (side (Fin d) A) (p.phi (zero_add (2*d : ℤ)) w) = 0 := by
    rw [phi_nat,phi_plain_zero]
    intro k
    exact (by simpa using k.2.2)
  obtain ⟨u,hu⟩ := (exactP_right s _ _ _).mp z
  refine ⟨u, ?_, ?_⟩
  · rw [toCore,resP_comp,hu,phi_nat,hw]
  · apply resP_in_injective s (side (Fin d) A)
      (p.bijective_side a nn (by rw [Fintype.card_fin]; omega)).2
    rw [← act_resP,← act_resP,hu,p.act_phi hg,p.act_phi hh,ew]

end HP

variable {s} [HBFinite]

/-- Geometric hypothesis on the source A. For a linear test cone
D(A)/A, can map in a same-rank cell C detecting the base cohomology
and giving gauge agreement on the test cone. -/
def Detected (g h : Gauge s) (d r : ℕ) (A : BundleCell k) : Prop :=
  ∃ (C : BundleCell k) (u : C ⟶ A),
    Rank C r ∧ Nonneg C ∧
    (∀ i, Injective (resG s i u)) ∧ Agree g h (project (TestCore d C))

variable {g h : Gauge s}

lemma Detected.transfer (f : A ⟶ B) (inj : ∀ i, Injective (resG s i f))
    (hd : Detected g h d r A) : Detected g h d r B := by
  obtain ⟨C,u,c,n,j,hc⟩ := hd
  refine ⟨C,u ≫ f,c,n,?_,hc⟩
  intro i x y e
  rw [resG_comp,resG_comp] at e
  exact inj _ (j _ e)

lemma Detected.iso (e : A ≅ B) (hd : Detected g h d r A) : Detected g h d r B :=
  hd.transfer _ (fun i => (resG_iso s e i).1)

namespace HP

variable [KunB] (p : HP s)

lemma lift_phi (a : Rank A r) (b : Rank B r) (bn : Nonneg B)
    (hg : FixLine g) (hh : FixLine h)
    (van : Subsingleton (P s A (2*d))) (test : Detected g h d r A)
    (f : A ⟶ B) {x : G s B 0} (ex : act g _ _ x = act h _ _ x) :
    ∃ y : P s (cone f) (2*d),
      resP s _ (inCone f) y = p.phi (zero_add _) x ∧ act g _ _ y = act h _ _ y := by
  let k := f ≫ toCore d B
  obtain ⟨u,hu,eu⟩ := p.lift_core b bn d hg hh ex
  obtain ⟨z,hz⟩ := surjEx (exactP_right s k (2*d)) van u
  -- Lifted further along the intermediate cone; detect there.
  obtain ⟨C,j,c,nn,inj,hc⟩ := test
  have ez : act g _ _ z = act h _ _ z := by
    have w : j ≫ k = toCore d C ≫ coreMap d (j ≫ f) :=
      ((toCore_nat d (j ≫ f)).trans (Category.assoc ..)).symm
    apply cone_detect s _ _ _ _ w (p.low_core c nn d) (p.resP_injective j c a inj _)
    · rw [← act_resP,← act_resP,hz,eu]
    · rw [← act_resP,← act_resP]; exact hc _ _
  refine ⟨resP s _ (coneMap f k (𝟙 _) (toCore d B) (Category.id_comp _)) z, ?_, ?_⟩
  · rw [← resP_comp,inCone_coneMap,resP_comp,hz,hu]
  · rw [act_resP,act_resP,ez]

/-- Lift the Segre class to the cone over the ground objects.
The source satisfies a high-degree vanishing bound and `Detected`. -/
theorem lift_segre (a : Rank A r) (b : Rank B r) (bn : Nonneg B)
    (pos : 0 < r) (n : ℕ) (hg : FixLine g) (hh : FixLine h)
    (van : ∀ i : ℤ, 2*n ≤ i → Subsingleton (G s A i))
    (test : Detected g h (n + (r-1)) r A)
    (f : A ⟶ B) {x : G s B 0} (ex : act g _ _ x = act h _ _ x) :
    ∃ y : G s (cone f) (2*n),
      resG s _ (inCone f) y = p.segre b pos n x ∧ act g _ _ y = act h _ _ y := by
  have small : Subsingleton (P s A (2 * (↑(n + (r-1)) : ℤ))) :=
    p.vanishP a (fun j => van _ (by omega))
  obtain ⟨z,hz,ez⟩ := p.lift_phi a b bn hg hh small test f ex
  refine ⟨p.topComponent (a.cone f b) pos (segre_degree n r) z, ?_, ?_⟩
  · rw [p.topComponent_nat (inCone f) b, hz, segre]
  · rw [p.act_topComponent hg,p.act_topComponent hh,ez]

end HP

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Cell LB

variable {k : Type} [Field k] (s : k →+* ℂ)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {A B : Cell (BMat k ι)} {i : ℤ}

abbrev unsm (X : Cell (SmFT k)) := X.map (SmFT.forget k)

abbrev unsmMap {X Y : Cell (SmFT k)} (f : X ⟶ Y) : unsm X ⟶ unsm Y :=
  mapMap (SmFT.forget k) f

abbrev under (A : Cell (BMat k ι)) := A.map (BMat.forget k ι)
abbrev underMap (f : A ⟶ B) := mapMap (BMat.forget k ι) f

abbrev bundle (A : Cell (BMat k ι)) : BundleCell k := A.map (ofB k ι)
abbrev bundleMap (f : A ⟶ B) := mapMap (ofB k ι) f

lemma rank_bundle (A : Cell (BMat k ι)) : Rank (bundle A) (Fintype.card ι) := fun _ => rfl

def underIso (A : Cell (BMat k ι)) : ground (bundle A) ≅ unsm (under A) :=
  (A.mapCompIso (ofB k ι) (base k)).symm ≪≫
    A.mapCompIso (BMat.forget k ι) (SmFT.forget k)

lemma underIso_nat (f : A ⟶ B) :
    groundMap (bundleMap f) ≫ (underIso B).hom =
      (underIso A).hom ≫ unsmMap (underMap f) := by
  unfold groundMap bundleMap unsmMap underMap underIso
  rw [Iso.trans_hom,Iso.trans_hom,Category.assoc,Iso.symm_hom,Iso.symm_hom]
  erw [Iso.eq_inv_comp, ← Category.assoc, ← mapCompIso_naturality, Category.assoc,
    Iso.hom_inv_id_assoc, ← mapCompIso_naturality]
  rfl

lemma underIso_entry (A : Cell (BMat k ι)) (j) :
    Entry (underIso A).hom j j (𝟙 (A.X j).base.toSFT) :=
  ((Entry.compIsoInv A (ofB k ι) (base k) j).comp
    (Entry.compIso A (BMat.forget k ι) (SmFT.forget k) j)).cong (Category.id_comp _)

/-- Identify ground cohomology with that of the underlying smooth scheme cell. -/
abbrev transport (A : Cell (BMat k ι)) (i : ℤ) :
    H s (unsm (under A)) i ≃ₗ[ℂ] G s (bundle A) i :=
  isoH s i (underIso A)

lemma transport_nat (f : A ⟶ B) (x) :
    transport s A i (res s i (unsmMap (underMap f)) x) =
      resG s i (bundleMap f) (transport s B i x) := by
  unfold transport resG
  rw [isoH_apply,isoH_apply,← res_comp,← underIso_nat,res_comp]

namespace HP

variable {s} [KunB] (p : HP s)

/-- Same operation in the context that interfaces with the motivic input. -/
def operation (pos : 0 < Fintype.card ι)
    (A : Cell (BMat k ι)) (n : ℕ) (x : H s (unsm (under A)) 0) :
    H s (unsm (under A)) (2*n) :=
  (transport s A _).symm (p.segre (rank_bundle A) pos n (transport s A _ x))

lemma transport_operation (pos : 0 < Fintype.card ι) (n : ℕ) (x) :
    transport s A _ (p.operation pos A n x) =
      p.segre (rank_bundle A) pos n (transport s A _ x) :=
  LinearEquiv.apply_symm_apply _ _

lemma operation_nat (pos : 0 < Fintype.card ι) (n : ℕ) (f : A ⟶ B) (x) :
    res s _ (unsmMap (underMap f)) (p.operation pos B n x) =
      p.operation pos A n (res s _ (unsmMap (underMap f)) x) := by
  apply (transport s A _).injective
  rw [transport_nat,transport_operation,transport_operation,transport_nat]
  exact p.segre_nat ..

theorem lift_operation [HBFinite] {g h : Gauge s} (hg : FixLine g) (hh : FixLine h)
    (pos : 0 < Fintype.card ι) (n : ℕ) (f : A ⟶ B) (bn : ∀ j, 0 ≤ B.deg j)
    (van : ∀ i : ℤ, 2*n ≤ i → Subsingleton (G s (bundle A) i))
    (test : Detected g h (n + (Fintype.card ι - 1)) (Fintype.card ι) (bundle A))
    {x : H s (unsm (under B)) 0} (ex : act g _ _ x = act h _ _ x) :
    ∃ y : H s (unsm (cone (underMap f))) (2*n),
      res s _ (unsmMap (inCone _)) y = p.operation pos B n x ∧ act g _ _ y = act h _ _ y := by
  obtain ⟨z,hz,ez⟩ := p.lift_segre (rank_bundle A) (rank_bundle B) bn pos n hg hh van
    test (bundleMap f) (x := transport s B _ x) (by
      rw [transport,isoH_apply,act_res,act_res,ex])
  have w : (underIso A).inv ≫ groundMap (bundleMap f) =
      unsmMap (underMap f) ≫ (underIso B).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← underIso_nat,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  let q : unsm (cone (underMap f)) ⟶ ground (cone (bundleMap f)) :=
    (mapConeIso _ _).hom ≫ coneMap _ _ _ _ w ≫ (mapConeIso _ _).inv
  refine ⟨res s _ q z, ?_, by rw [act_res,act_res,ez]⟩
  apply (transport s B _).injective
  rw [transport_operation, ← hz, transport, isoH_apply, resG,
    ← res_comp, ← res_comp]
  unfold q groundMap unsmMap
  rw [Category.assoc, map_inCone_assoc, inCone_coneMap_assoc, Iso.hom_inv_id_assoc,
    ← map_inCone (base k), Category.assoc, Iso.hom_inv_id, Category.comp_id]

end HP

/-! ### Line test formalism -/

abbrev LineCell (k : Type) [Field k] := Cell (BMat k (Fin 1))

variable {L L' : LineCell k}

abbrev repeatLines (L : LineCell k) (t : Finset ι) :=
  L.map (BMat.Rho.diag t).push

abbrev repeatMap (t : Finset ι) (f : L ⟶ L') :=
  mapMap (BMat.Rho.diag t).push f

abbrev repeated (L : LineCell k) (t : Finset ι) : BundleCell k :=
  bundle (repeatLines L t)

def repeatIso (L : LineCell k) (t : Finset ι) :
    under (repeatLines L t) ≅ under L :=
  (L.mapCompIso (BMat.Rho.diag t).push (BMat.forget k ι)).symm

lemma repeatIso_nat (t : Finset ι) (f : L ⟶ L') :
    underMap (repeatMap t f) ≫ (repeatIso L' t).hom =
      (repeatIso L t).hom ≫ underMap f := by
  unfold underMap repeatMap repeatIso
  erw [Iso.symm_hom,Iso.symm_hom,Iso.eq_inv_comp, ← Category.assoc,
    ← mapCompIso_naturality,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

def floorIso (L : LineCell k) (t : Finset ι) :
    ground (repeated L t) ≅ unsm (under L) :=
  underIso _ ≪≫ mapIso _ (repeatIso L t)

lemma floorIso_entry (L : LineCell k) (t : Finset ι) (j) :
    Entry (floorIso L t).hom j j (𝟙 (L.X j).base.toSFT) := by
  refine ((underIso_entry (repeatLines L t) j).comp
    ((Entry.compIsoInv L (BMat.Rho.diag t).push (BMat.forget k ι) j).map
      (SmFT.forget k))).cong ?_
  erw [Category.id_comp,(SmFT.forget k).map_id]
  rfl

abbrev specializeLine (t : Finset ι) (f : repeatLines L t ⟶ A) :
    under L ⟶ under A :=
  (repeatIso L t).inv ≫ underMap f

lemma unsmMap_comp {X Y Z : Cell (SmFT k)} (f : X ⟶ Y) (g : Y ⟶ Z) :
    unsmMap (f ≫ g) = unsmMap f ≫ unsmMap g := mapMap_comp ..

lemma unsmMap_id (X : Cell (SmFT k)) : unsmMap (𝟙 X) = 𝟙 _ := mapMap_id ..

lemma unsmMap_bijective {X Y : Cell (SmFT k)} (e : X ≅ Y) (i) :
    Function.Bijective (res s i (unsmMap e.hom)) := res_iso s (mapIso _ e) i

namespace HP
variable {s} [KunB] (p : HP s) (pos : 0 < Fintype.card ι)
variable (t : Finset ι) (n : ℕ)

def lineTest (L : LineCell k) (x : H s (unsm (under L)) 0) :
    H s (unsm (under L)) (2*n) :=
  res s _ (unsmMap (repeatIso L t).inv)
    (p.operation pos _ n (res s _ (unsmMap (repeatIso L t).hom) x))

lemma lineTest_repeat (x : H s (unsm (under L)) 0) :
    res s _ (unsmMap (repeatIso L t).hom) (p.lineTest pos t n L x) =
      p.operation pos _ n (res s _ (unsmMap (repeatIso L t).hom) x) := by
  rw [lineTest, ← res_comp, ← unsmMap_comp, Iso.hom_inv_id, unsmMap_id,res_id]

lemma lineTest_floor (x : H s (unsm (under L)) 0) :
    res s _ (floorIso L t).hom (p.lineTest pos t n L x) =
      p.segre (rank_bundle (repeatLines L t)) pos n (res s _ (floorIso L t).hom x) := by
  change res s _ ((underIso _).hom ≫ unsmMap (repeatIso L t).hom) _ =
    p.segre _ pos n (res s _ ((underIso _).hom ≫ unsmMap (repeatIso L t).hom) x)
  rw [res_comp,lineTest_repeat,res_comp]
  exact p.transport_operation ..

lemma operation_specializeLine (f : repeatLines L t ⟶ A) (x) :
    res s _ (unsmMap (specializeLine t f)) (p.operation pos A n x) =
      p.lineTest pos t n L (res s _ (unsmMap (specializeLine t f)) x) := by
  rw [specializeLine,unsmMap_comp,res_comp,operation_nat,lineTest,res_comp,
    ← res_comp _ (unsmMap (repeatIso L t).hom), ← unsmMap_comp,
    Iso.hom_inv_id,unsmMap_id,res_id]

lemma lineTest_nat (f : L ⟶ L') (x) :
    res s _ (unsmMap (underMap f)) (p.lineTest pos t n L' x) =
      p.lineTest pos t n L (res s _ (unsmMap (underMap f)) x) := by
  apply (unsmMap_bijective s (repeatIso L t) _).1
  rw [lineTest_repeat, ← res_comp, ← unsmMap_comp, ← repeatIso_nat, unsmMap_comp, res_comp,
    lineTest_repeat, operation_nat, ← res_comp, ← unsmMap_comp, repeatIso_nat,
    unsmMap_comp,res_comp]

variable {α β : Type} [Finite α] [Finite β]
variable (q : unsm (under L) ⟶ PS k α)

def LineFormula : Prop :=
  p.lineTest pos t n L (res s _ q (p.hp α 0)) =
    (Nat.multichoose t.card n : ℂ) • res s _ q (p.hp α (2*n))

lemma lineFormula_of_larger (q' : unsm (under L') ⟶ PS k β) (e : α ↪ β)
    (f : L ⟶ L') (w : unsmMap (underMap f) ≫ q' = q ≫ PSMap k e)
    (h : p.LineFormula pos t n q') :
    p.LineFormula pos t n q := by
  have nat i : res s i (unsmMap (underMap f)) (res s i q' (p.hp β i)) =
      res s i q (p.hp α i) := by rw [← res_comp,w,res_comp,p.natural]
  unfold LineFormula at *
  rw [← nat 0, ← lineTest_nat,h,map_smul,nat]

abbrev floorMap : ground (repeated L t) ⟶ PS k α :=
  (floorIso L t).hom ≫ q

abbrev floorHP (i) : G s (repeated L t) i :=
  res s i (floorMap t q) (p.hp α i)

/-- To calculate Segre on a line-classifying test, it suffices to identify
the coefficient of the expected top class in a projective bundle relation. -/
lemma lineFormula_of_relations
    (full : ∀ i, Function.Surjective (res s i q))
    (d : ℕ) (e : d = n + (Fintype.card ι - 1))
    (h : ∀ c : Fin (Fintype.card ι) → ℂ,
      (p.phi (zero_add (2*d : ℤ)) (p.floorHP t q 0) =
        ∑ j, c j • p.phi (sub_add_cancel (2*d : ℤ) (2*j.val)) (p.floorHP t q _)) →
      c (tip pos) = Nat.multichoose t.card n) :
    p.LineFormula pos t n q := by
  apply (res_iso s (floorIso L t) _).1
  rw [lineTest_floor,map_smul,← res_comp,← res_comp]
  let z := p.phi (zero_add (2*d : ℤ)) (p.floorHP t q 0)
  have a : Rank (repeated L t) (Fintype.card ι) := rank_bundle _
  let x := p.expand a _ z
  have choose_j (j) : ∃ c : ℂ, c • p.floorHP t q _ = x j := by
    obtain ⟨y,hy⟩ := (res_iso s (floorIso L t) _).2 (x j)
    obtain ⟨y,rfl⟩ := full _ y
    obtain ⟨c,rfl⟩ := p.span y
    rw [← res_comp,map_smul] at hy
    exact ⟨_,hy⟩
  choose c hc using choose_j
  have top := h c (by
    change z = _
    conv => lhs; rw [← p.assemble_expand a z,assemble_apply]
    exact Finset.sum_congr rfl (fun j _ => by
      change p.phi _ (x j) = _
      rw [← hc,map_smul]))
  subst d
  exact p.topComponent_eq a pos (segre_degree ..) z
    (fun i => (Nat.multichoose t.card n : ℂ) • p.floorHP t q i)
    (by rw [← top,hc])

lemma test_specializeLine
    (f : repeatLines L t ⟶ A) (x)
    (h : p.LineFormula pos t n q)
    (unit : res s _ (unsmMap (specializeLine t f)) x =
      res s _ q (scalarOne s (projSp k α))) :
    res s _ (unsmMap (specializeLine t f)) (p.operation pos A n x) =
      (Nat.multichoose t.card n : ℂ) • res s _ q (p.hp α (2*n)) := by
  rw [p.operation_specializeLine,unit,← p.zero]
  exact h

end HP

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
