module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.DSequence
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TComplex
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairLES
public import OAI.NumberTheory.Transcendence.Deep.Et.SchPairDescent


@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

namespace Deep.ATower.Hom

variable {p : ℕ} [Fact p.Prime] {A : ATower p} {B : ATower p} {C : ATower p}
  {D : ATower p}

lemma cx_square {a : B.Hom D} {b : A.Hom B} {c : C.Hom D} {d : A.Hom C}
    (h : a.comp b = c.comp d) (x) :
    a.cx (b.cx x) = c.cx (d.cx x) := by
  rw [← LinearMap.comp_apply, ← comp_cx, h, comp_cx, LinearMap.comp_apply]

end Deep.ATower.Hom

namespace Et.SchPair

open Deep

variable (P : SchPair) {Q T : SchPair} (p : ℕ) [Fact p.Prime] (i : ℤ)

abbrev CX := (P.tower p i).CX

def πCX : P.CX p i →ₗ[ℂ] (Et.tower P.X p i).CX := (P.πTower p i).cx

open scoped OAI.NumberTheory.Transcendence.Modularity.CScalar in
lemma πCX_surjective [EtIntegralBC.{0}] {k : Type} [Field k] [IsAlgClosed k]
    (a : P.X ⟶ Sp k) [LocallyOfFiniteType a] [QuasiCompact a]
    (h : P.boundary.Finite) (hi : i ≠ 0) :
    Function.Surjective (P.πCX p i) :=
  LinearMap.baseChange_surjective _ (P.lim_π_surjective a h hi)

variable {P}

def Hom.pullCX (f : P.Hom Q) : Q.CX p i →ₗ[ℂ] P.CX p i :=
  (f.pullTower p i).cx

def cutCX (c : P.Cut) : P.CX p i →ₗ[ℂ] P.CX p i :=
  (P.cutTower p c i).cx

lemma πCX_pull (f : P.Hom Q) (x) :
    P.πCX p i (f.pullCX p i x) = (Et.pullTower p i f.map).cx (Q.πCX p i x) :=
  ATower.Hom.cx_square (f.π_pullTower p i) x

@[simp] lemma pullCX_id : P.id.pullCX p i = LinearMap.id := by simp [Hom.pullCX]

lemma pullCX_trans (f : P.Hom Q) (g : Q.Hom T) :
    (f.trans g).pullCX p i = f.pullCX p i ∘ₗ g.pullCX p i := by simp [Hom.pullCX]

@[simp] lemma pullCX_frob (q : ℕ) [Fact q.Prime] (h : (q : Γ(P.X, ⊤)) = 0) :
    (P.frobPair q h).pullCX p i = LinearMap.id := by
  suffices (P.frobPair q h).pullTower p i = .id _ by rw [Hom.pullCX, this, ATower.Hom.id_cx]
  ext r x
  exact LinearMap.congr_fun (pull_frobPair ..) x

lemma cutCX_pull (f : P.Hom Q) (c : P.Cut) (d : Q.Cut)
    (h : ∀ x, f.map x ∈ Q.interior → (x ∈ c ↔ f.map x ∈ d)) (x) :
    cutCX p i c (f.pullCX p i x) = f.pullCX p i (cutCX p i d x) := by
  apply ATower.Hom.cx_square
  ext r y
  exact cut_pull _ f c d h i y

lemma cutCX_pull_congr [EtIntegralBC.{0}] {k : Type} [Field k] [IsAlgClosed k]
    (f g : P.Hom Q) (a : Q.X ⟶ Sp k) [LocallyOfFiniteType a] [IsSeparated a]
    [LocallyOfFiniteType (f.map ≫ a)]
    (ha : f.map ≫ a = g.map ≫ a)
    (c : P.Cut) (h : ∀ x ∈ c, IsClosed {x} → f.map x = g.map x) (x) :
    cutCX p i c (f.pullCX p i x) = cutCX p i c (g.pullCX p i x) := by
  apply ATower.Hom.cx_square
  ext r y
  exact cut_pull_congr _ f g a ha c h i y

lemma cutCX_pull_disjoint (f : P.Hom Q) (c : P.Cut) (d : Q.Cut)
    (h : ∀ x ∈ c, f.map x ∉ d) (x) :
    cutCX p i c (f.pullCX p i (cutCX p i d x)) = 0 := by
  have hz : (P.cutTower p c i).comp ((f.pullTower p i).comp (Q.cutTower p d i)) = 0 := by
    ext r y
    exact f.cut_pull_cut_disjoint _ c d h i y
  simpa [cutCX, Hom.pullCX] using congrArg (fun e => ATower.Hom.cx e x) hz

@[simp] lemma cutCX_cut (c : P.Cut) (x) : cutCX p i c (cutCX p i c x) = cutCX p i c x := by
  have he : (P.cutTower p c i).comp (P.cutTower p c i) = P.cutTower p c i := by
    ext r y
    exact cut_cut ..
  simpa [cutCX] using congrArg (fun e => ATower.Hom.cx e x) he

lemma cutCX_disjoint (c d : P.Cut) (h : ∀ x ∈ c, x ∉ d) (x) :
    cutCX p i c (cutCX p i d x) = 0 := by
  simpa using cutCX_pull_disjoint p i P.id c d h x

lemma sum_cutCX {I : Type*} [Fintype I] (c : I → P.Cut)
    (h : ∀ x ∈ P.interior, ∃! j, x ∈ c j) (x) :
    ∑ j, cutCX p i (c j) x = x := by
  have he : ∑ j, P.cutTower p (c j) i = ATower.Hom.id _ := by
    ext r y
    let := (P.tower p i).add r
    let ev : (P.tower p i).Hom (P.tower p i) →+ P.tower p i r :=
      ⟨⟨fun f => f.f r y, rfl⟩, fun _ _ => rfl⟩
    exact (map_sum ev _ _).trans (P.sum_cut _ c h i y)
  simpa [cutCX, LinearMap.sum_apply] using congrArg (fun e => ATower.Hom.cx e x) he

/-- Fiber cut when a labeling is locally constant on the interior. -/
def fiberCut {I : Type*} (f : P.X → I)
    (lc : IsLocallyConstant (fun x : P.interior => f x)) (j : I) : P.Cut where
  set := {x | x ∈ P.interior ∧ f x = j}
  subset' := fun _ h => h.1
  isOpen' := by
    convert! P.isOpen_interior.isOpenMap_subtype_val _ (lc {j})
    ext
    simp
    tauto
  isOpen_compl' := by
    convert! P.isOpen_interior.isOpenMap_subtype_val _ (lc {j}ᶜ)
    ext
    simp
    tauto

end Et.SchPair

namespace Modularity.LLC.Split

open Arith Arith.Local Et

variable (q : Nat.Primes) (m : Lvl)

/-- The special model relative to the supersingular locus. -/
abbrev pair : SchPair :=
  ⟨Zk q m, forget _ _ _ ⁻¹' ss q m, (isClosed_ss ..).preimage (forget _ _ _).continuous⟩

def lab (x : Zk q m) := label (forget _ _ _ x)

lemma boundary_iff (x : Zk q m) : x ∈ (pair q m).boundary ↔ forget _ _ _ x ∈ ss q m := Set.mem_preimage

lemma interior_iff (x : Zk q m) : x ∈ (pair q m).interior ↔ forget _ _ _ x ∈ ordinary q m :=
  not_congr (boundary_iff ..)

lemma lc_lab : IsLocallyConstant (fun x : (pair q m).interior => lab q m x) :=
  lc_label_comp _ ((forget ..).continuous.comp continuous_subtype_val) fun x => (interior_iff ..).mp x.property

abbrev line (L : OL q (m.depth q)) : (pair q m).Cut :=
  SchPair.fiberCut (lab q m) (lc_lab q m) L

variable {m} {n l : Lvl} {g g' : GLAd}

open CategoryTheory.Limits

lemma points_ext {x y : Zk q m}
    (hf : forget _ _ _ x = forget _ _ _ y) (he : eps x = eps y) :
    x = y := by
  let f := forget q m (kBar q)
  obtain ⟨z,rfl,rfl⟩ := Scheme.Pullback.exists_preimage_pullback x y hf
  let s := (pullback f f).fromSpecResidueField z
  suffices s ≫ pullback.fst f f = s ≫ pullback.snd f f by
    simpa [s] using congrArg (fun g => g default) this
  refine hom_ext ?_ ?_ ?_
  · rw [← forget_fst, Category.assoc, pullback.condition_assoc, Category.assoc]
  · rw [← forget_snd, Category.assoc, pullback.condition_assoc, Category.assoc]
  · intro x
    simpa [s]

lemma finite_boundary (m) : (pair q m).boundary.Finite :=
  Set.Finite.of_finite_image (f := fun x : Zk q m => (forget _ _ _ x, eps x))
    (((finite_ss q m).prod (Set.finite_univ (α := Vol m (OBar q)))).subset
      (Set.image_subset_iff.mpr (fun _ hx => ⟨(boundary_iff ..).mp hx, trivial⟩)))
    (Set.injOn_of_injective (f := fun x : Zk q m => (forget _ _ _ x, eps x)) fun _ _ h =>
      points_ext _ (congrArg Prod.fst h) (congrArg Prod.snd h))

lemma forget_mv (h : Dom m n g) (x : Zk q n) :
    forget _ _ _ (mv q (kBar q) h x) = specialMove q h (forget _ _ _ x) := by
  rw [← Scheme.Hom.comp_apply, mv_forget]; rfl

lemma forget_gal (σ : GQp q) (x : Zk q m) :
    forget _ _ _ (gal m (kBar q) σ x) = Fiber.gal _ _ σ (forget _ _ _ x) := by
  rw [← Scheme.Hom.comp_apply, gal_forget]; rfl

lemma mv_boundary (h : Dom m n g) (x) :
    mv q (kBar q) h x ∈ (pair q m).boundary ↔ x ∈ (pair q n).boundary := by
  rw [boundary_iff, boundary_iff, forget_mv, specialMove_mem_ss]

lemma gal_boundary (σ : GQp q) (x) :
    gal m (kBar q) σ x ∈ (pair q m).boundary ↔ x ∈ (pair q m).boundary := by
  rw [boundary_iff, boundary_iff, forget_gal, ← Set.mem_preimage, gal_preimage_ss]

abbrev mvPair (h : Dom m n g) : (pair q n).Hom (pair q m) :=
  ⟨mv q (kBar q) h, fun _ => (mv_boundary _ h _).mpr⟩

abbrev galPair (m : Lvl) (σ : GQp q) : (pair q m).Hom (pair q m) :=
  ⟨gal _ _ σ, fun _ => (gal_boundary _ σ _).mpr⟩

lemma mv_interior (h : Dom m n g) (x) :
    mv q (kBar q) h x ∈ (pair q m).interior ↔ x ∈ (pair q n).interior :=
  not_congr (mv_boundary _ h _)

lemma gal_interior (σ : GQp q) (x) :
    gal m (kBar q) σ x ∈ (pair q m).interior ↔ x ∈ (pair q m).interior :=
  not_congr (gal_boundary _ σ _)

section

variable (p : Nat.Primes) (a : ℤ)

abbrev ordinarySys : MovSys Lvl where
  V m := (pair q m).CX p a
  act h := (mvPair q h).pullCX p a
  act_K m g hg := by
    refine Eq.trans ?_ (SchPair.pullCX_id (P := pair q m) p a)
    refine congrArg (SchPair.Hom.pullCX p a) (SchPair.Hom.ext ?_)
    exact mv_trivial _ _ _ hg
  act_mul h k := by
    refine Eq.trans ?_ (SchPair.pullCX_trans p a (mvPair q h) (mvPair q k))
    refine congrArg (SchPair.Hom.pullCX p a) (SchPair.Hom.ext ?_)
    exact (mv_comp _ _ h k).symm

variable (m)

abbrev ordπ : (ordinarySys q p a).V m →ₗ[ℂ] Special p q a m :=
  (pair q m).πCX p a

lemma ordπ_surjective [EtIntegralBC.{0}] (ha : a ≠ 0) :
    Function.Surjective (ordπ q m p a) :=
  SchPair.πCX_surjective (pair q m) p a (π q m (kBar q)) (finite_boundary q m) ha

variable {m}

lemma ordπ_act (h : Dom m n g) (x) :
    ordπ q n p a ((ordinarySys q p a).act h x) =
      pullCX p a (mv q (kBar q) h) (ordπ q m p a x) :=
  SchPair.πCX_pull _ _ (mvPair q h) _

abbrev galAct (m) (σ : GQp q) : (ordinarySys q p a).V m →ₗ[ℂ] (ordinarySys q p a).V m :=
  (galPair q m σ).pullCX p a

lemma ordπ_gal (σ : GQp q) (x) :
    ordπ q m p a (galAct q p a m σ x) =
      pullCX p a (gal m (kBar q) σ) (ordπ q m p a x) :=
  SchPair.πCX_pull _ _ (galPair q m σ) _

def cut (L : OL q (m.depth q)) : (ordinarySys q p a).V m →ₗ[ℂ] (ordinarySys q p a).V m :=
  SchPair.cutCX p a (line q m L)

@[simp] lemma cut_cut (L : OL q (m.depth q)) (x) :
    cut q p a L (cut q p a L x) = cut q p a L x :=
  SchPair.cutCX_cut ..

lemma cut_ne {L M : OL q (m.depth q)} (hne : L ≠ M) (x) :
    cut q p a L (cut q p a M x) = 0 :=
  SchPair.cutCX_disjoint p a (line _ _ L) (line _ _ M) (fun _ h k => hne (h.2.symm.trans k.2)) _

lemma sum_cut [Fintype (OL q (m.depth q))] (x : (ordinarySys q p a).V m) :
    ∑ L, cut q p a L x = x :=
  SchPair.sum_cutCX p a (line q m)
    (fun x hx => ⟨lab q m x, ⟨hx,rfl⟩,fun _ h => h.2.symm⟩) _

lemma cut_ext {x y : (ordinarySys q p a).V m}
    (h : ∀ L, cut q p a L x = cut q p a L y) : x = y := by
  let := Fintype.ofFinite (OL q (m.depth q))
  rw [← sum_cut q p a x, ← sum_cut q p a y]
  simp only [h]

abbrev kAct (m) (k : GLq.K q) := (ordinarySys q p a).act (.singleK m k)

lemma kAct_cancel (k : GLq.K q) (x) : kAct q p a m k (kAct q p a m k⁻¹ x) = x := by
  rw [kAct, kAct, ← LinearMap.comp_apply, ← MovSys.act_mul, MovSys.act_K _ _ (by simp)]
  rfl

variable [Strata]

lemma cut_kAct (hm : Safe q m) (k : GLq.K q) (L) (x) :
    cut q p a (k • L) (kAct q p a m k x) =
      kAct q p a m k (cut q p a L x) := by
  refine SchPair.cutCX_pull p a (mvPair q (.singleK m k)) (line q m _) (line q m _) ?_ x
  intro y hy
  have hy' := (mv_interior q (.singleK m k) y).mp hy
  refine and_congr (iff_of_true hy' hy) ?_
  change lab q m y = _ ↔ lab q m (mv _ _ _ y) = _
  rw [lab, lab, forget_mv, label_move_K hm k ((interior_iff ..).mp hy'), inv_smul_eq_iff]

lemma cut_galAct (σ : GQp q) (L) (x) :
    cut q p a L (galAct q p a m σ x) = galAct q p a m σ (cut q p a L x) := by
  refine SchPair.cutCX_pull p a (galPair q m σ) (line q m _) (line q m _) ?_ x
  intro y hy
  refine and_congr (iff_of_true ((gal_interior _ _ _).mp hy) hy) ?_
  change lab q m y = _ ↔ lab q m (gal _ _ σ y) = _
  rw [lab, lab, forget_gal, label_gal]

/-- Written this way to avoid repeated submodule reasoning. -/
lemma ord_induction (hm : Safe q m) (P : (ordinarySys q p a).V m → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x + y))
    (first : ∀ k x, P (kAct q p a m k (cut q p a 1 x))) (x) : P x := by
  let := Fintype.ofFinite (OL q (m.depth q))
  rw [← sum_cut q p a x]
  refine Finset.sum_induction _ P add zero ?_
  intro L _
  obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq (M := GLq.K q) 1 L
  rw [← kAct_cancel q p a k x, cut_kAct q p a hm]
  exact first ..

end

lemma exists_forget {x : Zk q m} (hc : IsClosed {x}) :
    ∃ y, Fiber.ofPt y = forget _ _ _ x :=
  Fiber.exists_ofPt (by simpa only [Set.image_singleton] using
    (forget q m (kBar q)).isClosedMap _ hc)

section

variable (p : Nat.Primes) (a : ℤ)

lemma galAct_one (x) : galAct q p a m 1 x = x := by
  have e : galPair q m 1 = (pair q m).id := by
    apply SchPair.Hom.ext
    change gal _ _ _ = 𝟙 _
    apply hom_ext <;> simp
  rw [galAct, e, SchPair.pullCX_id]
  rfl

variable [Strata] [EtIntegralBC.{0}]

/-- On the first line the inertial action matches diagonal action according
to action on roots of unity. -/
lemma kAct_eq_gal (hm : Safe q m) (k : GLq.K q)
    (hk : k.val ∈ GLq.K1 q (m.depth q)) (σ : GQp q) (hσ : σ ∈ inertia q)
    (he : ∀ ε : Vol m (OBar q),
      angle m (GLAd.single q k) • ε = ε.map (gMap _ σ⁻¹)) (x) :
    kAct q p a m k (cut q p a 1 x) = galAct q p a m σ (cut q p a 1 x) := by
  rw [← cut_kAct q p a hm, ← cut_galAct,
    (OL.smul_one_eq_one k).mpr (GLq.K1_le_K0 _ _ hk)]
  have ef : (mvPair q (.singleK m k)).map ≫ π q m (kBar q) = π q m (kBar q) := mv_π ..
  have : LocallyOfFiniteType ((mvPair q (.singleK m k)).map ≫ π q m (kBar q)) :=
    by rw [ef]; infer_instance
  refine SchPair.cutCX_pull_congr p a (mvPair q (.singleK m k)) (galPair q m σ)
    (π q m (kBar q)) ?_ (line q m _) ?_ x
  · rw [ef]
    change _ = gal _ _ σ ≫ _
    rw [gal_π, gMap_inertia_kBar hσ, Sp.map_id, Category.comp_id]
  · intro y hy hc
    change mv q (kBar q) _ y = gal m (kBar q) _ y
    apply points_ext
    · obtain ⟨b,hb⟩ := exists_forget q hc
      have hl : LLC.lab b = 1 := by rw [← label_ofPt, hb]; exact hy.2
      rw [forget_mv, forget_gal, Fiber.gal_inertia_kBar _ hσ,
        ← hb, specialMove, Fiber.xmap_ofPt, fixed_of_first_or_ss hm hk hl]
      rfl
    · rw [eps_mv, Vol.reduce_refl, eps_gal, he]

lemma fixed_det (hm : Safe q m) (k : GLq.K q)
    (hk : k.val ∈ GLq.K1 q (m.depth q)) (hd : GLAd.det (GLAd.single q k) = 1) (x) :
    kAct q p a m k (cut q p a 1 x) = cut q p a 1 x := by
  have ha : angle m (GLAd.single q k) = 1 :=
    Units.ext (by rw [val_angle, hd]; simp)
  rw [kAct_eq_gal q p a hm k hk 1 (one_mem _) (by simp [ha]), galAct_one]

variable {d : ℕ}

lemma ordinary_ksup (i : DLvl q d) (x) (hx : x ∈ Ksup (((ordinarySys q p a).depth q d).levelK i)) :
    x = 0 := by
  let V := ((ordinarySys q p a).depth q d).levelK i
  have hk : (up q).val ∈ GLq.K1 q (i.lvl.depth q) := by simp [up_val, GLq.n_mem_K1]
  have he : up q • (1 : OL q (i.lvl.depth q)) = 1 :=
    (OL.smul_one_eq_one _).mpr (GLq.K1_le_K0 _ _ hk)
  have hh (y : V) : cut q p a (m := i.lvl) 1 (V.ρ (up q) y) = cut q p a (m := i.lvl) 1 y := by
    have e := cut_kAct q p a i.safe (up q) 1 y
    rw [he, fixed_det q p a i.safe _ hk (by simp [GLAd.det_single, up_val])] at e
    exact e
  apply cut_ext q p a (m := i.lvl)
  intro L
  obtain ⟨k,rfl⟩ := MulAction.exists_smul_eq (M := GLq.K q) 1 L
  have hz : cut q p a (m := i.lvl) 1 (kAct q p a _ k⁻¹ x) = 0 :=
    Ksup.ann V (cut q p a (m := i.lvl) 1) hh (Ksup.act V _ hx)

  rw [map_zero, ← kAct_cancel q p a (m := i.lvl) k x, cut_kAct q p a i.safe, hz, map_zero]

lemma special_ksup (ha : a ≠ 0) (i : DLvl q d) (x) (hx : x ∈ Ksup (specialK p i a)) :
    x = 0 := by
  obtain ⟨y,hy,rfl⟩ := Ksup.lift' (((ordinarySys q p a).depth q d).levelK i)
    (specialK p i a) (ordπ q i p a) (fun k => ordπ_act q p a (.singleK i k))
    (MovSys.levelK_smooth _ _) hx (ordπ_surjective q i p a ha x)
  rw [ordinary_ksup _ _ _ i y hy, map_zero]

end

end Modularity.LLC.Split
end OAI.NumberTheory.Transcendence
