module

public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.BundleFormula
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact

/-!
# Scalar extension on cohomology packages

`Coh.Ext` records a scalar extension over good objects.
`Coh.extend` implements the operation by tensor product (with canonical `Ext`).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
open CategoryTheory AlgebraicGeometry
universe u v w
variable {k R S T : Type} [CommRing k] [CommRing R] [CommRing S] [CommRing T]
variable (H : Coh.{u} k R) (K : Coh.{v} k S) (σ : R →+* S) (good : SchFT k → Prop)

structure Ext where
  map {X} : good X → ∀ (i : ℤ), H.g X i →ₛₗ[σ] K.g X i
  isBC {X} (hx : good X) (i : ℤ) : IsBC σ (map hx i)
  one {X} (hx : good X) : map hx 0 (H.one X) = K.one X
  cup {X} (hx : good X) {i j n : ℤ} (h : i+j=n) (x : H.g X i) (y : H.g X j) :
    map hx n (H.cup X h x y) = K.cup X h (map hx i x) (map hx j y)
  pull {X Y} (hx : good X) (hy : good Y) (f : X ⟶ Y) (i : ℤ) (x : H.g Y i) :
    map hx i (H.pull f i x) = K.pull f i (map hy i x)

namespace Ext
variable {H K σ good} (e : H.Ext K σ good) {X : SchFT k}

def WithC1 (c : H.C1) (d : K.C1) : Prop :=
  ∀ {X} (hx : good X) (L : X.X.Line), e.map hx 2 (c X L) = d X L

lemma pow (hx : good X) {i : ℤ} (x : H.g X i) (n : ℕ) {j : ℤ} (h : n*i=j) :
    e.map hx j (H.pow X x n h) = K.pow X (e.map hx i x) n h := by
  induction n generalizing j with
  | zero =>
    obtain rfl : j = 0 := by simp [← h]
    simp [e.one]
  | succ n ih =>
    rw [H.pow_succ _ _ n h rfl, K.pow_succ _ _ n h rfl, e.cup, ih]

include e in
lemma law (hl : H.Law good) : K.Law good where
  pull_id hx i := by
    apply (e.isBC hx i).ext
    intro x
    simp only [← e.pull hx, hl.pull_id hx, LinearMap.id_apply]
  pull_comp hx hy hz f g i := by
    apply (e.isBC hz i).ext
    intro x
    simp only [LinearMap.comp_apply, ← e.pull hx, ← e.pull hy, hl.pull_comp hx hy hz]
  pull_one hx hy f := by
    rw [← e.one hy, ← e.pull hx, hl.pull_one hx hy, e.one]
  pull_cup hx hy f i j n h x y := by
    induction x using (e.isBC hy i).induction with
    | add => simp_all
    | smul a x =>
      induction y using (e.isBC hy j).induction with
      | add => simp_all
      | smul => simp [← e.cup, ← e.pull hx, hl.pull_cup hx hy]

lemma descend {A B C D : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
    [Module R A] [Module R B] [Module S C] [Module S D]
    {a : A → C} {b : B → D} (ha : IsBC σ a) (hb : IsBC σ b)
    (f : A →ₗ[R] B) (hf : Function.Bijective f) (g : C →ₗ[S] D)
    (h : ∀ x, b (f x) = g (a x)) : Function.Bijective g := by
  rw [← IsBC.iff_bijective_id]
  exact ha.of_comp g ((hb.comp ((IsBC.iff_bijective_id f).mpr hf)).congr rfl h)

variable {c : H.C1} {d : K.C1}

lemma c1Law (hc : e.WithC1 c d) (hl : H.C1Law c good) : K.C1Law d good where
  iso hx _ _ i := by rw [← hc hx, ← hc hx, hl.iso hx i]
  mul hx _ _ := by rw [← hc hx, ← hc hx, ← hc hx, hl.mul hx, map_add]
  pull hx hy f L := by rw [← hc hx, ← hc hy, ← e.pull hx, hl.pull hx hy]

lemma pbf (hc : e.WithC1 c d) (hb : H.BundleFormula c good) : K.BundleFormula d good where
  toLaw := e.law hb.toLaw
  toC1Law := e.c1Law hc hb.toC1Law
  neg hx i hi := by
    refine ⟨fun x y => sub_eq_zero.mp ?_⟩
    induction x-y using (e.isBC hx i).induction with
    | smul a z => rw [(hb.neg hx hi).allEq z 0, map_zero, smul_zero]
    | add => simp_all
  partition hx _ _ _ hu f hf j :=
    descend (e.isBC hx j) (IsBC.pi fun i => e.isBC (hu i) j)
      (LinearMap.pi fun i => H.pull (f i) j) (hb.partition hx hu f hf j)
      (LinearMap.pi fun i => K.pull (f i) j)
      fun x => funext fun i => e.pull (hu i) hx (f i) j x
  pbf {X P} hx hp π {n L} h i :=
    descend (IsBC.pi fun j : Fin n => e.isBC hx (i - 2*j.val)) (e.isBC hp i)
      _ (hb.pbf hx hp π h i) _ fun x => by
        simp [pbfMap_apply, e.cup, e.pow, hc hp, e.pull hp hx]

lemma splitting (hc : e.WithC1 c d) (hb : H.Splitting c good) : K.Splitting d good where
  toBundleFormula := e.pbf hc hb.toBundleFormula
  qp hx := hb.qp hx
  stable hx _ f := hb.stable hx f

variable {L : Coh.{w} k T}

def trans {τ : S →+* T} (e' : K.Ext L τ good) : H.Ext L (τ.comp σ) good where
  map hx i := ((e'.isBC hx i).comp (e.isBC hx i)).linearMap
  isBC hx i := (e'.isBC hx i).comp (e.isBC hx i)
  one hx := by rw [IsBC.linearMap_apply, e.one, e'.one]
  cup hx _ _ _ h x y := by rw [IsBC.linearMap_apply, e.cup, e'.cup]; rfl
  pull hx hy f i x := by rw [IsBC.linearMap_apply, e.pull hx hy, e'.pull hx hy]; rfl

@[simp] lemma trans_map_apply {τ : S →+* T} (e' : K.Ext L τ good)
    (hx : good X) (i : ℤ) (x : H.g X i) :
    (e.trans e').map hx i x = e'.map hx i (e.map hx i x) := rfl

lemma trans_withC1 {τ : S →+* T} (e' : K.Ext L τ good) {l : L.C1}
    (h : e.WithC1 c d) (h' : e'.WithC1 d l) :
    (e.trans e').WithC1 c l := fun hx _ => by rw [trans_map_apply, h, h']

variable {υ : R →+* T} (e' : H.Ext L υ good) (τ : S →+* T) (h : τ.comp σ = υ)

def liftMap (hx : good X) (i : ℤ) : K.g X i →ₛₗ[τ] L.g X i :=
  (e.isBC hx i).liftₛₗ τ (((e'.isBC hx i).congr h.symm (fun _ => rfl)).linearMap)

lemma liftMap_map (hx : good X) (i : ℤ) (x : H.g X i) :
    e.liftMap e' τ h hx i (e.map hx i x) = e'.map hx i x := by simp [liftMap]

def lift : K.Ext L τ good where
  map := e.liftMap e' τ h
  isBC hx i := (e.isBC hx i).of_comp _ ((e'.isBC hx i).congr h.symm
    (fun x => (liftMap_map ..).symm))
  one hx := by rw [← e.one hx, liftMap_map, e'.one]
  cup hx i j n hi x y := by
    induction x using (e.isBC hx i).induction with
    | add => simp_all
    | smul a x =>
      induction y using (e.isBC hx j).induction with
      | add => simp_all
      | smul => simp [← e.cup, liftMap_map, e'.cup]
  pull hx hy f i x := by
    induction x using (e.isBC hy i).induction with
    | add => simp_all
    | smul => simp [← e.pull hx, liftMap_map, e'.pull hx hy]

@[simp] lemma lift_map_map (hx : good X) (i : ℤ) (x : H.g X i) :
    (e.lift e' τ h).map hx i (e.map hx i x) = e'.map hx i x := liftMap_map _ _ _ h ..

lemma lift_withC1 {l : L.C1} (hc : e.WithC1 c d) (hc' : e'.WithC1 c l) :
    (e.lift e' τ h).WithC1 d l := fun hx _ => by rw [← hc hx, lift_map_map, hc']

end Ext

namespace Extend
open TensorProduct

def V (X : SchFT k) (e : R →+* S) (i : ℤ) :=
  letI := e.toAlgebra
  S ⊗[R] H.g X i

instance (X : SchFT k) (e : R →+* S) (i : ℤ) :
    AddCommGroup (V H X e i) :=
  by unfold V; infer_instance

instance (X : SchFT k) (e : R →+* S) (i : ℤ) :
    Module S (V H X e i) := by
  letI := e.toAlgebra
  exact (inferInstance : Module S (S ⊗[R] H.g X i))

namespace V

variable {H} {X : SchFT k} {i j n : ℤ} (e : R →+* S)

def of : H.g X i →ₛₗ[e] V H X e i :=
  letI := e.toAlgebra
  (IsBC.tensor (R) S (H.g X i)).linearMap

theorem isBC : IsBC e (of (H := H) (X := X) (i := i) e) :=
  letI := e.toAlgebra
  IsBC.tensor (R) S (H.g X i)

@[elab_as_elim]
lemma induction {e : R →+* S} {motive : V H X e i → Prop}
    (smul : ∀ a : S, ∀ x, motive (a • of e x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (x : V H X e i) : motive x :=
  (isBC e).induction motive smul add x

variable (X) in
def one : V H X e 0 := of e (H.one X)

def pair (h : i+j=n) : H.g X i →ₛₗ[e] H.g X j →ₛₗ[e] V H X e n where
  toFun x := (of e).comp (H.cup X h x)
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

variable {e}

def cup (h : i+j=n) : V H X e i →ₗ[S] V H X e j →ₗ[S] V H X e n :=
  (isBC e).lift ((isBC e).lift (pair e h).flip).flip

lemma of_cup (h : i+j=n) (x : H.g X i) (y : H.g X j) :
    of e (H.cup X h x y) = cup h (of e x) (of e y) := by
  rw [cup, IsBC.lift_apply, LinearMap.flip_apply, IsBC.lift_apply]
  rfl

@[simp] lemma one_cup (x : V H X e i) : cup (zero_add _) (one X e) x = x := by
  induction x using induction with
  | smul => simp [one, ← of_cup]
  | add _ _ ih jh => rw [map_add, ih, jh]

lemma comm (h : i+j=n) (x : V H X e i) (y : V H X e j) :
    cup h x y = ((i*j).negOnePow : ℤ) • cup (by omega) y x := by
  induction x using induction with
  | add => simp_all [smul_add]
  | smul a x =>
    induction y using induction with
    | add => simp_all [smul_add]
    | smul b y =>
      simp [← of_cup]
      rw [H.comm, map_zsmul]
      rw [smul_comm b a, smul_comm b ((i*j).negOnePow : ℤ), smul_comm a ((i*j).negOnePow : ℤ)]

@[elab_as_elim] lemma recSpan {motive : V H X e i → Prop}
    (of : ∀ x, motive (of e x))
    (smul : ∀ (a : S) (x), motive x → motive (a • x))
    (add : ∀ x y, motive x → motive y → motive (x+y))
    (x : V H X e i) : motive x := by
  induction x using induction with
  | smul => exact smul _ _ (of _)
  | add => exact add _ _ ‹_› ‹_›

lemma assoc {k' ij jk : ℤ} (h : i+j=ij) (g : j+k'=jk) (t : ij+k'=n)
    (x : V H X e i) (y : V H X e j) (z : V H X e k') :
    cup t (cup h x y) z = cup (by omega) x (cup g y z) := by
  induction x using recSpan with
  | smul _ _ ih => simp [ih]
  | add _ _ ih jh => simp [ih,jh]
  | of x =>
    induction y using recSpan with
    | smul _ _ ih => simp [ih]
    | add _ _ ih jh => simp [ih,jh]
    | of y =>
      induction z using recSpan with
      | smul _ _ ih => simp [ih]
      | add _ _ ih jh => simp [ih,jh]
      | of z => rw [← of_cup, ← of_cup, ← of_cup, ← of_cup, H.assoc X h g t]

end V
end Extend

open Extend

/-- Extend the coefficients of a cohomology. -/
def extend : Coh k S where
  g X := V H X σ
  one X := V.one X σ
  cup _ _ _ _ := V.cup
  one_cup _ _ := V.one_cup
  assoc _ _ _ _ _ _ _ := V.assoc
  comm _ _ _ _ := V.comm
  pull f i := (V.isBC σ).lift ((V.of σ).comp (H.pull f i))

def extMap (X : SchFT k) (i : ℤ) : H.g X i →ₛₗ[σ] (H.extend σ).g X i := V.of σ

lemma isBC_extMap (X : SchFT k) (i : ℤ) : IsBC σ (H.extMap σ X i) := V.isBC σ

@[simp] lemma extMap_one (X : SchFT k) :
    H.extMap σ X 0 (H.one X) = (H.extend σ).one X := rfl

lemma extMap_cup (X : SchFT k) {i j n : ℤ} (h : i+j=n) (x : H.g X i) (y : H.g X j) :
    H.extMap σ X n (H.cup X h x y) =
      (H.extend σ).cup X h (H.extMap σ X i x) (H.extMap σ X j y) := V.of_cup h x y

lemma extMap_pull {X Y : SchFT k} (f : X ⟶ Y) (i : ℤ) (x : H.g Y i) :
    H.extMap σ X i (H.pull f i x) = (H.extend σ).pull f i (H.extMap σ Y i x) :=
  ((V.isBC σ).lift_apply ((V.of σ).comp (H.pull f i)) x).symm

def extIncl : H.Ext (H.extend σ) σ good where
  map _ := H.extMap σ _
  isBC _ := H.isBC_extMap σ _
  one _ := H.extMap_one σ _
  cup _ _ _ _ := H.extMap_cup σ _
  pull _ _ := H.extMap_pull σ

@[simp] lemma extIncl_map {X : SchFT k} (hx : good X) (i : ℤ) :
    (H.extIncl σ good).map hx i = H.extMap σ X i := rfl

lemma extMap_pow (X : SchFT k) {i : ℤ} (x : H.g X i) (n : ℕ) {j : ℤ} (h : n*i=j) :
    H.extMap σ X j (H.pow X x n h) = (H.extend σ).pow X (H.extMap σ X i x) n h :=
  (H.extIncl σ fun _ => True).pow trivial x n h

def extendC1 (c : H.C1) : (H.extend σ).C1 := fun X L => H.extMap σ X 2 (c X L)

lemma extIncl_withC1 (c : H.C1) : (H.extIncl σ good).WithC1 c (H.extendC1 σ c) :=
  fun _ _ => rfl

lemma Law.extend {H : Coh.{u} k R} {good : SchFT k → Prop} (h : H.Law good) :
    (H.extend σ).Law good :=
  (H.extIncl σ good).law h

variable {H good} {c : H.C1}

lemma C1Law.extend (h : H.C1Law c good) : (H.extend σ).C1Law (H.extendC1 σ c) good :=
  (H.extIncl σ good).c1Law (H.extIncl_withC1 σ good c) h

lemma BundleFormula.extend (h : H.BundleFormula c good) : (H.extend σ).BundleFormula (H.extendC1 σ c) good :=
  (H.extIncl σ good).pbf (H.extIncl_withC1 σ good c) h

lemma Splitting.extend (h : H.Splitting c good) :
    (H.extend σ).Splitting (H.extendC1 σ c) good :=
  (H.extIncl σ good).splitting (H.extIncl_withC1 σ good c) h

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh
