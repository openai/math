module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Yoneda
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohOps
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Devissage
public import OAI.NumberTheory.Transcendence.Geo.Cx.ConeF

/-!
# Yoneda and cell operations

* `yonedaShiftIso` and `yonedaConeIso`.
* `yonedaAlong`: change indexing category.
* `yonedaCl_eq_iff`: Yoneda classes equal iff homotopic.
* `singleShiftH`, `singleShiftDesc`, `yoneda_lift`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cell

open CategoryTheory Opposite ZArrow FreeAbelianGroup

universe v u
variable {C : Type u} [Category.{v} C] {A B : Cell C} {X : Cᵒᵖ} {n : ℤ}

@[simp] lemma yoneda_val_reindex {m : ℤ} (h : m=n) (x : (A.yoneda.obj X).E m) (i) :
    ((A.yoneda.obj X).reindex h x).val i = x.val i := by subst n; rfl

/-! ### Shift -/

-- Don't index on definitionally equal component carriers
local notation "atE" => @DFunLike.coe (no_index _) _ _ _
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

section
variable (A) (s : ℤ)

def yShiftEquiv (X : Cᵒᵖ) (n : ℤ) :
    ((A.shift s).yoneda.obj X).E n ≃+ (A.yoneda.obj X).E (n+s) where
  toFun x := ⟨x.val, fun i _ => x.supp i (by rw [shift_deg]; omega)⟩
  invFun x := ⟨x.val, fun i h => x.supp i (by rw [shift_deg] at h; omega)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma val_yShiftEquiv (x : ((A.shift s).yoneda.obj X).E n) (i) :
    (A.yShiftEquiv s X n x).val i = x.val i := rfl

def yIsoOfEquiv {D : Type*} [Category* D] {P Q : D ⥤ Cx.{v}}
    (e : ∀ X n, (P.obj X).E n ≃+ (Q.obj X).E n)
    (d : ∀ X {m n} (h : m+1=n) (x : (P.obj X).E m),
      (Q.obj X).d h (e X m x) = e X n ((P.obj X).d h x))
    (naturality : ∀ {X Y} (f : X ⟶ Y) (n) (x : (P.obj X).E n),
      e Y n ((P.map f).f n x) = (Q.map f).f n (e X n x)) :
    P ≅ Q :=
  NatIso.ofComponents (fun X => Cx.isoOfEquiv (e X) (d X))
    (fun f => Cx.Hom.ext (naturality f))

def yonedaShiftIso :
    (A.shift s).yoneda ≅ Cx.shiftF A.yoneda s :=
  yIsoOfEquiv (A.yShiftEquiv s)
    (by
      intro X m n h x
      change Cx.sign s • (A.yoneda.obj X).d (by omega : m+s+1=n+s) (A.yShiftEquiv s X m x) =
        A.yShiftEquiv s X n (((A.shift s).yoneda.obj X).d h x)
      ext i
      simp [yoneda_val_d, Finset.smul_sum])
    (fun _ _ _ => rfl)

@[simp] lemma val_yonedaShiftIso_hom (x : ((A.shift s).yoneda.obj X).E n) (i) :
    (Cx.shift.val (atE (((A.yonedaShiftIso s).hom.app X).f n) x :)).val i = x.val i := rfl

@[simp] lemma val_yonedaShiftIso_inv (x : ((A.yoneda.obj X).shift s).E n) (i) :
    (atE (((A.yonedaShiftIso s).inv.app X).f n) x).val i = (Cx.shift.val x).val i := rfl

variable {A}

@[reassoc] lemma yonedaShiftIso_naturality (f : A ⟶ B) :
    yonedaMap (shiftMap f s) ≫ (B.yonedaShiftIso s).hom =
      (A.yonedaShiftIso s).hom ≫ Cx.shiftF.map (yonedaMap f) s := by
  rfl

end

/-! ### Cone -/

section
variable (f : A ⟶ B)

def yConeEquiv (X : Cᵒᵖ) (n : ℤ) :
    ((cone f).yoneda.obj X).E n ≃+ (Cx.cone ((yonedaMap f).app X)).E n where
  toFun x :=
    (⟨fun j => x.val (.inr j), fun _ h => x.supp _ h⟩,
     ⟨fun i => x.val (.inl i), fun _ _ => x.supp _ (by rw [cone_deg_inl]; omega)⟩)
  invFun x :=
    ⟨fun
        | .inl i => x.2.val i
        | .inr j => x.1.val j,
      fun
        | .inl i, h => x.2.supp i (by rw [cone_deg_inl] at h; omega)
        | .inr j, h => x.1.supp j h⟩
  left_inv _ := yoneda_ext (by rintro (_|_) <;> rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp] lemma val_fst_yConeEquiv (x : ((cone f).yoneda.obj X).E n) (j) :
    (Cx.cone.fst (yConeEquiv f X n x)).val j = x.val (.inr j) := rfl

@[simp] lemma val_snd_yConeEquiv (x : ((cone f).yoneda.obj X).E n) (i) :
    (Cx.cone.snd (yConeEquiv f X n x)).val i = x.val (.inl i) := rfl

def yonedaConeIso :
    (cone f).yoneda ≅ Cx.coneF (yonedaMap f) :=
  yIsoOfEquiv (yConeEquiv f)
    (by
      intro X m n h x
      dsimp
      ext <;> simp [yoneda_val_d, val_yonedaMap, Fintype.sum_sum_type, add_comm])
    (fun _ _ _ => rfl)

@[simp] lemma val_fst_yonedaConeIso_hom (x : ((cone f).yoneda.obj X).E n) (j) :
    (Cx.cone.fst (atE (((yonedaConeIso f).hom.app X).f n) x :)).val j =
      x.val (.inr j) := rfl

@[simp] lemma val_snd_yonedaConeIso_hom (x : ((cone f).yoneda.obj X).E n) (i) :
    (Cx.cone.snd (atE (((yonedaConeIso f).hom.app X).f n) x :)).val i =
      x.val (.inl i) := rfl

@[simp] lemma val_yonedaConeIso_inv_inl (x : (Cx.cone ((yonedaMap f).app X)).E n) (i) :
    (atE (((yonedaConeIso f).inv.app X).f n) x).val (inl₀ i) = (Cx.cone.snd x).val i := rfl

@[simp] lemma val_yonedaConeIso_inv_inr (x : (Cx.cone ((yonedaMap f).app X)).E n) (j) :
    (atE (((yonedaConeIso f).inv.app X).f n) x).val (inr₀ j) = (Cx.cone.fst x).val j := rfl

@[reassoc] lemma yonedaConeIso_ι :
    yonedaMap (inCone f) ≫ (yonedaConeIso f).hom = Cx.coneF.ι (yonedaMap f) := by
  ext
  dsimp
  ext <;> simp [val_yonedaMap]

@[reassoc] lemma yonedaConeIso_π :
    (yonedaConeIso f).hom ≫ Cx.coneF.π (yonedaMap f) =
      yonedaMap (πCone f) ≫ (A.yonedaShiftIso 1).hom := by
  ext X n x
  dsimp
  ext i
  simp [val_yonedaMap, Fintype.sum_sum_type]
  exact (comp_delta A.X (fun j => x.val (.inl j)) i).symm

@[reassoc] lemma yonedaConeIso_naturality
    {A' B' : Cell C} (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B')
    (w : a ≫ f' = f ≫ b) :
    yonedaMap (coneMap f f' a b w) ≫ (yonedaConeIso f').hom =
      (yonedaConeIso f).hom ≫ Cx.coneF.map (yonedaMap a) (yonedaMap b)
        (by rw [← yonedaMap_comp, w, yonedaMap_comp]) := by
  ext
  dsimp
  ext <;> simp [val_yonedaMap, Fintype.sum_sum_type]

end

/-! ### Changing indexing category -/

attribute [local simp] functor_comp_obj functor_op_obj_op

section
variable {D : Type*} [Category.{v} D]
variable (A) (U : C ⥤ D)

def yonedaAlong : A.yoneda ⟶ U.op ⋙ (A.map U).yoneda where
  app X := show _ ⟶ (A.map U).yoneda.obj (U.op.obj X) from
    { f n :=
        { toFun x := ⟨fun i => mapZ U (x.val i), fun i h => by simp [x.supp i h]⟩
          map_zero' := by ext; simp
          map_add' := by intros; ext; simp }
      comm _ _ := by ext; simp [yoneda_val_d, mapZ_sum] }
  naturality _ _ _ := by ext; dsimp; ext; simp

variable {A}
@[simp] lemma val_yonedaAlong (x : (A.yoneda.obj X).E n) (i) :
    (atE (((A.yonedaAlong U).app X).f n) x).val i = mapZ U (x.val i) := rfl

@[reassoc] lemma yonedaAlong_naturality (f : A ⟶ B) :
    yonedaMap f ≫ B.yonedaAlong U =
      A.yonedaAlong U ≫ Functor.whiskerLeft U.op (yonedaMap (mapMap U f)) := by
  ext; dsimp; ext; simp [val_yonedaMap, mapZ_sum]

lemma yonedaAlong_gen (i : A.ι) (n : ℤ) :
    atE (((A.yonedaAlong U).app _).f n) (A.gen i n) = (A.map U).gen i n := by
  by_cases hi : A.deg i + n = 0
  · apply yoneda_ext
    intro j
    rw [val_yonedaAlong, val_gen (A := A) i hi, val_gen (A := A.map U) i hi, mapZ_delta]
    rfl
  · rw [gen_zero (A := A) i hi, gen_zero (A := A.map U) i hi, map_zero]

variable {P : Cᵒᵖ ⥤ Cx.{v}} {Q : Dᵒᵖ ⥤ Cx.{v}}

lemma yonedaCochain_along' (g : (A.map U).yoneda ⟶ Q) :
    yonedaCochain (A.yonedaAlong U ≫ Functor.whiskerLeft U.op g) =
      (A.cohMapIso U Q).hom.f 0 (yonedaCochain g) := by
  ext; simp [val_yonedaCochain, yonedaAlong_gen]

lemma yonedaCl_along' (g : (A.map U).yoneda ⟶ Q) :
    yonedaCl (A.yonedaAlong U ≫ Functor.whiskerLeft U.op g) =
      (A.cohMapIso U Q).hom.H 0 (yonedaCl g) := by
  rw [yonedaCl_apply, yonedaCl_apply, Cx.Hom.H_cl _ (yonedaCycle g), yonedaCochain_along']

lemma yonedaCochain_along (α : P ⟶ U.op ⋙ Q)
    (f : A.yoneda ⟶ P) (g : (A.map U).yoneda ⟶ Q)
    (h : A.yonedaAlong U ≫ Functor.whiskerLeft U.op g = f ≫ α) :
    (A.cohAlong U (Cx.NatX.ofNatTrans α)).f 0 (yonedaCochain f) = yonedaCochain g := by
  refine (Cx.iso_bijective (A.cohMapIso U Q) 0).1 ?_
  rw [← yonedaCochain_along', h, yonedaCochain_comp]
  rfl

lemma yonedaCl_along (α : P ⟶ U.op ⋙ Q)
    (f : A.yoneda ⟶ P) (g : (A.map U).yoneda ⟶ Q)
    (h : A.yonedaAlong U ≫ Functor.whiskerLeft U.op g = f ≫ α) :
    (A.cohAlong U (Cx.NatX.ofNatTrans α)).H 0 (yonedaCl f) = yonedaCl g := by
  rw [yonedaCl_apply, yonedaCl_apply, Cx.Hom.H_cl _ (yonedaCycle f),
    yonedaCochain_along U α f g h]

lemma yonedaUnit_along :
    (A.cohAlong U (Cx.NatX.ofNatTrans (A.yonedaAlong U))).H 0 A.yonedaUnit =
      (A.map U).yonedaUnit :=
  yonedaCl_along U _ (𝟙 _) (𝟙 _) (by simp)

/-- Left Kan extension of the Yoneda diagram. -/
lemma bijective_yonedaAlong :
    Function.Bijective (fun g : (A.map U).yoneda ⟶ Q =>
      A.yonedaAlong U ≫ Functor.whiskerLeft U.op g) := by
  constructor
  · intro g g' h
    apply yonedaCochain_injective
    apply (Cx.iso_bijective (A.cohMapIso U Q) 0).1
    rw [← yonedaCochain_along', ← yonedaCochain_along']
    exact congrArg _ h
  · intro f
    refine ⟨yonedaLift _ ((yonedaCycle f).map (A.cohMapIso U Q).inv),
      yonedaCochain_injective ?_⟩
    dsimp only
    rw [yonedaCochain_along', yonedaCochain_yonedaLift, Cx.iso_inv_hom_apply]

end

/-! ### Yoneda classifies up to homotopy -/

variable {P Q : Cᵒᵖ ⥤ Cx.{v}}

lemma yonedaCl_pre_zero_iff (f : A ⟶ B) (g : B.yoneda ⟶ P) :
    yonedaCl (yonedaMap f ≫ g) = 0 ↔
      ∃ k, yonedaMap (inCone f) ≫ k = g := by
  constructor
  · intro h
    rw [yonedaCl_apply, Cx.cl_eq_zero (yonedaCycle _), yonedaCochain_pre] at h
    obtain ⟨y,hy⟩ := h.exists_d_eq (sub_add_cancel 0 1)
    have hz : (Cx.fiber (pull P f)).Cycle (Cx.fiber.mk (yonedaCochain g) y) :=
      (Cx.fiber.cycle_mk ..).mpr ⟨yonedaCycle g,hy.symm⟩
    refine ⟨yonedaLift _ (hz.map (cohConeIso P f).inv), yonedaCochain_injective ?_⟩
    rw [yonedaCochain_pre, yonedaCochain_yonedaLift]
    ext; simp
  · rintro ⟨k,rfl⟩
    rw [yonedaCl_pre, yonedaCl_pre]
    exact ((coneLES P f).mid 0).apply_apply_eq_zero _

lemma yonedaCl_zero_iff (g : A.yoneda ⟶ P) :
    yonedaCl g = 0 ↔ ∃ k, yonedaMap (inCone (𝟙 A)) ≫ k = g := by
  simpa using yonedaCl_pre_zero_iff (𝟙 A) g

lemma yonedaCl_zero_iff_homotopy (g : A.yoneda ⟶ P) :
    yonedaCl g = 0 ↔ Nonempty (Cx.HomotopyF g 0) := by
  rw [yonedaCl_zero_iff]
  constructor
  · rintro ⟨k,rfl⟩
    refine ⟨((Cx.coneF.homotopy (yonedaMap (𝟙 A))).post
      ((yonedaConeIso (𝟙 A)).inv ≫ k)).congr ?_ (by simp)⟩
    rw [← yonedaConeIso_ι, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
      yonedaMap_id, Category.id_comp]
  · rintro ⟨h⟩
    refine ⟨(yonedaConeIso (𝟙 A)).hom ≫ Cx.coneF.desc g (h.congr (by simp) rfl), ?_⟩
    rw [yonedaConeIso_ι_assoc, Cx.coneF.ι_desc]

lemma yonedaCl_eq_iff (f g : A.yoneda ⟶ P) :
    yonedaCl f = yonedaCl g ↔ Nonempty (Cx.HomotopyF f g) := by
  rw [← sub_eq_zero, ← map_sub, yonedaCl_zero_iff_homotopy]
  constructor
  · rintro ⟨h⟩
    exact ⟨(h.add (.ofEq (rfl : g = g))).congr (by simp) (by simp)⟩
  · rintro ⟨h⟩
    exact ⟨(h.add (.ofEq (rfl : -g = -g))).congr (by rw [sub_eq_add_neg]) (by simp)⟩

/-! ### Shifted single-cell evaluation -/

section
universe w z
variable (R : Cᵒᵖ ⥤ Cx.{w}) {S : Cᵒᵖ ⥤ Cx.{z}} (Y : C)
  {i s : ℤ} (h : s+n=i)

def singleShiftH :
    (((single Y).shift s).coh R).H i ≃+ (R.obj (op Y)).H n :=
  ((single Y).HShift R h).trans (Cx.isoHEquiv (cohSingleIso R Y) n)

lemma singleShiftH_apply (x) :
    singleShiftH R Y h x = (cohSingleIso R Y).hom.H n ((single Y).HShift R h x) := rfl

lemma singleShiftH_naturality {Y Z : C} (f : Y ⟶ Z) (x) :
    singleShiftH R Y h ((pull R (shiftMap (singleMap f) s)).H i x) =
      (R.map f.op).H n (singleShiftH R Z h x) := by
  rw [singleShiftH_apply, HShift_naturality, singleShiftH_apply]
  exact Cx.square_H_apply (by exact cohSingleIso_naturality R f) _

lemma singleShiftH_nat (α : Cx.NatX R S) (x) :
    singleShiftH S Y h ((((single Y).shift s).cohNat α).H i x) =
      (α.app (op Y)).H n (singleShiftH R Y h x) := by
  rw [singleShiftH_apply, HShift_nat]
  exact Cx.square_H_apply (cohSingleIso_nat R α Y) _

lemma singleShiftH_trans {S : Cᵒᵖ ⥤ Cx.{w}} (α : R ⟶ S) (x) :
    singleShiftH S Y h ((((single Y).shift s).cohTrans α).H i x) =
      (α.app (op Y)).H n (singleShiftH R Y h x) :=
  singleShiftH_nat R Y h (Cx.NatX.ofNatTrans α) x

lemma singleShiftH_cl {x} (hx : (((single Y).shift s).coh R).Cycle (i := i) x) :
    singleShiftH R Y h ((((single Y).shift s).coh R).cl x) =
      (R.obj (op Y)).cl (x.val () n) := by
  rw [singleShiftH_apply, HShift_cl R h hx, Cx.Hom.H_cl, cohSingleIso_hom_apply, eShift_val]
  exact (eShift_cycle R h x).mpr hx

lemma cycle_app_gen (g : ((single Y).shift s).yoneda ⟶ P) (n : ℤ) :
    (P.obj (op Y)).Cycle ((g.app _).f n (((single Y).shift s).gen () n)) := by
  rw [Cx.cycle_iff (show n+1=n+1 from rfl)]
  refine (d_app_gen g () rfl).trans ?_
  simp

lemma singleShiftH_yonedaCl (h : s+n=0) (g : ((single Y).shift s).yoneda ⟶ P) :
    singleShiftH P Y h (yonedaCl g) =
      ySign n • (P.obj (op Y)).cl ((g.app _).f n (((single Y).shift s).gen () n)) := by
  rw [yonedaCl_apply, singleShiftH_cl _ _ h (yonedaCycle g), val_yonedaCochain]
  exact Cx.cl_zsmul _ (cycle_app_gen Y g n)

end

section
variable (Y : C) {s : ℤ}

lemma singleShift_hom_ext (h : s+n=0)
    {f g : ((single Y).shift s).yoneda ⟶ P}
    (he : (f.app _).f n (((single Y).shift s).gen () n) =
      (g.app _).f n (((single Y).shift s).gen () n)) :
    f = g := by
  apply yoneda_hom_ext
  rintro ⟨⟩ m hm
  simp only [shift_deg, single_deg] at hm
  obtain rfl : m = n := by omega
  exact he

def singleShiftDesc (h : s+n=0) (x : (P.obj (op Y)).E n) (hx : (P.obj (op Y)).Cycle x) :
    ((single Y).shift s).yoneda ⟶ P :=
  yonedaDesc (fun _ m => if e : n = m then (P.obj _).reindex e x else 0) (by
    intro a m l hm hml
    simp only [shift_deg, single_deg] at hm
    obtain rfl : m = n := by omega
    simp [hx.d_zero hml])

lemma singleShiftDesc_gen (h : s+n=0) (x : (P.obj (op Y)).E n) (hx) :
    ((singleShiftDesc Y h x hx).app _).f n (((single Y).shift s).gen () n) = x := by
  unfold singleShiftDesc
  rw (transparency := .instances) [yonedaDesc_gen (A := (single Y).shift s) (n := n) _ _ () (by simp [h])]
  simp

lemma app_singleShift (f : ((single Y).shift s).yoneda ⟶ P)
    (z : (((single Y).shift s).yoneda.obj X).E n) :
    (f.app X).f n z =
      (act P (z.val ())).f n ((f.app _).f n (((single Y).shift s).gen () n)) := by
  rw [yoneda_eval]
  simp

lemma singleShiftDesc_app (h : s+n=0) (x : (P.obj (op Y)).E n) (hx)
    (z : (((single Y).shift s).yoneda.obj X).E n) :
    ((singleShiftDesc Y h x hx).app X).f n z = (act P (z.val ())).f n x := by
  rw [app_singleShift, singleShiftDesc_gen]

end

/-! ### Strict lifting -/

lemma yoneda_lift_disks (f : P ⟶ Q)
    (h : Function.Surjective ((A.cohTrans f).H 0))
    (t : ∀ i, Function.Surjective ((f.app (op (A.X i))).f (-1 - A.deg i)))
    (g : A.yoneda ⟶ Q) : ∃ g', g' ≫ f = g := by
  have p : (-1:ℤ)+1 = 0 := rfl
  obtain ⟨x,hx,h'⟩ := (Cx.Hom.H_surj_iff ..).mp h (yonedaCochain g) (yonedaCycle g)
  obtain ⟨y,hy⟩ := h'.exists_d_eq p
  have surj : Function.Surjective ((A.cohTrans f).f (-1)) :=
    A.surj_cohNat (Cx.NatX.ofNatTrans f) t
  obtain ⟨z,rfl⟩ := surj y
  refine ⟨yonedaLift _ (hx.sub (Cx.cycle_d p z)), yonedaCochain_injective ?_⟩
  rw [yonedaCochain_comp, yonedaCochain_yonedaLift, map_sub, ← Cx.Hom.comm, hy,
    sub_sub_cancel]

lemma yoneda_lift (f : P ⟶ Q)
    (h : ∀ i, (f.app (op (A.X i))).Qiso)
    (t : ∀ i, Function.Surjective ((f.app (op (A.X i))).f (-1 - A.deg i)))
    (g : A.yoneda ⟶ Q) : ∃ g', g' ≫ f = g :=
  yoneda_lift_disks f (A.qiso_cohTrans h 0).2 t g

end OAI.NumberTheory.Transcendence.Cell
