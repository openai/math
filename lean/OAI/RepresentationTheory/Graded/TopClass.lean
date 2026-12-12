import OAI.CategoryTheory.BigradedDG.Morita.Kunneth
import OAI.RepresentationTheory.Graded.ChargeTruncation

/-!
Top cohomology classes of truncated complexes and their compatibility with the Künneth isomorphism.
-/

namespace OAI.RepresentationTheory.Graded.ChargeTruncation

noncomputable section

set_option genInjectivity false

open OAI.Algebra.BigradedComplex Algebraic
open scoped TensorProduct Classical

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {G : Type} [Group G] {S : DilationGroup G} {α : RationalRep S.O U}
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {d e : ℤ} {i : Degree}

/-! ## Relative quotient -/

abbrev cok (C : Complex ℂ U) (h : d ≤ e) :=
  (↥(truncation C e)) ⧸ (up C h).range

abbrev cokCx (C : Complex ℂ U) (h : d ≤ e) : Complex ℂ (cok C h) :=
  (up_chainCompatible C h).range.quot

abbrev quotientMap (C : Complex ℂ U) (h : d ≤ e) : truncation C e →ₗ[ℂ] cok C h :=
  (up C h).range.mkQ

theorem shortExactComplex (C : Complex ℂ U) (h : d ≤ e) :
    ShortExactComplex (cx C d) (cx C e) (cokCx C h) (up C h) (quotientMap C h) :=
  ShortExactComplex.quot (up_chainCompatible C h) (up_injective C h)

theorem quotientMap_zero (C : Complex ℂ U) (h : d ≤ e) (x : truncation C e) :
    quotientMap C h x = 0 ↔ x.val ∈ truncation C d :=
  ⟨fun z => by
      obtain ⟨v, rfl⟩ := (shortExactComplex C h).lift z
      exact v.property,
    fun hx => (shortExactComplex C h).zero ⟨x.val, hx⟩⟩

theorem cok_boundedBelow (C : Complex ℂ U) (h : d ≤ e) : BoundedBelow (cokCx C h) d := by
  intro i x hx ne
  by_contra! lt
  obtain ⟨x, g, rfl⟩ := (shortExactComplex C h).right.grade.lift ((shortExactComplex C h).surj x) hx
  exact ne ((quotientMap_zero C h x).mpr (low ((into C e).grade g) lt))

def cokAct (h : S.CompatibleAction C α) (l : d ≤ e) : RationalRep S.O (cok C l) :=
  (act h e).quot _ (up_maps h l).range

theorem quotientMap_maps (h : S.CompatibleAction C α) (l : d ≤ e) :
    (act h e).Intertwines (cokAct h l) (quotientMap C l) :=
  (act h e).maps_quot _ _

theorem cokCompatibleAction (h : S.CompatibleAction C α) (l : d ≤ e) :
    S.CompatibleAction (cokCx C l) (cokAct h l) :=
  (compatibleAction h e).quot _ _

def cokTopClass (C : Complex ℂ U) (l : d < e) :
    cok C l.le →ₗ[ℂ] cohomologyLayer C e :=
  (up C l.le).range.liftQ (topClass C e) (by
    rintro _ ⟨x, rfl⟩; exact topClass_up C l x)

theorem cokTopClass_quotientMap (C : Complex ℂ U) (l : d < e) (x : truncation C e) :
    cokTopClass C l (quotientMap C l.le x) = topClass C e x := rfl

theorem cokTopClass_chainCompatible (C : Complex ℂ U) (l : d < e) :
    ChainCompatible (cokCx C l.le) (cohomologyLayerCx C e) (cokTopClass C l) :=
  (shortExactComplex C l.le).right.cancel_right (shortExactComplex C l.le).surj
    (topClass_chainCompatible C e)

theorem cokTopClass_maps (h : S.CompatibleAction C α) (l : d < e) :
    (cokAct h l.le).Intertwines (cohomologyLayerAct h e) (cokTopClass C l) := by
  intro g x
  obtain ⟨x, rfl⟩ := (shortExactComplex C l.le).surj x
  rw [← quotientMap_maps h l.le g x, cokTopClass_quotientMap, cokTopClass_quotientMap,
      topClass_maps h e g x]

theorem cokTopClass_quasiIso (C : Complex ℂ U) (l : d < e) (s : e = d + 1) :
    QuasiIso (cokCx C l.le) (cohomologyLayerCx C e) (cokTopClass C l) := by
  let h := cokTopClass_chainCompatible C l
  let q := shortExactComplex C l.le
  refine QuasiIso.of_co h ⟨h.graded_co.injective ?_, ?_⟩
  · intro i a ha k
    obtain ⟨x, hx, z, rfl⟩ := rep_degree ha
    by_cases eq : x = 0
    · subst x; exact classOf_zero _
    have hi := cok_boundedBelow C l.le hx eq
    obtain ⟨x, g, rfl⟩ := q.right.grade.lift (q.surj x) hx
    have ne : x ≠ 0 := fun ez => eq (by rw [ez, map_zero])
    have lo := within C e g ne
    have vz : C.d x.val ∈ truncation C d :=
      (quotientMap_zero C l.le _).mp ((q.right.d x).trans z)
    have g' := (into C e).grade g
    have zz : C.d x.val = 0 := by
      by_contra b
      have le : totalDegree (i+step) ≤ d := region_witness (C.d_mem g') b vz.1
      rw [totalDegree_add, show totalDegree step = 1 from rfl] at le
      omega
    have ie : totalDegree i = e := by
      by_contra b
      exact eq ((quotientMap_zero _ _ _).mpr (closed g' (by omega) zz))
    rw [h.co_classOf, classOf_eq_zero] at k
    obtain ⟨_, y⟩ := k
    have b : classOf C x.val zz = 0 :=
      (topClass_here g ie).symm.trans (congrArg Subtype.val y.symm)
    have z' : (cx C e).d x = 0 := Subtype.ext zz
    have c : classOf (cx C e) x z' = 0 := co_injective C e (by rw [map_zero, ChainCompatible.co_classOf]; exact b)
    exact (q.right.co_classOf z').symm.trans (by rw [c, map_zero])
  · intro a
    obtain ⟨x, z, rfl⟩ := rep a
    obtain ⟨y, dy, rfl⟩ := topClass_lift C e x
    exact ⟨classOf _ (quotientMap C l.le y) (by rw [← q.right.d, dy, map_zero]), rfl⟩

/-! ## Tensor bound -/

open Module

theorem prodR_d (C : Complex ℂ U) (D : Complex ℂ V)
    (l : Dual ℂ V) (t : U ⊗[ℂ] V) :
    C.d (contractRight l t) =
      contractRight l ((tensorCx C D).d t) -
      flipSign C.toGrading (contractRight (l ∘ₗ D.d) t) := by
  induction t with
  | add => simp only [map_add, *]; abel
  | tmul => simp [tensor_d]

theorem prodL_d (C : Complex ℂ U) (D : Complex ℂ V)
    (l : Dual ℂ U) (t : U ⊗[ℂ] V) :
    D.d (contractLeft l t) =
      contractLeft (l ∘ₗ flipSign C.toGrading) ((tensorCx C D).d t) -
      contractLeft (l ∘ₗ flipSign C.toGrading ∘ₗ C.d) t := by
  induction t with
  | add => simp only [map_add, *]; abel
  | tmul => simp [tensor_d]

theorem prodR_below (h : BoundedBelow D e) {t : U ⊗[ℂ] V}
    (ht : t ∈ below (tensorCx C D).toGrading d) (l : Dual ℂ V) :
    contractRight l t ∈ below C.toGrading (d-e) := by
  refine on_region ht (by simp) (fun _ _ a b => by
    rw [map_add]; exact Submodule.add_mem _ a b) ?_
  intro i hi x hx
  rw [tensorCx_levels] at hx
  refine on_tmul hx (by simp) (fun _ _ a b => by
    rw [map_add]; exact Submodule.add_mem _ a b) ?_
  rintro j k rfl v hv w hw
  by_cases z : w = 0
  · simp [z]
  have := h hw z
  rw [totalDegree_add] at hi
  rw [prodR_tmul]
  exact Submodule.smul_mem _ _ (region_on hv (by omega))

theorem prodL_below (h : BoundedBelow C e) {t : U ⊗[ℂ] V}
    (ht : t ∈ below (tensorCx C D).toGrading d) (l : Dual ℂ U) :
    contractLeft l t ∈ below D.toGrading (d-e) := by
  refine on_region ht (by simp) (fun _ _ a b => by
    rw [map_add]; exact Submodule.add_mem _ a b) ?_
  intro i hi x hx
  rw [tensorCx_levels] at hx
  refine on_tmul hx (by simp) (fun _ _ a b => by
    rw [map_add]; exact Submodule.add_mem _ a b) ?_
  rintro j k rfl v hv w hw
  by_cases z : v = 0
  · simp [z]
  have := h hv z
  rw [totalDegree_add] at hi
  rw [contractLeft_tmul]
  exact Submodule.smul_mem _ _ (region_on hw (by omega))

theorem prodR_truncation (h : BoundedBelow D e) {t : U ⊗[ℂ] V}
    (ht : t ∈ truncation (tensorCx C D) d) (l : Dual ℂ V) :
    contractRight l t ∈ truncation C (d-e) := by
  refine ⟨prodR_below h ht.1 l, Submodule.mem_comap.mpr ?_⟩
  rw [prodR_d C D]
  exact Submodule.sub_mem _ (prodR_below h ht.2 _)
    (region_gr _ _ _ (prodR_below h ht.1 _))

theorem prodL_truncation (h : BoundedBelow C e) {t : U ⊗[ℂ] V}
    (ht : t ∈ truncation (tensorCx C D) d) (l : Dual ℂ U) :
    contractLeft l t ∈ truncation D (d-e) := by
  refine ⟨prodL_below h ht.1 l, Submodule.mem_comap.mpr ?_⟩
  rw [prodL_d C D]
  exact Submodule.sub_mem _ (prodL_below h ht.2 _) (prodL_below h ht.1 _)

theorem left_range (h : BoundedBelow D 0) {t : U ⊗[ℂ] V}
    (ht : t ∈ truncation (tensorCx C D) d) :
    t ∈ (TensorProduct.map (truncation C d).subtype
      (LinearMap.id : V →ₗ[ℂ] V)).range :=
  (tensor_range _ _ _).mpr ⟨fun l => by
      rw [Submodule.range_subtype]
      simpa only [sub_zero] using prodR_truncation h ht l,
    fun _ => ⟨_, rfl⟩⟩

theorem right_range (h : BoundedBelow C 0) {t : U ⊗[ℂ] V}
    (ht : t ∈ truncation (tensorCx C D) d) :
    t ∈ (TensorProduct.map (LinearMap.id : U →ₗ[ℂ] U)
      (truncation D d).subtype).range :=
  (tensor_range _ _ _).mpr ⟨fun _ => ⟨_, rfl⟩,
    fun l => by
      rw [Submodule.range_subtype]
      simpa only [sub_zero] using prodL_truncation h ht l⟩

open OAI.CategoryTheory.BigradedDG

def kunneth (C : Complex ℂ U) (D : Complex ℂ V) :
    Cohomology C ⊗[ℂ] Cohomology D ≃ₗ[ℂ] Cohomology (tensorCx C D) :=
  LinearEquiv.ofBijective (Morita.Kunneth.tensorComparison (Cochain.bundle C)
      (Cochain.bundle D)).map
    Morita.Kunneth.tensorComparison_bijective

abbrev kunnethInv (C : Complex ℂ U) (D : Complex ℂ V) :=
  (kunneth C D).symm.toLinearMap

theorem kunneth_classOf (x : U) (hx : C.d x = 0) (y : V) (hy : D.d y = 0) :
    kunneth C D (classOf C x hx ⊗ₜ[ℂ] classOf D y hy) =
      classOf (tensorCx C D) (x ⊗ₜ[ℂ] y) ((pair_tmul C D).cycle hx hy) := rfl

theorem kunneth_chainCompatible (C : Complex ℂ U) (D : Complex ℂ V) :
    ChainCompatible (tensorCx (cohomologyComplex C) (cohomologyComplex D))
      (cohomologyComplex (tensorCx C D)) (kunneth C D).toLinearMap :=
  chainCompatible_map (Morita.Kunneth.tensorComparison (Cochain.bundle C) (Cochain.bundle D))

theorem kunnethInv_chainCompatible (C : Complex ℂ U) (D : Complex ℂ V) :
    ChainCompatible (cohomologyComplex (tensorCx C D)) (tensorCx (cohomologyComplex C)
        (cohomologyComplex D)) (kunnethInv C D) :=
  (kunneth_chainCompatible C D).symm

variable {Z : Type} [AddCommGroup Z] [Module ℂ Z] {F : Complex ℂ Z}

theorem kunneth_natural {f : U →ₗ[ℂ] W} {g : V →ₗ[ℂ] Z}
    (h : ChainCompatible C E f) (k : ChainCompatible D F g) (t : Cohomology C ⊗[ℂ] Cohomology D) :
    (h.tensor k).co (kunneth C D t) =
      kunneth E F (TensorProduct.map h.co k.co t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul a b =>
    obtain ⟨x, hx, rfl⟩ := rep a
    obtain ⟨y, hy, rfl⟩ := rep b
    erw [kunneth_classOf]

theorem kunnethInv_natural {f : U →ₗ[ℂ] W} {g : V →ₗ[ℂ] Z}
    (h : ChainCompatible C E f) (k : ChainCompatible D F g) (t : Cohomology (tensorCx C D)) :
    kunnethInv E F ((h.tensor k).co t) =
      TensorProduct.map h.co k.co (kunnethInv C D t) := by
  obtain ⟨t, rfl⟩ := (kunneth C D).surjective t
  rw [kunneth_natural h k]
  simp only [kunnethInv, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]

/-! ## Leading terms -/

structure AgreesAtTop (C : Complex ℂ U) (d : ℤ)
    (f : U →ₗ[ℂ] W) (p : Cohomology C →ₗ[ℂ] W) : Prop where
  low {i x} : x ∈ C.component i → totalDegree i < d → f x = 0
  on_top_cycle {i x} : x ∈ C.component i → totalDegree i = d → (z : C.d x = 0) → f x = p (classOf C x z)

namespace AgreesAtTop

variable {f : U →ₗ[ℂ] W} {p : Cohomology C →ₗ[ℂ] W}
  {g : V →ₗ[ℂ] Z} {q : Cohomology D →ₗ[ℂ] Z}

theorem pre (h : AgreesAtTop C d f p) {a : V →ₗ[ℂ] U} (j : ChainCompatible D C a) :
    AgreesAtTop D d (f ∘ₗ a) (p ∘ₗ j.co) where
  low hx hi := h.low (j.grade hx) hi
  on_top_cycle hx hi z := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ChainCompatible.co_classOf]
    exact h.on_top_cycle (j.grade hx) hi _

theorem post (h : AgreesAtTop C d f p) (l : W →ₗ[ℂ] Z) :
    AgreesAtTop C d (l ∘ₗ f) (l ∘ₗ p) where
  low hx hi := by rw [LinearMap.comp_apply,h.low hx hi,map_zero]
  on_top_cycle hx hi z := congrArg l (h.on_top_cycle hx hi z)

theorem ext_truncation {a b : truncation C d →ₗ[ℂ] W} {u v : Cohomology (cx C d) →ₗ[ℂ] W}
    (h : AgreesAtTop (cx C d) d a u) (k : AgreesAtTop (cx C d) d b v)
    (hco : ∀ x, u x = v x) (x : truncation C d) :
    a x = b x := by
  induction x using (within C d).induction with
  | zero => simp
  | add => simp only [map_add, *]
  | term i hi x hx =>
    rcases hi.lt_or_eq with hi|hi
    · rw [h.low hx hi, k.low hx hi]
    · have z : (cx C d).d x = 0 :=
        Subtype.ext (cycle x.property ((into C d).grade hx) hi)
      rw [h.on_top_cycle hx hi z, k.on_top_cycle hx hi z, hco]

theorem of_topClass (C : Complex ℂ U) (d : ℤ) :
    AgreesAtTop (cx C d) d ((cohomologyLayer C d).subtype ∘ₗ topClass C d) (into C d).co where
  low hx hi := by rw [LinearMap.comp_apply, topClass_other hx hi.ne, map_zero]
  on_top_cycle hx hi _ := topClass_here hx hi

theorem of_boundedBelow (fl : BoundedBelow C d)
    {a : V →ₗ[ℂ] U} (j : ChainCompatible D C a) (s : Function.Surjective j.co)
    (agree : ∀ y (z : D.d y = 0), f (a y) = p (j.co (classOf D y z))) :
    AgreesAtTop C d f p where
  low {i x} hx hi := by
    have : x = 0 := Classical.byContradiction fun ne => hi.not_ge (fl hx ne)
    rw [this, map_zero]
  on_top_cycle {i x} hx hi z := by
    obtain ⟨v, hv, e⟩ := j.graded_co.lift (s _) (classOf_degree z hx)
    obtain ⟨y, hy, w, rfl⟩ := rep_degree hv
    rw [← e, ← agree y w]
    rw [ChainCompatible.co_classOf] at e
    obtain ⟨b, db⟩ := (classOf_eq _ _).mp e
    have lo : totalDegree (i-step) < d := by
      have := totalDegree_add (i-step) step
      rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this
      omega
    have zero : C.proj (i-step) b = 0 :=
      Classical.byContradiction fun ne => lo.not_ge (fl ⟨_, rfl⟩ ne)
    have eq : a y - x = 0 := by
      rw [← C.mem_component.mp ((C.component i).sub_mem (j.grade hy) hx),
        ← db, ← sub_add_cancel i step, ← d_proj, zero, map_zero]
    rw [sub_eq_zero.mp eq]

theorem boundary (h : AgreesAtTop C d f p) {x : U}
    (hx : x ∈ C.component i) (hi : totalDegree i < d) : f (C.d x) = 0 := by
  have le : totalDegree (i+step) ≤ d := by
    rw [totalDegree_add, show totalDegree step = 1 from rfl]; omega
  rcases le.lt_or_eq with t|t
  · exact h.low (C.d_mem hx) t
  rw [h.on_top_cycle (C.d_mem hx) t (C.d_sq x), (classOf_eq_zero _).mpr ⟨x, rfl⟩, map_zero]

private theorem tensor_boundary (h : AgreesAtTop C d f p) (k : AgreesAtTop D e g q)
    {x : U ⊗[ℂ] V} (hx : x ∈ (tensorCx C D).component i) (hi : totalDegree i < d + e) :
    TensorProduct.map f g ((tensorCx C D).d x) = 0 := by
  change x ∈ (tensorL _ _).component i at hx
  refine on_tmul hx (by simp) (fun _ _ u v => by rw [map_add, map_add, u, v, add_zero]) ?_
  rintro j k' rfl x hx y hy
  rw [tensor_d, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
  rw [totalDegree_add] at hi
  rcases show totalDegree j < d ∨ totalDegree k' < e by omega with l|l
  · rw [h.boundary hx l, h.low (scale_graded _ _ hx) l]
    simp
  · rw [k.boundary hy l, k.low hy l]
    simp

theorem tensor (h : AgreesAtTop C d f p) (k : AgreesAtTop D e g q)
    (u : SupportedIn (cohomologyGrading C) (fun i => totalDegree i ≤ d))
    (v : SupportedIn (cohomologyGrading D) (fun i => totalDegree i ≤ e)) :
    AgreesAtTop (tensorCx C D) (d+e) (TensorProduct.map f g)
      (TensorProduct.map p q ∘ₗ kunnethInv C D) where
  low {i x} hx hi := by
    change x ∈ (tensorL _ _).component i at hx
    refine on_tmul hx (by simp) (fun _ _ a b => by rw [map_add, a, b, add_zero]) ?_
    rintro j k' rfl x hx y hy
    rw [totalDegree_add] at hi
    rw [TensorProduct.map_tmul]
    rcases show totalDegree j < d ∨ totalDegree k' < e by omega with l|l
    · rw [h.low hx l]; simp
    · rw [k.low hy l]; simp
  on_top_cycle {i t} ht hi z := by
    -- Choose tensor cycle representatives on the Künneth edge.
    let P (s : Cohomology C ⊗[ℂ] Cohomology D) :=
      ∃ x ∈ (tensorCx C D).component i, ∃ cx : (tensorCx C D).d x = 0,
        classOf (tensorCx C D) x cx = kunneth C D s ∧
        TensorProduct.map f g x = TensorProduct.map p q s
    have pn : P 0 := ⟨0, Submodule.zero_mem _, map_zero _, by simp⟩
    have lift (s) (hs : s ∈ (tensorL (cohomologyGrading C) (cohomologyGrading D)).component i) :
        P s := by
      refine on_tmul hs pn ?_ ?_
      · rintro a b ⟨x, gx, cx, ex, vx⟩ ⟨y, gy, cy, ey, vy⟩
        exact ⟨x+y, Submodule.add_mem _ gx gy,
          by rw [map_add,cx,cy,add_zero],
          by rw [classOf_add cx cy,ex,ey,map_add],
          by rw [map_add,vx,vy,map_add]⟩
      rintro j k' rfl a ga b gb
      by_cases na : a = 0
      · simpa [na] using pn
      by_cases nb : b = 0
      · simpa [nb] using pn
      rw [totalDegree_add] at hi
      obtain ⟨ha, hb⟩ : totalDegree j = d ∧ totalDegree k' = e := by
        have := u ga na; have := v gb nb
        omega
      obtain ⟨x, hx, cx, rfl⟩ := rep_degree ga
      obtain ⟨y, hy, cy, rfl⟩ := rep_degree gb
      exact ⟨x ⊗ₜ[ℂ] y, degree_tmul hx hy, (pair_tmul C D).cycle cx cy, rfl, by
        rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
          h.on_top_cycle hx ha cx, k.on_top_cycle hy hb cy]⟩

    obtain ⟨x, gx, cx, ex, vx⟩ :=
      lift _ ((kunnethInv_chainCompatible C D).grade (classOf_degree z ht))
    have be := ex.trans ((kunneth C D).apply_symm_apply _)

    -- The difference with the chosen representative is a boundary from strictly lower degree.
    obtain ⟨b, db⟩ := (classOf_eq _ _).mp be
    rw [LinearMap.comp_apply, ←vx]
    have de : (tensorCx C D).d ((tensorCx C D).proj (i-step) b) = x-t := by
      rw [d_proj, db, sub_add_cancel]
      exact (tensorCx C D).mem_component.mp (Submodule.sub_mem _ gx ht)
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← de]
    exact tensor_boundary h k ⟨_, rfl⟩ (by
      have := totalDegree_add (i-step) step
      rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this
      omega)

end AgreesAtTop

end

end OAI.RepresentationTheory.Graded.ChargeTruncation
