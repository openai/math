import OAI.CategoryTheory.BigradedDG.SquareZero.Extensions
import OAI.CategoryTheory.GroupoidCoefficients.SquareZeroFactors
import OAI.Geometry.ExoticSphere.Jet.BottomCycles
import OAI.RepresentationTheory.Graded.MatrixShapiro
import OAI.RepresentationTheory.Graded.TopClass

/-!
Exact sequences of equivariant matrix complexes and a depth bound for acyclicity of the comparison
cone.
-/

namespace OAI.RepresentationTheory.Graded.ConeAcyclicity

noncomputable section

open OAI.Algebra.BigradedComplex Algebraic OAI.CategoryTheory.BigradedDG
open Function
open scoped Classical TensorProduct

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}
  {f : U →ₗ[ℂ] V} {g : V →ₗ[ℂ] W}

/-! ## Acyclic kernels -/

abbrev Acyclic (C : Complex ℂ U) : Prop := Subsingleton (Cohomology C)

theorem acyclic (h : ∀ x : U, C.d x = 0 → ∃ y, C.d y = x) : Acyclic C := by
  constructor; intro a b
  rw [← sub_eq_zero]
  obtain ⟨x, z, e⟩ := rep (a-b)
  rw [← e, classOf_eq_zero]
  exact h _ z

theorem boundary (h : Acyclic C) (x : U) (z : C.d x = 0) : ∃ y, C.d y = x :=
  (classOf_eq_zero z).mp (h.elim _ _)

theorem shortExactComplex_right (r : ShortExactComplex C D E f g) : QuasiIso D E g ↔ Acyclic C := by
  constructor
  · intro t
    apply acyclic
    intro x z
    obtain ⟨a, b, qa, qb⟩ := t.fill (x := f x) (y := 0)
      (by rw [← r.left.d, z, map_zero]) (by rw [r.zero, map_zero])
    obtain ⟨y, rfl⟩ := r.surj b
    obtain ⟨u, e⟩ := r.lift (y := a + D.d y)
      (by rw [map_add, r.right.d]; exact qb)
    exact ⟨u, r.inj (by rw [r.left.d, e, map_add, D.d_sq, add_zero, qa])⟩
  · intro t
    apply QuasiIso.of_coneExact r.right
    intro i y z _ _ dy eq
    obtain ⟨v, rfl⟩ := r.surj z
    obtain ⟨x, e⟩ := r.lift (y := y-D.d v)
      (by rw [map_sub, r.right.d, eq, sub_self])
    obtain ⟨u, hu⟩ := boundary t x (r.inj (by
      rw [r.left.d, e, map_sub, D.d_sq, dy, sub_zero, map_zero]))

    exact ⟨f u + v, 0,
      by rw [map_add,← r.left.d,hu,e,sub_add_cancel],
      by rw [map_zero,add_zero,map_add,r.zero,zero_add]⟩

theorem acyclic_post (t : QuasiIso C D f) (h : Acyclic C) : Acyclic D := by
  constructor; intro a b
  obtain ⟨x, rfl⟩ := t.bij_co.2 a
  obtain ⟨y, rfl⟩ := t.bij_co.2 b
  rw [h.elim x y]

theorem acyclic_tensor (C : Complex ℂ U) (h : Acyclic D) :
    Acyclic (tensorCx C D) := by
  constructor; intro a b
  obtain ⟨x, e⟩ := (ChargeTruncation.kunneth C D).surjective (a-b)
  rw [← sub_eq_zero, ← e]
  clear e
  induction x with
  | add => simp only [map_add, *, add_zero]
  | tmul v w => rw [h.elim w 0,TensorProduct.tmul_zero,map_zero]

/-- Cohomological dimension shift. -/
theorem depth_drop {n : ℤ} (r : ShortExactComplex C D E f g) (mid : Acyclic D)
    (smaller : Morita.VanishesBelow (Cochain.bundle E) n) :
    Morita.VanishesBelow (Cochain.bundle C) (n+1) := by
  intro i lo a ha
  obtain ⟨x, hx, z, rfl⟩ := rep_degree ha
  obtain ⟨y, ey⟩ := boundary mid (f x) (by rw [← r.left.d, z, map_zero])
  let p := D.proj (i-step) y
  have hp : D.d p = f x := by
    rw [d_proj, sub_add_cancel, ey, D.mem_component.mp (r.left.grade hx)]

  have zg : E.d (g p) = 0 := by rw [← r.right.d,hp,r.zero]
  have low : totalDegree (i-step) < n := by
    have := add_delta (i-step) step
    rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this; omega
  obtain ⟨v, hv⟩ := (classOf_eq_zero zg).mp
    (smaller low (classOf_degree zg (r.right.grade ⟨y, rfl⟩)))
  obtain ⟨b, rfl⟩ := r.surj v
  obtain ⟨u, hu⟩ := r.lift (y := p-D.d b)
    (by rw [map_sub, r.right.d, hv, sub_self])
  exact (classOf_eq_zero z).mpr ⟨u, r.inj (by rw [r.left.d, hu, map_sub, D.d_sq, hp, sub_zero])⟩

theorem depth_boundedBelow {n : ℤ} (low : BoundedBelow C n) :
    Morita.VanishesBelow (Cochain.bundle C) n := by
  intro i l a ha
  obtain ⟨x, hx, z, rfl⟩ := rep_degree ha
  have e : x = 0 := Classical.byContradiction fun ne => l.not_ge (low hx ne)
  subst x; exact classOf_zero C

theorem acyclic_all {n : ℤ} (dp : ∀ s : ℕ, Morita.VanishesBelow (Cochain.bundle C) (n+s)) :
    Acyclic C := by
  constructor; intro a b
  rw [← sub_eq_zero]
  generalize a-b = c
  induction c using (cohomologyGrading C).induction with
  | A => simp [*]
  | H i x hx => exact dp (totalDegree i+1-n).toNat (by omega) hx

variable {G N P : Type} [Group G] [Group N] [Group P]
    {O : CoordinateRing G} {R : DilationGroup N} {S : DilationGroup P}

attribute [local instance] SemidirectProduct.Map.cofree_add SemidirectProduct.Map.cofree_module

open DilationGroup in
theorem twist_acyclic (pos : R.Positive) {n : ℤ} {α : RationalRep R.O U}
    (h : R.CompatibleAction C α) (low : BoundedBelow C n) (z : Acyclic C) :
    Acyclic ((R.twistingCochain_tau True).cx h) := by
  apply acyclic_all (n := n)
  intro s
  induction s generalizing U with
  | zero => simpa only [Nat.cast_zero, add_zero] using
      depth_boundedBelow (twistingCochain_boundedBelow pos True h low)
  | succ s ih =>

    have l := h.cofreeLift_chainCompatible (ChainCompatible.id C)
    have c := ShortExactComplex.quot l cofreeLift_id_injective
    have mf := R.cofreeLift_maps α LinearMap.id
    have mg := (R.cofreeAct U).maps_quot _ mf.range
    have hc := (R.cofree_compatible C).quot l.range mf.range
    rw [Nat.cast_succ, ← add_assoc]
    apply depth_drop
      ⟨c.toShortExact.lTensor _,
        (R.twistingCochain_tau True).chainCompatible_coeff h (R.cofree_compatible C) c.left mf,
        (R.twistingCochain_tau True).chainCompatible_coeff (R.cofree_compatible C) hc c.right mg⟩
    · exact acyclic_post (R.quasiIso_cofreeForms True (R.deRhamAlgebra_quasiIso pos) C) z
    · exact ih hc ((R.cofreeComplex_boundedBelow low).image c.right.grade c.surj)
        (acyclic_post ((shortExactComplex_right c).mpr z) (acyclic_tensor _ z))

/-! ## `MatrixModule` cells -/
section opal
variable {α : RationalRep O U} {ρ : RationalRep O V} {σ : RationalRep O W}
    (red : Reductive O) (X Y : MatrixModule O)

include red

theorem lift_matrixModule (m : α.Intertwines ρ f) (b : X.hom Y ρ)
    (t : ∀ i j, ∃ x, f x = b.val i j) :
    ∃ a, X.coeff Y m a = b := by
  have r :
      (X.act Y red.toRegularGroup α).Intertwines (X.act Y red.toRegularGroup ρ) (Entry.map f) :=
    fun g x => (X.conjugateAction_map Y m g x).symm
  choose a ha using t
  obtain ⟨a', ha', e⟩ := red.invariants_lift r b.property
    ⟨Matrix.of a, Matrix.ext ha⟩
  exact ⟨⟨a', ha'⟩, Subtype.ext e⟩

omit red in
theorem inj_matrixModule (m : α.Intertwines ρ f) (i : Injective f) :
    Injective (X.coeff Y m) := by
  intro a b e
  exact Subtype.ext (Matrix.ext (fun j k => i
    (congrArg (fun x => x.val j k) e)))

theorem shortExact_matrixModule (r : ShortExact f g) (m : α.Intertwines ρ f)
    (n : ρ.Intertwines σ g) :
    ShortExact (X.coeff Y m) (X.coeff Y n) where
  inj := inj_matrixModule X Y m r.inj
  zero _ := Subtype.ext (Matrix.ext (fun _ _ => r.zero _))
  lift _ h := lift_matrixModule red X Y m _ (fun i j => r.lift
    (congrArg (fun x => x.val i j) h))
  surj z := lift_matrixModule red X Y n z (fun _ _ => r.surj _)

theorem acyclic_matrixModule (p : EquivariantComplex C α) (z : Acyclic C) :
    Acyclic (X.cx Y p) := by
  have m : α.Intertwines α C.d := fun g x => ((p g).d x).symm
  apply acyclic
  intro a h
  obtain ⟨b, e⟩ := lift_matrixModule red X Y m a (fun i j => boundary z _
    (congrArg (fun x => x.val i j) h))
  exact ⟨b, e⟩

end opal

open _root_.CategoryTheory
open scoped OAI.CategoryTheory.BigradedDG.SquareZero
variable {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}
    (B : SemidirectProduct S R O) (X Y : MatrixModule O)

abbrev cell (h : S.CompatibleAction C α) : Cochain :=
  Cochain.bundle (X.cx Y (B.equivariantComplex h))

def cellMap (h : S.CompatibleAction C α) (k : S.CompatibleAction D ρ)
    (m : α.Intertwines ρ f) (l : ChainCompatible C D f) :
    ConeAcyclicity.cell B X Y h ⟶ ConeAcyclicity.cell B X Y k :=
  (X.chainCompatible_coeff Y (B.equivariantComplex h) (B.equivariantComplex k)
      (B.diagonalAction_maps m) (B.fullCE_coeff h k m l)).map

theorem shortExactComplex_cell (r : ShortExactComplex C D E f g)
    (h : S.CompatibleAction C α) (k : S.CompatibleAction D ρ) (a : S.CompatibleAction E σ)
    (m : α.Intertwines ρ f) (n : ρ.Intertwines σ g) :
    ShortExactComplex (ConeAcyclicity.cell B X Y h).cx (ConeAcyclicity.cell B X Y k).cx
      (ConeAcyclicity.cell B X Y a).cx
      (cellMap B X Y h k m r.left).map (cellMap B X Y k a n r.right).map :=
  ⟨shortExact_matrixModule B.reductive X Y (r.toShortExact.lTensor _) (B.diagonalAction_maps m)
      (B.diagonalAction_maps n),
   chainCompatible_map _, chainCompatible_map _⟩

theorem trans_cell {v : U →ₗ[ℂ] W} (e : ∀ x, g (f x) = v x)
    (h : S.CompatibleAction C α) (k : S.CompatibleAction D ρ) (a : S.CompatibleAction E σ)
    (m : α.Intertwines ρ f) (l : ChainCompatible C D f)
    (n : ρ.Intertwines σ g) (q : ChainCompatible D E g)
    (p : α.Intertwines σ v) (r : ChainCompatible C E v) :
    cellMap B X Y h k m l ≫ cellMap B X Y k a n q = cellMap B X Y h a p r := by
  apply DFunLike.ext
  intro x
  refine Subtype.ext (Matrix.ext (fun i j => ?_))
  change g.lTensor _ (f.lTensor _ (x.val i j)) = v.lTensor _ (x.val i j)
  induction x.val i j <;> simp [*]

/-- A surjective quasi-isomorphism remains a quasi-isomorphism if the kernel is bounded below on
chains. -/
theorem quasi_cell {b : ℤ}
    (h : S.CompatibleAction C α) (k : S.CompatibleAction D ρ) (m : α.Intertwines ρ f)
    (q : QuasiIso C D f) (s : Surjective f)
    (low : BoundedBelow q.chainCompatible.ker.sub b) :
    (cellMap B X Y h k m q.chainCompatible).QuasiIso := by
  have c : ShortExactComplex q.chainCompatible.ker.sub C D f.ker.subtype f :=
    ⟨⟨f.ker.subtype_injective, fun x => x.property, fun _ e => ⟨⟨_, e⟩, rfl⟩, s⟩,
     q.chainCompatible.ker.into, q.chainCompatible⟩
  have z := (shortExactComplex_right c).mp q
  have mn := α.maps_sub _ m.ker

  have r : S.CompatibleAction q.chainCompatible.ker.sub (α.sub _ m.ker) :=
    ⟨h.compat.reflect c.left.grade mn c.inj, fun g x => Subtype.ext (h.d g x.val)⟩
  exact ((shortExactComplex_right (shortExactComplex_cell B X Y c r h k mn m)).mpr
    (acyclic_matrixModule B.reductive X Y (B.equivariantComplex r) (twist_acyclic B.positive (B.compatibleAction r) low z))).quasi

/-! ## Caps -/
variable (h : S.CompatibleAction C α) {d d' : ℤ}

/-- Inclusion to the final stage. -/
def sendCell (d : ℤ) :
    ConeAcyclicity.cell B X Y (ChargeTruncation.compatibleAction h d) ⟶
      ConeAcyclicity.cell B X Y h :=
  cellMap B X Y _ _ (ChargeTruncation.maps h d) (ChargeTruncation.into C d)

/-- Inclusion up a stage. -/
def shiftGradingCell (e : d ≤ d') :
    ConeAcyclicity.cell B X Y (ChargeTruncation.compatibleAction h d) ⟶ ConeAcyclicity.cell B X Y
      (ChargeTruncation.compatibleAction h d') :=
  cellMap B X Y _ _ (ChargeTruncation.up_maps h e) (ChargeTruncation.up_chainCompatible C e)

/-- Arrow to the computed graded piece. -/
def headCell (d : ℤ) :
    ConeAcyclicity.cell B X Y (ChargeTruncation.compatibleAction h d) ⟶ ConeAcyclicity.cell B X Y
      (ChargeTruncation.cohomologyLayerCompatibleAction h d) :=
  cellMap B X Y _ _ (ChargeTruncation.topClass_maps h d)
    (ChargeTruncation.topClass_chainCompatible C d)

theorem square (e : d ≤ d') :
    shiftGradingCell B X Y h e ≫ sendCell B X Y h d' = sendCell B X Y h d :=
  trans_cell B X Y (fun _ => rfl) _ _ _ _ _ _ _ _ _

theorem injective (d : ℤ) : Injective (sendCell B X Y h d) :=
  inj_matrixModule X Y (B.diagonalAction_maps (ChargeTruncation.maps h d))
    ((ShortExact.quot (ChargeTruncation.truncation C d).subtype_injective).lTensor _).inj

/-- Below d, the send arrow is surjective on chains. -/
theorem below {i : Degree} (lt : totalDegree i < d)
    (x : ConeAcyclicity.cell B X Y h) (hx : x ∈ (ConeAcyclicity.cell B X Y h).cx.component i) :
    ∃ y, sendCell B X Y h d y = x := by
  apply lift_matrixModule B.reductive X Y (B.diagonalAction_maps (ChargeTruncation.maps h d)) x
  intro r s
  change x.val r s ∈ LinearMap.range _
  have hx' := (X.mem Y (h := B.equivariantComplex h)).mp hx r s
  rw [B.levels_fullCE] at hx'
  refine on_tmul hx' (Submodule.zero_mem _) (fun _ _ a b => Submodule.add_mem _ a b) ?_
  intro j k e a ha b hb
  by_cases z : a = 0
  · simp [z]
  have lo : totalDegree k < d := by
    obtain ⟨_, _, rfl, _⟩ := CurrentAlgebra.positive_component B.positive True ha z
    rw [e, add_delta, CurrentAlgebra.δ_bidegree] at lt
    omega
  exact ⟨a ⊗ₜ[ℂ] ⟨b, ChargeTruncation.low hb lo⟩, LinearMap.lTensor_tmul _ _ _ _⟩

theorem exhaustive (x : ConeAcyclicity.cell B X Y h) :
    ∃ n : ℕ, ∃ y, sendCell B X Y h n y = x := by
  suffices ∃ n : ℕ, ∀ m : ℕ, n ≤ m → x ∈ (sendCell B X Y h m).map.range by
    obtain ⟨n, e⟩ := this
    exact ⟨n, e n le_rfl⟩
  induction x using (ConeAcyclicity.cell B X Y h).cx.toGrading.induction with
  | H i x hx =>
    exact ⟨(totalDegree i+1).toNat, fun _ hm => below B X Y h (by omega) x hx⟩
  | A x y a b =>
    obtain ⟨m, hm⟩ := a
    obtain ⟨n, hn⟩ := b
    exact ⟨max m n, fun _ l => Submodule.add_mem _
      (hm _ ((le_max_left _ _).trans l)) (hn _ ((le_max_right _ _).trans l))⟩

open ChargeTruncation

/-- Exact quotient complex after applying cell. -/
def gapCell (l : d ≤ d') :
    ConeAcyclicity.cell B X Y (compatibleAction h d') ⟶ ConeAcyclicity.cell B X Y
      (cokCompatibleAction h l) :=
  cellMap B X Y _ _ (quotientMap_maps h l) (shortExactComplex C l).right

def cokCell (l : d < d') :
    ConeAcyclicity.cell B X Y (cokCompatibleAction h l.le) ⟶ ConeAcyclicity.cell B X Y
      (cohomologyLayerCompatibleAction h d') :=
  cellMap B X Y _ _ (cokTopClass_maps h l) (cokTopClass_chainCompatible C l)

theorem gap_shortExactComplex (l : d ≤ d') :
    ShortExactComplex (ConeAcyclicity.cell B X Y (compatibleAction h d)).cx
      (ConeAcyclicity.cell B X Y (compatibleAction h d')).cx
      (ConeAcyclicity.cell B X Y (cokCompatibleAction h l)).cx
      (shiftGradingCell B X Y h l).map (gapCell B X Y h l).map :=
  shortExactComplex_cell B X Y (shortExactComplex C l) _ _ _ (up_maps h l) (quotientMap_maps h l)

theorem head_eq (l : d < d') :
    headCell B X Y h d' = gapCell B X Y h l.le ≫ cokCell B X Y h l :=
  (trans_cell B X Y (cokTopClass_quotientMap C l) _ _ _ _ _ _ _ _ _).symm

theorem cok_quasi (l : d < d') (e : d' = d+1) :
    (cokCell B X Y h l).QuasiIso := by
  have s : Surjective (cokTopClass C l) := fun x => by
    obtain ⟨y, _, rfl⟩ := topClass_lift C d' x
    exact ⟨quotientMap C l.le y, rfl⟩
  exact quasi_cell B X Y _ _ (cokTopClass_maps h l) (cokTopClass_quasiIso C l e) s
    ((cok_boundedBelow C l.le).preimage (cokTopClass_chainCompatible C l).ker.into.grade
      (LinearMap.ker (cokTopClass C l)).subtype_injective)

/-- Each next stage identifies the quotient up to quasi-isomorphism. -/
theorem successive (e : d' = d+1) :
    OAI.CategoryTheory.BigradedDG.SquareZero.Successive (shiftGradingCell B X Y h (by omega : d ≤ d')) (headCell B X Y h d') := by
  have l : d < d' := by omega
  have c := gap_shortExactComplex B X Y h l.le
  exact ⟨_, _, _, head_eq B X Y h l, c.surj, c.toShortExact.exact, cok_quasi B X Y h l e⟩

theorem head_quasi (e : d' = d+1)
    (z : Subsingleton (Cohomology (B.fullCE (compatibleAction h d)))) :
    (headCell B X Y h d').QuasiIso := by
  have l : d < d' := by omega
  rw [head_eq B X Y h l]
  apply (OAI.CategoryTheory.BigradedDG.SquareZero.quasiIso_comp_right _ (cok_quasi B X Y h l e)).mpr
  exact ((shortExactComplex_right (gap_shortExactComplex B X Y h l.le)).mpr
    (acyclic_matrixModule B.reductive X Y (B.equivariantComplex (compatibleAction h d)) z)).quasi

/-! ## Testing the leading obstruction -/

theorem depth_bound {k : ℤ} (le : k ≤ d+1)
    (end_test : Morita.VanishesBelow (ConeAcyclicity.cell B X Y h) k) :
    Morita.VanishesBelow (ConeAcyclicity.cell B X Y (compatibleAction h d)) k := by
  -- Read a would-be primitive back from the full complex, since the image of send is full in
  -- degrees < d.
  intro i l a ha
  obtain ⟨x, hx, z, rfl⟩ :=
    rep_degree (D := (ConeAcyclicity.cell B X Y (compatibleAction h d)).cx) ha
  let f := sendCell B X Y h d
  let t := chainCompatible_map f
  let K := (ConeAcyclicity.cell B X Y h).cx
  have dz : K.d (f.map x) = 0 := by rw [← t.d,z,map_zero]

  obtain ⟨y, ey⟩ := (classOf_eq_zero dz).mp (end_test l (classOf_degree dz (t.grade hx)))
  have low : totalDegree (i-step) < d := by
    have := add_delta (i-step) step
    rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this; omega
  obtain ⟨u, eu⟩ := ConeAcyclicity.below B X Y h low (K.proj (i-step) y) ⟨_, rfl⟩
  change f.map u = _ at eu
  apply (classOf_eq_zero z).mpr
  refine ⟨u, injective B X Y h d ?_⟩
  change f.map _ = f.map x
  rw [t.d, eu, d_proj, sub_add_cancel, ey, K.mem_component.mp (t.grade hx)]

theorem leading (z : Subsingleton (Cohomology (B.fullCE (compatibleAction h 1))))
    (end_test : Morita.VanishesBelow (ConeAcyclicity.cell B X Y h) 3) :
    Morita.VanishesBelow (ConeAcyclicity.cell B X Y (cohomologyLayerCompatibleAction h 2)) 3 :=
  (Morita.ConeBound.of_bij ((OAI.CategoryTheory.BigradedDG.SquareZero.hm_quasiIso (headCell B X Y h 2)).mp
    (head_quasi B X Y h (by decide : (2:ℤ) = 1+1) z))).vanishesBelow
      (depth_bound B X Y h (by decide) end_test)

/-! ## Degree-two invariants -/

theorem test_boundedBelow {k : ℤ} (j : X.indices)
    {β : RationalRep O U} (p : EquivariantComplex C β) (low : BoundedBelow C k)
    (dp : Morita.VanishesBelow (Cochain.bundle (X.cx X p)) (k+1))
    {i : Degree} (deg : totalDegree i = k)
    (u : U) (hu : u ∈ C.component i) (fix : u ∈ β.invariants)
    (z : C.d u = 0) :
    u = 0 := by
  have m : (RationalRep.trivial O ℂ).Intertwines β (LinearMap.toSpanSingleton ℂ U u) := by
    intro g c
    change c • u = β g (c • u)
    rw [map_smul, fix g]
  let eye : X.scalar X := ⟨1, (X.mem_scalar X).mpr (by simp)⟩
  let x := X.coeff X m eye

  have eq (a b) : x.val a b = eye.val a b • u := rfl
  have hx : x ∈ (X.cx X p).component i :=
    (X.mem X).mpr (fun a b => by rw [eq]; exact Submodule.smul_mem _ _ hu)
  have dz : (X.cx X p).d x = 0 := by
    refine Subtype.ext (Matrix.ext (fun a b => ?_))
    rw [X.d_apply, eq, map_smul, z, smul_zero]
    rfl
  obtain ⟨y, ey⟩ := (classOf_eq_zero dz).mp (dp (by omega) (classOf_degree dz hx))
  have diag : C.d (y.val j j) = u := by
    rw [← X.d_apply X p, ey, eq,
      show eye.val j j = 1 by simp [eye], one_smul]
  have zero : C.proj (i-step) (y.val j j) = 0 := by
    by_contra ne
    have := low (i := i-step) ⟨_, rfl⟩ ne
    have := add_delta (i-step) step
    rw [sub_add_cancel, show totalDegree step = 1 from rfl] at this; omega
  exact (show C.d (C.proj (i-step) (y.val j j)) = u from by
    rw [d_proj,diag,sub_add_cancel,C.mem_component.mp hu]).symm.trans (by rw [zero,map_zero])

open OAI.CategoryTheory.GroupoidCoefficients

theorem clear_one (T : CoefficientModule S) (j : X.indices)
    (dp : Morita.VanishesBelow (ConeAcyclicity.cell B X X T.compatible_trivialDifferential) 3) :
    T.NoDiagonalTwoInvariants := by
  have low :=
    DilationGroup.twistingCochain_boundedBelow B.positive True
      (B.compatibleAction T.compatible_trivialDifferential)
    (show BoundedBelow T.diagonalComplex 2 from T.high)
  have homogeneous {i : Degree} (deg : totalDegree i = 2)
      (v : T.V) (hv : v ∈ T.L.component i) (fix : v ∈ T.ρ.invariants) :
      v = 0 := by
    apply Geometry.ExoticSphere.Jet.TransverseComparison.knob_inj R
    dsimp only
    rw [TensorProduct.tmul_zero]
    apply test_boundedBelow X j (B.equivariantComplex T.compatible_trivialDifferential) low dp deg
    · rw [B.levels_fullCE, ← zero_add i]
      exact degree_tmul (R.form True).one_mem hv
    · intro g
      rw [B.diagonalAction_tmul, B.reductiveAction.forms_one, fix]
    · have e :=
        (R.twistingCochain_tau True).d_tmul_inv
          (B.compatibleAction T.compatible_trivialDifferential) 1
        (v := v) (fun _ => fix _)
      rw [(derives_d (R.form True)).unit, show T.diagonalComplex.d v = 0 from rfl,
        TensorProduct.zero_tmul, TensorProduct.tmul_zero, zero_add] at e
      exact e
  intro v hv fix
  apply proj_ext T.L
  intro i
  rw [map_zero]
  by_cases hi : totalDegree i = 2
  · exact homogeneous hi _ ⟨_, rfl⟩ (T.compat.gr_inv.proj i fix)
  · exact hv i hi

theorem depth_diag {ν : RationalRep (S.O.prod S.O) U}
    (h : (S.prod S).CompatibleAction C ν) (T : CoefficientModule S)
    {v : U →ₗ[ℂ] T.V}
    (l : ChainCompatible C T.diagonalComplex v) (g : InducedAction ν T.ρ v)

    {k : ℤ}
    (dp : Morita.VanishesBelow (ConeAcyclicity.cell (B.prod B) X.toCol Y.toRow h) k) :
    Morita.VanishesBelow (ConeAcyclicity.cell B X Y T.compatible_trivialDifferential) k := by
  have q := B.diag_shapiro X Y h T.compatible_trivialDifferential g T.high l
  exact (Morita.ConeBound.of_bij ((OAI.CategoryTheory.BigradedDG.SquareZero.hm_quasiIso
    (X := ConeAcyclicity.cell (B.prod B) X.toCol Y.toRow h)
    (Y := ConeAcyclicity.cell B X Y T.compatible_trivialDifferential)
    q.chainCompatible.map).mp q.quasi)).vanishesBelow dp

theorem clear
    (I : Type) [Finite I]
    (T : CoefficientModule S)
    (B : SemidirectProduct (DilationGroup.pi fun _ : I => S) R O)
    (X : MatrixModule O) (i : I) (j : X.indices)
    {ν : RationalRep ((DilationGroup.pi fun _ : I => S).O.prod (DilationGroup.pi fun _ : I => S).O)
        U}
    (h : ((DilationGroup.pi fun _ : I => S).prod (DilationGroup.pi fun _ : I => S)).CompatibleAction
        C ν)
    {v : U →ₗ[ℂ] ((T.diagonalPart 2).productModule I).V}
    (l : ChainCompatible C ((T.diagonalPart 2).productModule I).diagonalComplex v)
    (g : InducedAction ν ((T.diagonalPart 2).productModule I).ρ v)
    (dp : Morita.VanishesBelow (ConeAcyclicity.cell (B.prod B) X.toCol X.toRow h) 3) :
    T.NoDiagonalTwoInvariants := by
  have c := clear_one B X _ j (depth_diag B X X h ((T.diagonalPart 2).productModule I) l g dp)
  intro w hw fix
  let a : (T.diagonalPart 2).V := ⟨w, hw⟩
  let b := fun _ : I => a

  have e := c b (((T.diagonalPart 2).productModule_diagonal _).mpr
      (fun _ => (T.within_part 2).mem _))
    (fun p => funext fun _ => Subtype.ext (fix _))
  exact congrArg Subtype.val (congrFun e i)

end

end OAI.RepresentationTheory.Graded.ConeAcyclicity
