module

import OAI.NumberTheory.Transcendence.Deep.Fontaine.Invariants

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Polynomial

/-!
# Admissibility in coefficient blocks

Tensor basics, admissible frames and passage to a coefficient block.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Module Arith Arith.Local Deep Filter
variable {E : IntermediateField ℚ ℂ}
variable {d : Type} [DecidableEq d] [Fintype d]

open scoped TensorProduct
variable {q : ℕ} [Fact q.Prime]
variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ_[q] B] [Algebra ℚ_[q] C]

section Slice

def slice (d : Dual ℚ_[q] (Qpbar q)) : PE q B →ₗ[ℚ_[q]] B :=
  (TensorProduct.lid _ _).toLinearMap.comp (d.rTensor B)

lemma slice_tmul (d : Dual ℚ_[q] (Qpbar q)) (a) (b : B) :
    slice d (a ⊗ₜ[ℚ_[q]] b) = d a • b := by simp [slice]

lemma reassemble {i : Type} (r : Basis i ℚ_[q] (Qpbar q)) (x : PE q B) :
    ∀ᶠ s : Finset i in atTop, ∑ j ∈ s, r j ⊗ₜ[ℚ_[q]] slice (r.coord j) x = x := by
  classical
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    filter_upwards [hx,hy] with s a b
    simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, a, b]
  | tmul a b =>
    filter_upwards [eventually_ge_atTop (r.repr a).support] with s hs
    simp only [slice_tmul, Basis.coord_apply, ← TensorProduct.smul_tmul,
      ← TensorProduct.sum_tmul]
    congr 1
    rw [← Finset.sum_subset hs]
    · exact r.linearCombination_repr a
    · intro j _ hj
      simp [Finsupp.notMem_support_iff.mp hj]

lemma slice_ext (x y : PE q B) (h : ∀ d, slice d x = slice d y) : x = y := by
  let r := Module.Free.chooseBasis ℚ_[q] (Qpbar q)
  obtain ⟨s,sx,sy⟩ := ((reassemble r x).and (reassemble r y)).exists
  simpa only [h, sy] using sx.symm

lemma pe_tmul (f : B →ₐ[ℚ_[q]] C) (a b) :
    peMap f (a ⊗ₜ[ℚ_[q]] b) = a ⊗ₜ[ℚ_[q]] f b := by simp [peMap]

lemma slice_map (d : Dual ℚ_[q] (Qpbar q)) (f : B →ₐ[ℚ_[q]] C) (x) :
    slice d (peMap f x) = f (slice d x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul _ _ => rw [pe_tmul, slice_tmul, slice_tmul, map_smul]

lemma peMap_injective {f : B →ₐ[ℚ_[q]] C} (h : Injective f) :
    Injective (peMap f) := by
  intro x y e
  apply slice_ext
  intro d
  apply h
  rw [← slice_map, ← slice_map, e]

lemma slice_in (d : Dual ℚ_[q] (Qpbar q)) (b : B) (x : PE q B) :
    slice d (inPE q B b * x) = b * slice d x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [mul_add, map_add, hx, hy]
  | tmul a c =>
    rw [slice_tmul, show inPE q B b = (1 : Qpbar q) ⊗ₜ[ℚ_[q]] b from rfl,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, slice_tmul, mul_smul_comm]

lemma pe_range {f : B →ₐ[ℚ_[q]] C} {x} :
    x ∈ Set.range (peMap f) ↔ ∀ d, slice d x ∈ Set.range f := by
  constructor
  · rintro ⟨y,rfl⟩ d
    rw [slice_map]
    exact Set.mem_range_self _
  · intro h
    choose b hb using h
    let r := Module.Free.chooseBasis ℚ_[q] (Qpbar q)
    obtain ⟨s,e⟩ := (reassemble r x).exists
    refine ⟨∑ i ∈ s, r i ⊗ₜ[ℚ_[q]] b (r.coord i), ?_⟩
    simp only [map_sum, pe_tmul, hb, e]

lemma pe_in (f : B →ₐ[ℚ_[q]] C) (b) :
    peMap f (inPE q B b) = inPE q C (f b) := pe_tmul f 1 b

end Slice

section Cut

variable [NumberField E] (b : Basis d ℚ E) (l : E →+* Qpbar q)
variable (A : Matrix (n × d) (n × d) B)

lemma map_cutPE (f : B →ₐ[ℚ_[q]] C) :
    (cutPE b l A).map (peMap f) = cutPE b l (A.map f) := by
  have h : (peMap f).toRingHom.comp (coeffPE l B) = coeffPE l C :=
    RingHom.ext fun e => (peMap f).commutes (l e)
  have h' : (peMap f).toRingHom ∘ inPE q B = inPE q C ∘ f :=
    funext (pe_in f)
  rw [cutPE]
  change (cut b _ _).map (peMap f).toRingHom = _
  rw [map_cut, h, Matrix.map_map, h', cutPE, Matrix.map_map]

variable {b A} [Algebra ℚ B]

lemma Respects.cutPE_mul (h : Respects b A) (D) :
    cutPE b l (A * D) = cutPE b l A * cutPE b l D := by
  rw [cutPE, Matrix.map_mul]
  exact (h.map (inPE q B).toRingHom).cut_mul _ _

lemma Respects.unit_cutPE (h : Respects b A) (hu : IsUnit A) :
    IsUnit (cutPE b l A) :=
  (h.map (inPE q B).toRingHom).unit _ (hu.map (inPE q B).toRingHom.mapMatrix)

omit [Algebra ℚ B] in
lemma cutPE_from (b : Basis d ℚ E) (D : Matrix (n × d) (n × d) ℚ_[q]) :
    cutPE b l (D.map (algebraMap ℚ_[q] B)) =
      (cut b l (D.map (algebraMap ℚ_[q] _))).map (algebraMap (Qpbar q) _) := by
  rw [map_cut, cutPE, Matrix.map_map, Matrix.map_map]
  have e : inPE q B ∘ algebraMap ℚ_[q] B =
      algebraMap (Qpbar q) _ ∘ algebraMap ℚ_[q] (Qpbar q) := by
    funext x
    rw [Function.comp_apply, AlgHom.commutes,
      IsScalarTower.algebraMap_apply _ (Qpbar q)]
    rfl
  rw [e]
  rfl

end Cut

omit [DecidableEq n] [Fintype n] [DecidableEq m] in
lemma map_vec {R S : Type} [CommRing R] [CommRing S]
    {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (A : Matrix n m R) (v) :
    f ∘ (A *ᵥ v) = A.map f *ᵥ (f ∘ v) :=
  funext ((f : R →+* S).map_mulVec A v)

lemma mkFrame
    {ι : qbar →+* Qpbar q} {r : GK K → Matrix n n (Qpbar q)}
    {act : GQp q → B →ₐ[ℚ_[q]] B}
    {s : localField K ι →ₐ[ℚ_[q]] B} {M : Matrix n n (PE q B)}
    (sinj : Injective s)
    (fix : ∀ x, (∀ g : localGal K ι, act g.val x = x) ↔ x ∈ Set.range s)
    (unit : IsUnit M)
    (eqv : ∀ g : localGal K ι,
      (r (resK K ι g)).map (algebraMap (Qpbar q) _) * M.map (peMap (act g.val)) = M) :
    AdmissibleFrame ι r act s M := by
  have pf (x : PE q B) :
      (∀ g : localGal K ι, peMap (act g.val) x = x) ↔ x ∈ Set.range (peMap s) := by
    rw [pe_range]
    simp_rw [← fix, ← slice_map]
    exact ⟨fun h _ g => by rw [h], fun h g => slice_ext _ _ (fun _ => h _ g)⟩
  have bi : Bijective M.mulVec := by
    rcases unit with ⟨u,rfl⟩
    exact Function.bijective_iff_has_inverse.mpr ⟨(u⁻¹).val.mulVec,
      fun v => by rw [mulVec_mulVec, Units.inv_mul, one_mulVec],
      fun v => by rw [mulVec_mulVec, Units.mul_inv, one_mulVec]⟩
  refine ⟨unit, fun _ _ e => (peMap_injective sinj).comp_left (bi.1 e), ?_⟩
  intro v
  obtain ⟨x,rfl⟩ := bi.2 v
  have t : InvariantVec ι r act (M *ᵥ x) ↔
      ∀ g : localGal K ι, peMap (act g.val) ∘ x = x := by
    unfold InvariantVec
    refine forall_congr' fun g => ?_
    rw [map_vec, mulVec_mulVec, eqv, bi.1.eq_iff]
  rw [t]
  simp only [fromD, bi.1.eq_iff]
  constructor
  · intro h
    choose y e using fun i => (pf (x i)).mp (fun g => congrFun (h g) i)
    exact ⟨y, funext e⟩
  · rintro ⟨y,rfl⟩ g
    exact funext fun i => (pf _).mpr ⟨y i,rfl⟩ g

namespace IsRes

variable [NumberField E]
variable {p : Nat.Primes} {ι : qbar →+* Qpbar p} {b : Basis d ℚ E}
variable {geo : Pred K} {U : Fam (Tag K) n} {X : Sys K (n × d)}

lemma frame
    {B : Type} [CommRing B] [Algebra ℚ_[p] B] [Algebra ℚ B]
    (hx : IsRes b geo U X) (et : X.Etale)
    {act : GQp p → B →ₐ[ℚ_[p]] B} {s : localField K ι →ₐ[ℚ_[p]] B}
    {A : Matrix (n × d) (n × d) B}
    (resp : Respects b A) (unit : IsUnit A)
    (sinj : Injective s)
    (fix : ∀ x, (∀ g : localGal K ι, act g.val x = x) ↔ x ∈ Set.range s)
    (eqv : ∀ g : localGal K ι,
      (X.rhoAdic p (resK K ι g)).val.map (algebraMap ℚ_[p] B) * A.map (act g.val) = A)
    (j : Idn p) :
    AdmissibleFrame ι (V U j) act s (cutPE b (j.coeff E) A) := by
  apply mkFrame sinj fix (resp.unit_cutPE _ unit)
  intro g
  rw [map_cutPE, ← hx.cut_V, ← cutPE_from,
    ← ((hx.respects_rho et _).map _).cutPE_mul,
    eqv]

omit [NumberField E] in
lemma respects_D (hx : IsRes b geo U X) (dr : X.IsDeRham) :
    Respects b ((X.ppD p ι)⁻¹).val := by
  apply Respects.inv
  apply Respects.of_map _ (pEmbed p ι).injective
  rw [dr.ppD_val]
  intro e
  have h := (hx.hom e).pp_comm p ι
  rw [hx.normalized] at h
  exact h

lemma eq_D {Y : Sys K n} (dr : Y.IsDeRham) (g : localGal K ι) :
    (Y.rhoAdic p (resK K ι g)).val.map (algebraMap ℚ_[p] (BD p)) *
      ((Y.ppD p ι)⁻¹).val.map (BD.act g.val) = ((Y.ppD p ι)⁻¹).val := by
  have e := dr.equivariant p ι g
  have t : GeneralLinearGroup.map (algebraMap ℚ_[p] (BD p)) (Y.rhoAdic p (resK K ι g)) *
      GeneralLinearGroup.map (BD.act g.val).toRingHom (Y.ppD p ι)⁻¹ =
      (Y.ppD p ι)⁻¹ := by
    rw [map_inv, e, _root_.mul_inv_rev, mul_inv_cancel_left]
  exact congrArg Units.val t

variable [NumberField K]

lemma fix_D (x : BD p) :
    (∀ g : localGal K ι, BD.act g.val x = x) ↔ x ∈ Set.range (dScalar ι K) :=
  ⟨BD.mem_local_of_fixed K ι x, by rintro ⟨y,rfl⟩ g; exact BD.act_local K ι g y⟩

lemma frame_D (hx : IsRes b geo U X) (dr : X.IsDeRham) (j : Idn p) :
    DRFrame ι (V U j) (cutPE b (j.coeff E) ((X.ppD p ι)⁻¹).val) :=
  hx.frame dr.etale (hx.respects_D dr) (Units.isUnit _) (dScalar ι K).injective
    fix_D (eq_D dr) j

lemma fix_C (hu : localField K ι ≤ unram p) (x : BC p) :
    (∀ g : localGal K ι, BC.act g.val x = x) ↔ x ∈ Set.range (BC.scalar hu) := by
  have h : (∀ g : localGal K ι, BC.act g.val x = x) ↔
      (∀ g : localGal K ι, BD.act g.val x.val = x.val) :=
    forall_congr' fun _ => by rw [← Subtype.val_injective.eq_iff, BC.coe_act]
  rw [h, fix_D]
  apply exists_congr
  intro a
  rw [← Subtype.val_injective.eq_iff, BC.coe_scalar]
  rfl

omit [NumberField E] [NumberField K] in
lemma respects_C (hx : IsRes b geo U X) (dr : X.IsDeRham)
    (hc : X.Crystalline p ι) : Respects b (X.pci p ι) := by
  apply Respects.of_map (BC p).val.toRingHom Subtype.val_injective
  change Respects b ((X.pci p ι).map (BC p).val)
  rw [hc.inverse.pci_val dr]
  exact hx.respects_D dr

omit [NumberField K] in
lemma eq_C {Y : Sys K n} (dr : Y.IsDeRham) (hc : Y.Crystalline p ι)
    (g : localGal K ι) :
    (Y.rhoAdic p (resK K ι g)).val.map (algebraMap ℚ_[p] (BC p)) *
      (Y.pci p ι).map (BC.act g.val) = Y.pci p ι := by
  have e : (BC p).val ∘ BC.act g.val = BD.act g.val ∘ (BC p).val :=
    funext (BC.coe_act _)
  apply Matrix.map_injective (f:=(BC p).val) Subtype.val_injective
  beta_reduce
  rw [Matrix.map_mul, Matrix.map_map, Matrix.map_map, e,
      show (BC p).val ∘ algebraMap ℚ_[p] _ = algebraMap ℚ_[p] (BD p) from rfl,
      ← Matrix.map_map,
      hc.inverse.pci_val dr]
  exact eq_D dr g

lemma frame_C (hx : IsRes b geo U X) (dr : X.IsDeRham)
    (hu : localField K ι ≤ unram p) (hc : X.Crystalline p ι) (j : Idn p) :
    CrFrame ι (V U j) hu (cutPE b (j.coeff E) (X.pci p ι))
      (cutPE b (j.coeff E) (X.crLocal p ι)) := by
  have t := hx.respects_C dr hc
  refine ⟨hx.frame dr.etale t hc.pci_unit (BC.scalar hu).injective
    (fix_C hu) (eq_C dr hc) j, ?_⟩
  let φ := (BC.φ (p:=p)) ^ resDeg K ι
  intro x
  have key (y : PE p (localField K ι)) :
      peMap φ (peMap (BC.scalar hu) y) = peMap (BC.scalar hu) y := by
    apply slice_ext
    intro d
    rw [slice_map, slice_map]
    exact BC.φ_pow_scalar hu _
  have e : peMap φ ∘ (peMap (BC.scalar hu) ∘ x) = peMap (BC.scalar hu) ∘ x :=
    funext fun _ => key _
  rw [fromD, map_vec, e, map_cutPE, hc.inverse.pci_frob dr hu, t.cutPE_mul, fromD,
    map_vec, map_cutPE, mulVec_mulVec]

end IsRes

/-! ## Filtration labels -/

omit [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m] in
lemma pe_matrix {q : ℕ} [Fact q.Prime]
    {S T : Type} [CommRing S] [CommRing T] [Algebra (Qpbar q) S] [Algebra (Qpbar q) T]
    (f : S →ₐ[Qpbar q] T) (P : Matrix m n (Qpbar q)) :
    (P.map (algebraMap (Qpbar q) S)).map f = P.map (algebraMap (Qpbar q) T) := by
  ext; exact f.commutes _

variable {ι : qbar →+* Qpbar q}

omit [DecidableEq n] [DecidableEq m] in
lemma localStep_map
    {M : Matrix n n (PE q (BD q))}
    {N : Matrix m m (PE q (BD q))}
    (P : Matrix m n (Qpbar q))
    (h : P.map (algebraMap (Qpbar q) _) * M = N * P.map (algebraMap (Qpbar q) _))
    (τ : localField K ι →ₐ[ℚ_[q]] Qpbar q) (i : ℤ) :
    localStep ι M τ i ≤ (localStep ι N τ i).comap P.mulVecLin := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,rfl⟩
  apply Submodule.mem_comap.mpr
  refine Submodule.subset_span ⟨P.map (algebraMap (Qpbar q) _) *ᵥ x, fun a => ?_, ?_⟩
  · rw [fromD, map_vec, pe_matrix, mulVec_mulVec, ← h, ← mulVec_mulVec]
    apply Submodule.sum_mem
    intro j _
    beta_reduce
    rw [Matrix.map_apply, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hx j)
  · beta_reduce
    rw [map_vec, pe_matrix]
    rfl

lemma localStep_cut
    [NumberField E] {b : Basis d ℚ E} (l : E →+* Qpbar q)
    {M : Matrix (n × d) (n × d) (PE q (BD q))}
    (h : Respects b M)
    (τ : localField K ι →ₐ[ℚ_[q]] Qpbar q) (i : ℤ) :
    localStep ι (cut b (coeffPE l (BD q)) M) τ i =
      (localStep ι M τ i).map (pick b n l).mulVecLin := by
  apply le_antisymm
  · intro v hv
    refine Submodule.mem_map.mpr ⟨slot b n l *ᵥ v,
      Submodule.mem_comap.mp ((localStep_map (slot b n l) ?_ τ i) hv), ?_⟩
    · rw [map_slot]
      exact (h.mul_slot _).symm
    · rw [mulVecLin_apply, mulVec_mulVec, pick_slot, one_mulVec]
  · apply Submodule.map_le_iff_le_comap.mpr
    apply localStep_map
    rw [map_pick]
    exact h.pick_mul _

lemma slice_fil (T : Dual ℚ_[q] (Qpbar q))
    {i : ℤ} {x} (hx : x ∈ filPlus q i) :
    slice T x ∈ BD.fil q i := by
  suffices ∀ a : Qpbar q, slice T (a • x) ∈ BD.fil q i by simpa using this 1
  unfold filPlus at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨y,hy,rfl⟩ := h
    intro a
    rw [TensorProduct.smul_tmul', slice_tmul]
    exact Submodule.smul_of_tower_mem _ _ hy
  | zero => simp
  | add x y _ _ a b =>
    intro c; rw [smul_add, map_add]
    exact Submodule.add_mem _ (a c) (b c)
  | smul r _ _ h => intro a; rw [smul_smul]; exact h _

/-- Filtration on the invariant space in the given frame,
for the full rational comparison (no coefficient extension). -/
def fullStep (M : Matrix n n (BD q)) (K : IntermediateField ℚ ℂ)
    (ι : qbar →+* Qpbar q) (i : ℤ) : Set (n → localField K ι) :=
  {x | ∀ a, (M *ᵥ (dScalar ι K ∘ x)) a ∈ BD.fil q i}

omit [DecidableEq n] in
lemma localStep_extend (M : Matrix n n (BD q))
    (τ : localField K ι →ₐ[ℚ_[q]] Qpbar q) (i : ℤ) :
    localStep ι (M.map (inPE q _)) τ i =
      Submodule.span _ ((fun x => τ ∘ x) '' fullStep M K ι i) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    have t (d : Dual ℚ_[q] (Qpbar q)) : slice d ∘ x ∈ fullStep M K ι i := by
      intro a
      simpa only [fromD, mulVec, dotProduct, map_sum, Function.comp_apply,
        Matrix.map_apply, slice_in, slice_map] using slice_fil d (hx a)
    let r := Module.Free.chooseBasis ℚ_[q] (Qpbar q)
    obtain ⟨s,e⟩ := (eventually_all.mpr fun a => reassemble r (x a)).exists
    have e' : eval₂ τ ∘ x = ∑ j ∈ s, r j • (τ ∘ (slice (r.coord j) ∘ x)) := by
      funext a
      rw [Function.comp_apply, ← e a, map_sum, Finset.sum_apply]
      simp [eval₂]
    beta_reduce
    rw [e']
    exact Submodule.sum_mem _ fun _ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, t _, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    refine Submodule.subset_span ⟨inPE q _ ∘ x, fun a => ?_, ?_⟩
    · rw [fromD, show peMap (dScalar ι K) ∘ (inPE q _ ∘ x) =
          inPE q _ ∘ (dScalar ι K ∘ x) from funext fun _ => pe_in _ _, ← map_vec]
      exact Submodule.subset_span ⟨_, hx a, rfl⟩
    · funext a
      simp [eval₂, inPE]

variable {p : Nat.Primes} [NumberField K]

/-- Input: ordinary filtered invariant calculation for the system itself. -/
def FullFiltered (X : Sys K n) : Prop :=
  ∀ (p : Nat.Primes) ι i, fullStep ((X.ppD p ι)⁻¹).val K ι i =
    (Submodule.span (localField K ι)
      ((fun y => toLocal K ι ∘ y) '' deRVectors X i) : Set _)

private lemma full_extend {ι : qbar →+* Qpbar p}
    (X : Sys K n) (h : FullFiltered X)
    (τ : localField K ι →ₐ[ℚ_[p]] Qpbar p) (i : ℤ) :
    localStep ι (((X.ppD p ι)⁻¹).val.map (inPE p _)) τ i =
      Submodule.span _ ((fun y => τ ∘ (toLocal K ι ∘ y)) '' deRVectors X i) := by
  rw [localStep_extend, h]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    beta_reduce
    induction hx using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨y,hy,rfl⟩ := h
      exact Submodule.subset_span ⟨y,hy,rfl⟩
    | zero =>
      rw [show τ ∘ (0 : n → localField K ι) = 0 from funext fun _ => map_zero _]
      exact Submodule.zero_mem _
    | add x y _ _ a b =>
      rw [show τ ∘ (x + y) = (τ ∘ x) + (τ ∘ y) from funext fun _ => map_add τ ..]
      exact Submodule.add_mem _ a b
    | smul r x _ a =>
      rw [show τ ∘ (r • x) = τ r • (τ ∘ x) from funext fun _ => map_mul τ ..]
      exact Submodule.smul_mem _ _ a
  · apply Submodule.span_mono
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨_, Submodule.subset_span ⟨y,hy,rfl⟩, rfl⟩

variable [NumberField E] {geo : Pred K}

lemma IsRes.labels {b : Basis d ℚ E} {U : Fam (Tag K) n} {X : Sys K (n × d)}
    (hx : IsRes b geo U X) (dr : X.IsDeRham) (h : FullFiltered X)
    (ι) (j : Idn p) : WithLabels b U X ι j := by
  refine ⟨_, hx.frame_D dr j, fun τ i => ?_⟩
  rw [cutPE, localStep_cut, full_extend X h, Submodule.map_span, Set.image_image]
  · rfl
  · exact (hx.respects_D dr).map (inPE p _).toRingHom

theorem Context.coeff (ctx : Context geo)
    (good : ∀ {n : FI} {X : Sys K n}, geo X → X.GoodEtale)
    (dr : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, geo X → X.IsDeRham)
    (hf : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, geo X → FullFiltered X)
    (cr : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, geo X →
      ∀ᶠ p : Nat.Primes in cofinite, ∀ ι, X.Crystalline p ι)
    (tr : ∀ {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}, geo X → X.TraceAgreement pPhi) :
    CoeffConclusions geo E := by
  refine ⟨ctx.resAdequacy, ?_, ?_⟩
  · intro _ _ _ _ _ hx p
    exact hx.labels (dr hx.geometric) (hf hx.geometric)
  · intro n U hu
    obtain ⟨X,hx⟩ := hu.exists_res (Module.finBasis ℚ E) ctx
    have g := hx.geometric
    exact hx.polynomials ctx good (dr g) (tr g) (cr g)
      (fun _ _ hv hc j => ⟨_,hx.frame_C (dr g) hv hc j⟩)

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
