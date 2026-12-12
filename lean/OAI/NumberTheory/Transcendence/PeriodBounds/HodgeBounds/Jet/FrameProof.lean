module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Frame
import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.TorsorFibers
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Hold
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.Unramified.Finite

/-!
# Basic frame results

Register actions and bounds, rectangular frames,
field of definition.
-/

/-!
# Register laws and bounds

For FF' after applying a representation, write the block
product as a convolution sum; for bounds use Schanuel's
L² operator norm estimates.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

section

variable {R G k U V : Type} [CommRing R] [Group G] [Fintype G]
variable [DecidableEq U] [DecidableEq V] [Fintype U] [Fintype V]

lemma beat_mul (ρ : G →* Equiv.Perm U) (f h : G → R) :
    beat ρ f * beat ρ h = beat ρ (fun k => ∑ g, f g * h (g⁻¹ * k)) := by
  unfold beat
  simp_rw [Finset.sum_smul]
  rw [Finset.sum_mul, Finset.sum_comm (f := fun k g =>
    (f g * h (g⁻¹ * k)) • (ρ k).pmat R)]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
  rw [Equiv.coe_mulLeft, inv_mul_cancel_left, smul_mul_assoc, mul_smul_comm,
    map_mul, Equiv.pmat_mul_perm, smul_smul]

namespace Parts

variable {f : Parts G k} {ev ev' : k → R}

lemma Sound.mul (h : f.Sound ev) (ρ : G →* Equiv.Perm U) :
    f.row ρ ev * f.col ρ ev = 1 := by
  classical
  calc
    _ = ∑ i, beat ρ (ev ∘ f.F i) * beat ρ (ev ∘ f.F' i) := by
      ext
      simp [Matrix.mul_apply, Fintype.sum_prod_type, row_apply, col_apply, Matrix.sum_apply]
    _ = 1 := by
      simp_rw [beat_mul, beat]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul, Function.comp_apply, h.prod]
      simp

lemma Deck.row_eq {g : G} (h : f.Deck g ev ev') (ρ : G →* Equiv.Perm U) :
    f.row ρ ev' = (ρ g).pmat R * f.row ρ ev := by
  rw [row_blocks, row_blocks, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_assoc]
  congr 1
  rw [beat, beat, Matrix.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun k => ?_
  rw [Equiv.coe_mulLeft, Function.comp_apply, Function.comp_apply, h.row,
    inv_mul_cancel_left, Matrix.mul_smul, map_mul, Equiv.pmat_mul_perm]

lemma Deck.col_mul {g : G} (h : f.Deck g ev ev') (ρ : G →* Equiv.Perm U) :
    f.col ρ ev' * (ρ g).pmat R = f.col ρ ev := by
  rw [col_blocks, col_blocks, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_assoc]
  congr 1
  rw [beat, beat, Matrix.sum_mul]
  refine Fintype.sum_equiv (Equiv.mulRight g) _ _ fun k => ?_
  rw [Equiv.coe_mulRight, Function.comp_apply, Function.comp_apply, h.col, Matrix.smul_mul,
    map_mul, Equiv.pmat_mul_perm]

omit [Group G] in
lemma beat_intertwine {ρ : G → Equiv.Perm U} {σ : G → Equiv.Perm V}
    {L : Matrix V U R}
    (int : ∀ g, (σ g).pmat R * L = L * (ρ g).pmat R) (a : G → R) :
    beat σ a * L = L * beat ρ a := by
  simp only [beat, Matrix.mul_sum, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, int]

variable (f ev)

omit [Group G] in
lemma row_intertwine {ρ : G → Equiv.Perm U} {σ : G → Equiv.Perm V} {L : Matrix V U R}
    (int : ∀ g, (σ g).pmat R * L = L * (ρ g).pmat R) :
    f.row σ ev * ((1 : Matrix f.I f.I R) ⊗ₖ L) = L * f.row ρ ev := by
  ext v ⟨i,u⟩
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, row_apply, one_apply] using
    congrArg (fun M => M v u) (beat_intertwine int (ev ∘ f.F i))

omit [Group G] in
lemma col_intertwine {ρ : G → Equiv.Perm U} {σ : G → Equiv.Perm V} {L : Matrix V U R}
    (int : ∀ g, (σ g).pmat R * L = L * (ρ g).pmat R) :
    f.col σ ev * L = ((1 : Matrix f.I f.I R) ⊗ₖ L) * f.col ρ ev := by
  ext ⟨i,v⟩ u
  simpa [Matrix.mul_apply, Fintype.sum_prod_type, col_apply, one_apply] using
    congrArg (fun M => M v u) (beat_intertwine int (ev ∘ f.F' i))

variable {f ev}

lemma Sound.row_trivial (h : f.Sound ev) :
    f.row (fun _ => 1 : G → Equiv.Perm U) ev = slot R _ _ f.mark := by
  rw [row_blocks]
  simp only [beat, Equiv.pmat_one, ← Finset.sum_smul, Function.comp_apply, h.aug]
  simp only [Matrix.smul_mul]
  simp

lemma Sound.col_trivial (h : f.Sound ev) :
    f.col (fun _ => 1 : G → Equiv.Perm U) ev = (slot R _ _ f.mark)ᵀ := by
  rw [col_blocks]
  simp only [beat, Equiv.pmat_one, ← Finset.sum_smul, Function.comp_apply, h.aug']
  simp only [Matrix.mul_smul]
  simp

end Parts

end

theorem keys : Keys where
  mul h := h.mul
  trivial h := ⟨h.row_trivial, h.col_trivial⟩

variable {G U k : Type}

lemma norm_beat [Fintype G] [Fintype U] [DecidableEq U]
    (ρ : G → Equiv.Perm U) (f : G → ℂ) :
    ‖beat ρ f‖ ≤ ∑ g, ‖f g‖ :=
  (norm_sum_le ..).trans <| Finset.sum_le_sum fun g _ => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (Equiv.norm_pmat_le _)

variable {I : Type} [Fintype I] [DecidableEq I] [Fintype U] [DecidableEq U]

lemma norm_slot (i : I) : ‖slot ℂ I U i‖ ≤ 1 :=
  (l2_opNorm_rows_le (Prod.mk_right_injective i) _).trans l2_opNorm_one_le

lemma norm_slot_transpose (i : I) : ‖(slot ℂ I U i)ᵀ‖ ≤ 1 := by
  rw [slot, transpose_submatrix, transpose_one]
  exact (l2_opNorm_cols_le (Prod.mk_right_injective i) _).trans l2_opNorm_one_le

theorem meter : Meter where
  finite ρ f _ hc h u v := by
    rw [beat_apply]
    apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc
    intro g _
    split
    · exact h _
    · simpa
  arch := norm_beat
  isometric p := by simp
  blocks f ρ ev := by
    rw [Parts.row_blocks, Parts.col_blocks]
    constructor
    · exact (norm_sum_le ..).trans <| Finset.sum_le_sum fun _ _ =>
        (l2_opNorm_mul ..).trans <|
          (mul_le_of_le_one_right (norm_nonneg _) (norm_slot _)).trans (norm_beat ..)
    · exact (norm_sum_le ..).trans <| Finset.sum_le_sum fun _ _ =>
        (l2_opNorm_mul ..).trans <|
          (mul_le_of_le_one_left (norm_nonneg _) (norm_slot_transpose _)).trans (norm_beat ..)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

end

/-!
# Rectangular frames by the diagonal

Use Mathlib's tensor-product characterization of unramifiedness.
Cancellation on off-diagonal pairs uses that any two distinct
translates are still distinct modulo every maximal ideal, by
the fiber property.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems
open scoped TensorProduct

variable {A G : Type} [CommRing A] [Group G]

namespace Diagonal

open Algebra.TensorProduct

lemma available (T : Torsor A G) : Nonempty (Diagonal T) := by
  classical
  obtain ⟨e, ann, norm⟩ :=
    Algebra.FormallyUnramified.iff_exists_tensorProduct.mp
      (inferInstance : Algebra.FormallyUnramified A T)
  obtain ⟨I, rfl⟩ := TensorProduct.exists_finset e
  rw [← Finset.sum_attach] at ann norm
  exact ⟨⟨I, fun i ↦ i.val.1, fun i ↦ i.val.2, by simpa using norm, ann⟩⟩

variable {T : Torsor A G}
variable [Algebra ℚ A]

variable (free : ∀ {K : Type} [Field K] (x : T →+* K), Function.Injective (fun g => T.push g x))

include free in
omit [Algebra ℚ A] in
open Classical in
lemma overlap (d : Diagonal T) (g h : G) :
    (∑ i, T.act g (d.a i) * T.act h (d.b i)) = if g = h then 1 else 0 := by
  split_ifs with eq
  · subst g
    simpa only [map_sum, map_mul, map_one] using congrArg (T.act h) d.norm
  · let u := ∑ i, T.act g (d.a i) * T.act h (d.b i)
    let I : Ideal T := LinearMap.ker (LinearMap.mulRight T u)
    suffices I = ⊤ by simpa [I, u] using (show 1 ∈ I by simp [this])
    by_contra ne
    obtain ⟨P, max, le⟩ := Ideal.exists_le_maximal I ne
    let q := Ideal.Quotient.mk P
    have same : T.push g⁻¹ q = T.push h⁻¹ q := by
      ext s
      simp only [T.push_apply, inv_inv]
      symm
      apply Ideal.Quotient.eq.mpr
      apply le
      change (_ - _) * u = 0
      let v := Algebra.TensorProduct.lift (T.act g).toAlgHom (T.act h).toAlgHom
        (fun _ _ ↦ Commute.all _ _)
      simpa [v] using congrArg v (d.support s)
    let := Ideal.Quotient.field P
    exact eq (inv_injective (free q same))

variable [Fintype G] (d : Diagonal T)

lemma norm_inv : (Fintype.card G : T) * inv T = 1 := by
  have : (Fintype.card G : ℚ) ≠ 0 := by positivity
  simpa only [inv, map_mul, map_natCast, map_one, RingHom.comp_apply] using
    congrArg ((algebraMap A T).comp (algebraMap ℚ A)) (mul_inv_cancel₀ this)

lemma aug (f : d.I → G → T) (i) :
    ∑ g, d.extend f i g = if i = none then 1 else 0 := by
  cases i <;> simp [extend, Finset.sum_sub_distrib, ← mul_assoc, norm_inv]

lemma extend_deck (f : d.I → G → T) (g : G)
    (h : ∀ i k, T.act g (f i k) = f i (g * k)) (j : Option d.I) (k : G) :
    T.act g (d.extend f j k) = d.extend f j (g * k) := by
  cases j with
  | none => simp [extend, inv]
  | some i =>
    have : ∑ k, f i (g * k) = ∑ k, f i k := Equiv.sum_comp (Equiv.mulLeft g) (f i)
    simp [extend, inv, h, this]

lemma deck (g : G) : d.parts.Deck g id (T.act g⁻¹) := by
  constructor
  · exact d.extend_deck d.X g⁻¹ (by simp [X])
  · intro j h
    change _ = d.extend d.Y j (h * g)⁻¹
    rw [mul_inv_rev]
    exact d.extend_deck d.Y g⁻¹ (by simp [Y, inv]) _ _

include free
open Classical

lemma overlap_xy (g h : G) :
    ∑ i, d.X i g * d.Y i h = if g = h then inv T else 0 := by
  simp only [X, Y]
  simp_rw [mul_left_comm (T.act g _), ← Finset.mul_sum, d.overlap free]
  split <;> simp

lemma partial_center (g h : G) :
    ∑ i, d.extend d.X (some i) g * d.Y i h =
      (if g = h then inv T else 0) - inv T * inv T := by
  simp only [extend, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, overlap_xy free]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [overlap_xy free]

lemma full_center (g h : G) :
    ∑ j, d.extend d.X j g * d.extend d.Y j h =
      if g = h then inv T else 0 := by
  rw [Fintype.sum_option]
  change inv T * inv T + ∑ i, d.extend d.X (some i) g * (d.Y i h - inv T * ∑ k, d.Y i k) = _
  simp_rw [mul_sub, Finset.sum_sub_distrib, partial_center free,
    mul_left_comm (d.extend d.X _ _), ← Finset.mul_sum]
  have z : ∑ i, d.extend d.X (some i) g * ∑ k, d.Y i k = 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp [partial_center free, Finset.sum_sub_distrib, ← mul_assoc, norm_inv]
  rw [z, mul_zero, sub_zero, add_sub_cancel]

omit free in
lemma calcInv (k : G) :
    ∑ g, (if g = k⁻¹ * g then inv T else 0) = if k = 1 then 1 else 0 := by
  have iff (g : G) : g = k⁻¹ * g ↔ k = 1 := by
    rw [eq_comm]; simp
  simp_rw [iff]
  by_cases k = 1 <;> simp [*, norm_inv]

public lemma broad : d.Laws where
  overlap := d.overlap free
  deck := d.deck
  before k := by
    rw [Finset.sum_comm]
    simp_rw [d.overlap_xy free]
    exact calcInv k
  sound := {
    prod k := by
      change ∑ i, ∑ g, d.extend d.X i g * d.extend d.Y i (g⁻¹ * k)⁻¹ = _
      rw [Finset.sum_comm]
      simp_rw [mul_inv_rev, inv_inv, d.full_center free]
      exact calcInv k
    aug := d.aug d.X
    aug' i := (Equiv.sum_comp (Equiv.inv G) (d.extend d.Y i)).trans (d.aug d.Y i)
  }

omit free in
lemma proveLaws [Countable A] : d.Laws :=
  broad (fun x _ h e => (T.unique_push x (T.push h x) (by ext; simp)).unique e rfl) d
end Diagonal

public theorem DiagonalFrame.of_prerequisites : DiagonalFrame where
  diag := Diagonal.available
  laws d := Diagonal.proveLaws d
  ready {A G} _ _ _ _ _ {C T} d b := by
    have : Countable C.B := CompositeHeights.countable_cage C
    intro R _
    exact d.proveLaws.ready b

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

/-!
# Field arguments

Use Wedderburn–Artin over qbar; descend the splitting isomorphism
by choosing preimages of matrix entries. Check component equation
laws after tensoring up.
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open MarkedSystems Function
open scoped MonoidAlgebra

variable {G K : Type} [Group G] [Field K]

section

open MonoidAlgebra
open Module (finrank)

private abbrev blocks (R : Type) {n : ℕ} (d : Fin n → ℕ) :=
  (i : Fin n) → Matrix (Fin (d i)) (Fin (d i)) R

private lemma descend [Finite G] {n : ℕ} {d : Fin n → ℕ}
    {L : Type} [Field L] [Algebra K L]
    (e : L[G] ≃ₐ[L] blocks L d)
    (he : ∀ g i x y, e (single g 1) i x y ∈ Set.range (algebraMap K L)) :
    Nonempty (K[G] ≃ₐ[K] blocks K d) := by
  let φ := Algebra.ofId K L
  let emb : blocks K d →ₐ[K] blocks L d :=
    AlgHom.pi fun i ↦ φ.mapMatrix.comp (Pi.evalAlgHom K _ i)
  have ie : Injective emb := by
    intro x y h
    ext i s t
    exact φ.injective (congrArg (fun z ↦ z i s t) h)
  let f : K[G] →ₐ[K] blocks L d :=
    (e.restrictScalars K).toAlgHom.comp (mapAlgHom G φ)
  have inj : Injective f :=
    e.injective.comp (map_injective _ φ.injective)
  have range (x : K[G]) : f x ∈ emb.range := by
    induction x using MonoidAlgebra.induction_on with
    | of g =>
      change e ((mapAlgHom G φ) (single g 1)) ∈ emb.range
      rw [mapAlgHom_single, map_one]
      choose x hx using he g
      exact ⟨fun i ↦ Matrix.of (x i), by ext; exact hx ..⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | smul c x hx => rw [map_smul]; exact Subalgebra.smul_mem _ hx _
  let g := (AlgEquiv.ofInjective emb ie).symm.toAlgHom.comp (f.codRestrict _ range)
  have injg : Injective g := by
    intro x y h
    exact inj (congrArg Subtype.val ((AlgEquiv.ofInjective emb ie).symm.injective h))
  let := Fintype.ofFinite G
  have dim : finrank K K[G] = finrank K (blocks K d) := by
    simpa only [Module.finrank_eq_card_basis (basis G _), blocks,
      Module.finrank_pi_fintype, Module.finrank_matrix, Module.finrank_self] using
      e.toLinearEquiv.finrank_eq
  exact ⟨AlgEquiv.ofBijective g ⟨injg,
    (g.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp injg⟩⟩

private lemma enough_split [Finite G] :
    ∃ s : Finset qbar, ∀ {K : Type} [Field K] (φ : K →+* qbar),
      (∀ a ∈ s, a ∈ Set.range φ) → Split G K := by
  classical
  let := Fintype.ofFinite G
  obtain ⟨n,d,nz,⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed
    qbar (MonoidAlgebra (↥qbar) G)
  let j (p : G × (Σ i, Fin (d i) × Fin (d i))) :=
    e (single p.1 1) p.2.1 p.2.2.1 p.2.2.2
  refine ⟨Finset.univ.image j, ?_⟩
  intro K _ φ hf
  let := φ.toAlgebra
  refine ⟨n,d,fun i ↦ Nat.pos_of_ne_zero (nz i).out, descend e (fun g i x y ↦ ?_)⟩
  exact hf _ (Finset.mem_image.mpr ⟨(g, ⟨i, x, y⟩), Finset.mem_univ _, rfl⟩)

end

variable {A : Type} [CommRing A] [Algebra ℚ A]
  {C : PuncturedLineData A} {T : Torsor C.B G} {b : A →+* qbar}

open scoped TensorProduct

private lemma lower {z : Island C T b} (g : z.Good)
    (φ : K →+* qbar) (h : ∀ p ∈ z.lamp, p.1 ∈ Set.range φ) : z.Over φ := by
  obtain ⟨l,hl⟩ : ∃ l : List (K × T), l.map (Prod.map φ id) = z.lamp := by
    refine ⟨z.lamp.map (Prod.map (invFun φ) id), ?_⟩
    rw [List.map_map]
    refine Eq.trans ?_ (List.map_id z.lamp)
    apply List.map_congr_left
    intro p hp
    exact Prod.ext (invFun_eq (h p hp)) rfl
  refine ⟨l,hl, ?_⟩
  intro b' hb R _ σ x align
  let := φ.toAlgebra
  let := σ.toAlgebra
  let α : R →+* R ⊗[K] (↥qbar) := Algebra.TensorProduct.includeLeftRingHom
  let β : qbar →+* R ⊗[K] (↥qbar) := Algebra.TensorProduct.includeRight.toRingHom
  have comm (a : K) : β (φ a) = α (σ a) :=
    (Algebra.TensorProduct.includeRight.commutes a).trans
      (Algebra.TensorProduct.includeLeft.commutes a).symm
  have inj : Injective α := Algebra.TensorProduct.includeLeft_injective (S := K)
    (algebraMap K (↥qbar)).injective
  have up : LinesUp C T b false β (α.comp x) := by
    intro a _
    rw [← hb, RingHom.comp_apply, RingHom.comp_apply,
      ← RingHom.comp_apply x, align, RingHom.comp_apply, comm]
  have norm (y : T →+* R) : α (low σ y l) = z.test β (α.comp y) := by
    simp [low, Island.test, price, ← hl, map_list_sum, Function.comp_def, comm]
  constructor
  · rw [IsIdempotentElem]
    apply inj
    rw [map_mul, norm]
    exact g.idem up
  · intro r
    apply inj
    rw [norm, norm]
    exact g.stay up r

public theorem treasury : Treasury where
  split _ := enough_split
  over g _ _ φ h := lower g φ h

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
