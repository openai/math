module

public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.HeightCriterion
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.GaloisUltraproduct
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import Mathlib.FieldTheory.Fixed
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Constructing the witness

Build the fields E and L and marker for a finite family of functions
at a given evaluation. See `exists_witness` at the end of the file.
-/

namespace OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian

open Filter OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

section Stable

open IntermediateField

/-- Generate a stable subfield by conjugate embeddings and an element. -/
private lemma stable {U G : Type} [Field U] [CharZero U] [Group G] [Finite G]
    [MulSemiringAction G U] (θ : G → K →+* U)
    (hθ : ∀ g h x, g • θ h x = θ (g * h) x)
    (r : U) (hr : ∀ g : G, g • r = r)
    (B : Subfield U) (hθB : ∀ g x, θ g x ∈ B) (hrB : r ∈ B) :
    ∃ E : Subfield U, Algebra.EssFiniteType ℚ E ∧ IsInvariantSubfield G E ∧
      (∀ g x, θ g x ∈ E) ∧ r ∈ E ∧ E ≤ B := by
  let σ g := (θ g).toRatAlgHom
  let F := (⨆ g, (σ g).fieldRange) ⊔ adjoin ℚ {r}
  have hfg : F.FG := by
    refine fg_sup (fg_iSup fun g => ?_) (fg_adjoin_of_finite (Set.finite_singleton r))
    rw [← essFiniteType_iff]
    let e : K ≃ₐ[ℚ] (σ g).fieldRange := AlgEquiv.ofInjectiveField (σ g)
    exact Algebra.EssFiniteType.of_surjective e.toAlgHom e.surjective
  let E := F.toSubfield
  have hθE g x : θ g x ∈ E := by
    have : (σ g).fieldRange ≤ F := (le_iSup (fun g => (σ g).fieldRange) g).trans le_sup_left
    exact this ⟨x, rfl⟩
  have hrE : r ∈ E := by
    have : adjoin ℚ {r} ≤ F := le_sup_right
    exact this (subset_adjoin _ _ rfl)
  have least (C : Subfield U) (h : ∀ g x, θ g x ∈ C) (hc : r ∈ C) : E ≤ C := by
    have hq (q : ℚ) : algebraMap ℚ U q ∈ C := by
      change (q : U) ∈ C
      rw [← map_ratCast C.subtype]
      exact (q : C).property
    change F ≤ C.toIntermediateField hq
    refine sup_le (iSup_le fun g => ?_)
      (adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hc))
    rintro _ ⟨x, rfl⟩
    exact h _ _
  refine ⟨E, essFiniteType_iff.mpr hfg, ⟨?_⟩, hθE, hrE, least B hθB hrB⟩
  intro g y hy
  refine least (E.comap (MulSemiringAction.toRingHom G U g)) ?_ ?_ hy
  · intro h x
    change g • θ h x ∈ E
    rw [hθ]
    apply hθE
  · change g • r ∈ E
    rw [hr]
    exact hrE

end Stable

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ} {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]
local notation "U" => Ultrafield u N

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) :
    ∃ r : ι → ℕ, (∀ i, 0 < r i) ∧ (∀ i, Marks (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h := by
  classical
  let := Fintype.ofFinite G
  let := Fintype.ofFinite I
  have hb a : Ultrafield.mk (fun i => tests (x i) a) ∈ Ultrafield.bddHeight h := by
    rcases a with (⟨g, j⟩ | ⟨g, g', j⟩)
    · exact hx g j
    · change Ultrafield.mk ((fun i => x i g j) - fun i => x i g' j) ∈ _
      rw [map_sub]
      exact sub_mem (hx _ _) (hx _ _)
  choose C hC using fun a => Ultrafield.mk_mem_bddHeight.mp (hb a)
  choose r hr hm hh using fun i => exists_marker (tests (x i))
  refine ⟨r, hr, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨d * (2 * ∑ a, C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC] with i hi
  refine (hh i).trans ?_
  rw [mul_assoc, mul_assoc, Finset.sum_mul]
  refine mul_le_mul (Nat.cast_le.mpr (hd i))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => hi a) (by norm_num))
    ?_ (Nat.cast_nonneg _)
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => height_nonneg _)

variable {F : ι → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)]
  {eval : K → ∀ i, F i}

private noncomputable def ultrahom (heval : IsEval u eval) : K →+* Ultrafield u F where
  toFun x := Ultrafield.mk (eval x)
  map_one' := (Ultrafield.mk_eq_mk (y := 1) |>.mpr heval.one).trans (map_one _)
  map_zero' := Ultrafield.mk_eq_zero.mpr heval.zero
  map_add' x y :=
    (Ultrafield.mk_eq_mk (y := eval x + eval y) |>.mpr (heval.add x y)).trans (map_add ..)
  map_mul' x y :=
    (Ultrafield.mk_eq_mk (y := eval x * eval y) |>.mpr (heval.mul x y)).trans (map_mul ..)

variable (eval H)

private lemma of_data (x : I → K)
    (S : Symmetry u N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* U) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →+* N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ι → ℕ) (r_pos : ∀ i, 0 < r i)
    (marks : ∀ i, Marks (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => (r i : N i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness u eval H x) := by
  let t : U := Ultrafield.mk (fun i => (r i : N i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, map_natCast]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
    r_pos := r_pos
    marks := marks
    E := E
    φ := E.subtype
    small z := Ultrafield.mem_bddHeight.mp (hE z.property)
    θ g := (θ g).codRestrict E (hθE g)
    smul_θ g h z := Subtype.ext (hθ g h z)
    rep_θ := rep
    rel_inv := ?_
    L := L
    fixed z := ⟨fun hz => ⟨⟨z, hz⟩, rfl⟩, by rintro ⟨y, rfl⟩; exact y.property⟩
    rat := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map (emb g) a = Ultrafield.map (emb g) a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      simpa only [Ultrafield.map_mk, rep] using hh (Ultrafield.mk (eval y))
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Rat.castHom (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩

variable {eval H} [Finite I]

private lemma of_closure [∀ i, IsGalois ℚ (N i)] (e : ∀ i, F i →+* N i)
    {d : ℕ} (hd : ∀ i, Module.finrank ℚ (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u N hd
  let θ₀ := (Ultrafield.map e).comp (ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G U g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map e (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hr, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hr hm hrB

/-- Given the hypotheses on a specialization from `BoundedDegreeJacobianBound`,
and a finite family of functions, we can realize `Witness` data
(via ultraproducts and normal closures). -/
public lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank ℚ (F i) ≤ d)
    (h : Tendsto H u atTop) (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))

end OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
