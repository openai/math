module

public import OAI.NumberTheory.Vojta.Unbounded.Transfer.LimitingCount
public import OAI.NumberTheory.Vojta.Unbounded.Transfer.MarkedPrimes
public import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.ConjugateSequences
import OAI.NumberTheory.Vojta.Unbounded.Transfer.ConjugateUltraproduct
import OAI.NumberTheory.Vojta.Unbounded.Transfer.NegligibleFieldCost
import all OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.WitnessExistence
import OAI.NumberTheory.Vojta.Geometry.Ultrafield.BoundedHeight
import Mathlib.FieldTheory.Fixed
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Basic

/-!
# Witness: packing up the conjugate sequences

`Witness` specifies an enlargement E of the function field K,
inside an ultraproduct of number fields N, with marker `t`.
A finite group acts; on its invariant field, evaluation lands
in the ultraproduct of base fields.

We build it for a finite family of functions at a given evaluation.
See `exists_witness` at the end of the file.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Transfer

open Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Vojta.Geometry
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (tests IsEval)

@[expose] public section

variable {ι K : Type} [Field K] {F : ι → Type} [∀ i, Field (F i)]
  (B : ι → Type) [∀ i, Field (B i)] [∀ i, NumberField (B i)] [∀ i, Algebra (B i) (F i)]

structure Witness (u : Ultrafilter ι) (eval : K → ∀ i, F i) (H : ι → ℝ)
    {I : Type} (x : I → K) where
  N : ι → Type
  [fieldN : ∀ i, Field (N i)]
  [nfN : ∀ i, NumberField (N i)]
  [algN : ∀ i, Algebra (B i) (N i)]
  G : Type
  [group : Group G]
  [fin : Fintype G]
  emb : G → ∀ i, F i →ₐ[B i] N i
  r : ∀ i, B i
  marks (i) : Marks (B i) (r i) (tests (fun g j => emb g i (eval (x j) i)))
  E : Type
  [fieldE : Field E]
  [charE : CharZero E]
  [fgE : Algebra.EssFiniteType ℚ E]
  [act : MulSemiringAction G E]
  φ : E →+* Ultrafield u N
  small (z : E) : ∃ C, ∀ᶠ i in u, height ((φ z).rep i) ≤ C * H i
  θ : G → K →+* E
  smul_θ (g h z) : g • θ h z = θ (g * h) z
  rep_θ (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = φ (θ g z)
  rel_inv (g z) : (∀ h : G, (∀ y, h • θ g y = θ g y) → h • z = z) →
    ∃ a : ∀ i, F i, Ultrafield.mk (fun i => emb g i (a i)) = φ z
  L : Type
  [fieldL : Field L]
  [charL : CharZero L]
  [alg : Algebra L E]
  [finite : FiniteDimensional L E]
  fixed (z : E) : (∀ g : G, g • z = z) ↔ z ∈ Set.range (algebraMap L E)
  baseSeq : InBase B φ (algebraMap L E)
  t : L
  marker : Ultrafield.mk (fun i => algebraMap (B i) (N i) (r i)) = φ (algebraMap L E t)

namespace Witness
attribute [instance] fieldN nfN algN group fin fieldE charE fgE act fieldL charL alg finite

end Witness

end -- public

variable {K : Type} [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K]

variable {ι I : Type} {u : Ultrafilter ι} {H : ι → ℝ}
  {B : ι → Type} [∀ i, Field (B i)] [∀ i, NumberField (B i)]
  {N : ι → Type}
  [∀ i, Field (N i)] [∀ i, NumberField (N i)]
  [∀ i, Algebra (B i) (N i)]
local notation "U" => Ultrafield u N

private lemma marking {G : Type} [Finite G] [Finite I] (x : ∀ i, G → I → N i)
    {h : Tendsto H u atTop}
    (hx : ∀ g j, Ultrafield.mk (fun i => x i g j) ∈ Ultrafield.bddHeight h)
    (hc : NegligibleFieldCost u H B)
    {d : ℕ} (hd : ∀ i, Module.finrank (B i) (N i) ≤ d) :
    ∃ r : ∀ i, B i, (∀ i, Marks (B i) (r i) (tests (x i))) ∧
      Ultrafield.mk (fun i => algebraMap (B i) (N i) (r i)) ∈ Ultrafield.bddHeight h := by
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
  choose r hm hh using fun i => exists_marker (B i) (tests (x i))
  refine ⟨r, hm, Ultrafield.mk_mem_bddHeight.mpr ⟨1 + d * (∑ a, 2 * C a), ?_⟩⟩
  filter_upwards [eventually_all.mpr hC, hc.fieldLoss zero_lt_one] with i hi hfee
  rw [height_map]
  refine (hh i).trans ?_
  rw [add_mul, mul_assoc, Finset.sum_mul]
  refine add_le_add hfee (mul_le_mul (Nat.cast_le.mpr (hd i))
    (Finset.sum_le_sum fun a _ => ?_) ?_ (Nat.cast_nonneg _))
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi a) (by norm_num)
  · exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (height_nonneg _)

variable {F : ι → Type} [∀ i, Field (F i)]
  [∀ i, Algebra (B i) (F i)] {eval : K → ∀ i, F i}

variable (eval H)

private lemma of_data (x : I → K)
    (S : Symmetry u B N) (h : Tendsto H u atTop)
    (θ : S.G → K →+* U) (hθ : ∀ g h z, g • θ h z = θ (g * h) z)
    (hB : ∀ g z, θ g z ∈ Ultrafield.bddHeight h)
    (emb : S.G → ∀ i, F i →ₐ[B i] N i)
    (rep : ∀ g z, Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z)
    (r : ∀ i, B i)
    (marks : ∀ i, Marks (B i) (r i) (tests (fun g j => emb g i (eval (x j) i))))
    (hrB : Ultrafield.mk (fun i => algebraMap (B i) (N i) (r i)) ∈ Ultrafield.bddHeight h) :
    Nonempty (Witness B u eval H x) := by
  let t : U := Ultrafield.mk (fun i => algebraMap (B i) (N i) (r i))
  have ht (g : S.G) : g • t = t := by simp only [t, S.smul_mk, AlgHom.commutes]
  obtain ⟨E, hfg, hact, hθE, htE, hE⟩ := ArithmeticJacobian.stable θ hθ t ht _ hB hrB
  let L := FixedPoints.subfield S.G (↥E)
  refine ⟨{
    N := N
    G := S.G
    emb := emb
    r := r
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
    baseSeq := ?_
    t := ⟨⟨t, htE⟩, fun g => Subtype.ext (ht g)⟩
    marker := rfl
  }⟩
  · intro g z hz
    let eg i := (emb g i).toRingHom
    have hi (h : S.G) (hh : ∀ a : Ultrafield u F,
        h • Ultrafield.map eg a = Ultrafield.map eg a) : h • z.val = z.val := by
      refine congrArg Subtype.val (hz h fun y => Subtype.ext ?_)
      change h • θ g y = θ g y
      specialize hh (Ultrafield.mk (eval y))
      rw [Ultrafield.map_mk] at hh
      rw [← rep]
      exact hh
    obtain ⟨a, ha⟩ := S.inv (emb g) z.val hi
    obtain ⟨b, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨b, (Ultrafield.map_mk _ _).symm.trans ha⟩
  · intro z
    obtain ⟨a, ha⟩ := S.inv (fun i => Algebra.ofId (B i) (N i)) z.val.val
      (fun g _ => congrArg Subtype.val (z.property g))
    obtain ⟨q, rfl⟩ := Ultrafield.mk_surjective a
    exact ⟨q, (Ultrafield.map_mk _ _).symm.trans ha⟩

variable {eval H} [∀ i, NumberField (F i)] [Finite I]

private lemma of_closure [∀ i, IsGalois (B i) (N i)] (e : ∀ i, F i →ₐ[B i] N i)
    {d : ℕ} (hd : ∀ i, Module.finrank (B i) (N i) ≤ d) (heval : IsEval u eval)
    (h : Tendsto H u atTop) (hc : NegligibleFieldCost u H B)
    (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness B u eval H x) := by
  obtain ⟨S⟩ := exists_symmetry u B N hd
  let θ₀ := (Ultrafield.map (fun i => (e i).toRingHom)).comp (ArithmeticJacobian.ultrahom heval)
  let θ g := (MulSemiringAction.toRingHom S.G U g).comp θ₀
  let emb g i := (S.rep g i).comp (e i)
  have rep (g z) : Ultrafield.mk (fun i => emb g i (eval z i)) = θ g z := by
    change _ = g • Ultrafield.map (fun i => (e i).toRingHom) (Ultrafield.mk (eval z))
    rw [Ultrafield.map_mk, S.smul_mk]
    rfl
  have hB (g z) : θ g z ∈ Ultrafield.bddHeight h := by
    simpa only [← rep, Ultrafield.mk_mem_bddHeight, height_map] using hb z
  obtain ⟨r, hm, hrB⟩ := marking (fun i g j => emb g i (eval (x j) i))
    (fun g j => (rep g (x j)).symm ▸ hB g (x j)) hc hd
  exact of_data _ _ x S h θ (fun g k z => (mul_smul g k (θ₀ z)).symm)
    hB emb rep r hm hrB

/-- Given the hypotheses on a specialization from `RelativeJac`,
and a finite family of functions, we can realize `Witness` data
(via ultraproducts and normal closures). -/
public lemma exists_witness (heval : IsEval u eval)
    (hd : ∃ d, ∀ i, Module.finrank (B i) (F i) ≤ d)
    (h : Tendsto H u atTop) (hc : NegligibleFieldCost u H B)
    (hb : ∀ z, ∃ C, ∀ᶠ i in u, height (eval z i) ≤ C * H i)
    (x : I → K) : Nonempty (Witness B u eval H x) := by
  obtain ⟨d, hd⟩ := hd
  let c i := (exists_closure (B i) (F i)).some
  refine of_closure (fun i => (c i).emb) (d := d ^ d) (fun i => ?_) heval h hc hb x
  exact (c i).bound.trans <| (Nat.pow_le_pow_left (hd i) _).trans
    (Nat.pow_le_pow_right (Module.finrank_pos.trans_le (hd i)) (hd i))

end OAI.NumberTheory.Vojta.Unbounded.Transfer
