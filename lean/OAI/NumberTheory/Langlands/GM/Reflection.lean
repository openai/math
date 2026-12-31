module

public import OAI.NumberTheory.Langlands.Placed
public import Mathlib.LinearAlgebra.Semisimple
import OAI.NumberTheory.Langlands.CommonPower

/-!
# Compact conjugation and reflection of semisimple matrices
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GM

open LAG Set

variable {n : Type} [Fintype n] [DecidableEq n]
variable {G : Subgroup (Gl n ℂ)} {ι : Type} [Finite ι]

abbrev coreK (G : Subgroup (Gl n ℂ)) := (unitaryGrp n).subgroupOf G

def kOrbit (x : G) : Set G :=
  range (fun k : coreK G => k.val * x * k.val⁻¹)

theorem Placed.compact_kOrbit (p : Placed G) (x : G) : IsCompact (kOrbit x) := by
  let : CompactSpace (coreK G) := isCompact_iff_compactSpace.mp p.compactForm.isCompact
  exact isCompact_range (by fun_prop)

/-- The adjoint is a regular function on the set. -/
def Reflects (s : Set G) : Prop :=
  ∃ f : G → M n ℂ, Regular ℂ f ∧ ∀ x ∈ s, f x = star x.val.val

omit [DecidableEq n] in
/-- Span on a Z-dense set for a matrix tuple. -/
private theorem dense_span {T : Type} [Coord ℂ T]
    (f : T → ι → M n ℂ) (hf : ∀ i, Regular ℂ (fun t => f t i))
    {s : Set T} (hd : ZDense ℂ s) (t : T) :
    f t ∈ Submodule.span ℂ (f '' s) := by
  classical
  let := Fintype.ofFinite ι
  let := linearCoord ℂ (ι → M n ℂ)
  have hr : Regular ℂ f := by
    exact (regular_finset_sum_vector (s := Finset.univ) (fun i _ =>
      (hf i).linear (LinearMap.single ℂ (fun _ : ι => M n ℂ) i))).congr fun t => Finset.univ_sum_single (f t)
  refine zClosure_minimal ?_ ((zClosed_submodule ℂ (Submodule.span ℂ (f '' s))).preimage hr)
    (hd.mem_zClosure t)
  exact fun _ hx => Submodule.subset_span ⟨_,hx,rfl⟩

omit [Finite ι] in
private theorem reflects_of_span (y : ι → G)
    (hs : star (fun i => (y i).val.val) ∈
      Submodule.span ℂ (range fun z : ℤ => fun i => ((y i).val ^ z).val)) :
    Reflects (⋃ i, kOrbit (y i)) := by
  let P (m : ι → M n ℂ) := ∃ f : G → M n ℂ, Regular ℂ f ∧
    ∀ (i : ι) (k : G), f (k * y i * k⁻¹) = k.val.val * m i * k.val⁻¹.val
  have hp : P (star (fun i => (y i).val.val)) := by
    refine Submodule.span_induction (p := fun m _ => P m) ?_ ?_ ?_ ?_ hs
    · rintro _ ⟨z,rfl⟩
      have hr : Regular ℂ (fun g : G => g.val ^ z) := by
        cases z
        · exact regular_subtype_val.pow _
        · exact (regular_subtype_val.pow _).inv
      refine ⟨_,hr.units_val,fun i k => ?_⟩
      change ((k.val * (y i).val * k.val⁻¹)^z).val = _
      rw [conj_zpow]
      rfl
    · exact ⟨fun _ => 0, regular_const, by simp⟩
    · rintro _ _ _ _ ⟨f,hf,ef⟩ ⟨g,hg,eg⟩
      refine ⟨fun x => f x + g x, ?_, by simp [ef,eg,mul_add,add_mul]⟩
      exact regular_matrix_iff.mpr fun i j => (hf.matrix_elem i j).add (hg.matrix_elem i j)
    · rintro c _ _ ⟨f,hf,ef⟩
      exact ⟨_, (regular_const (y := c)).smul hf, by simp [ef]⟩
  obtain ⟨f,hf,e⟩ := hp
  refine ⟨f,hf,?_⟩
  intro x hx
  obtain ⟨i,k,rfl⟩ := mem_iUnion.mp hx
  rw [e]
  let a := k.val.val
  change a.val * star (y i).val.val * a⁻¹.val = (star (a * (y i).val * a⁻¹)).val
  have ha : star a = a⁻¹ := mem_unitaryGrp'.mp k.property
  rw [star_mul,star_mul,star_inv,ha,inv_inv,← mul_assoc]
  rfl

private theorem reflects_of_compact
    {T : Type} [Group T] [Coord ℂ T]
    {C : Subgroup T} (hc : ZDense ℂ (C : Set T))
    (r : ι → T →* G) (hr : ∀ i, Regular ℂ (r i))
    (hu : ∀ i, ∀ t ∈ C, r i t ∈ coreK G)
    (t : T) (ht : ZDense ℂ (range fun z : ℤ => t^z)) :
    Reflects (⋃ i, kOrbit (r i t)) := by
  apply reflects_of_span
  let f : T → ι → M n ℂ := fun a i => (r i a).val.val
  have hf (i : ι) : Regular ℂ (fun a => f a i) :=
    (regular_subtype_val.comp (hr i)).units_val
  let W := Submodule.span ℂ (range fun z : ℤ => fun i => ((r i t).val ^ z).val)
  change star (f t) ∈ W
  refine Submodule.span_induction (p := fun m _ => star m ∈ W)
    ?_ ?_ ?_ ?_ (dense_span f hf hc t)
  · rintro _ ⟨x,hx,rfl⟩
    have e : star (f x) = f x⁻¹ := funext fun i => by
      change (star (r i x).val).val = (r i x⁻¹).val.val
      rw [map_inv]
      exact congrArg Units.val (mem_unitaryGrp'.mp (hu i x hx))
    rw [e]
    refine Submodule.span_mono ?_ (dense_span f hf ht x⁻¹)
    rintro _ ⟨_,⟨z,rfl⟩,rfl⟩
    exact ⟨z,funext fun i => by simp [f]⟩
  · simp
  · intros; rw [star_add]; exact W.add_mem ‹_› ‹_›
  · intros; rw [star_smul]; exact W.smul_mem _ ‹_›

open Multiplicative

private theorem onepow (z : Multiplicative ℤ) :
    (ofAdd (1 : ℤ))^toAdd z = z := by
  apply toAdd.injective
  simp

private theorem semisimple_cyclic (X : FRep ℂ (Multiplicative ℤ))
    (h : Module.End.IsSemisimple (X.ρ (ofAdd 1))) :
    X.Semisimple := by
  refine (X.semisimple_iff_cyclic _ (fun y => ⟨toAdd y,?_⟩)).mpr h
  change X.ρu (ofAdd 1)^toAdd y = _
  rw [← map_zpow,onepow]

theorem Placed.reflection [CompactAPI] (p : Placed G)
    (x : ι → G) (hx : ∀ i, Module.End.IsSemisimple ((taut G).ρ (x i))) :
    ∃ y : ι → G, (∀ i, IsConj (x i) (y i)) ∧ Reflects (⋃ i, kOrbit (y i)) := by
  let : Affine ℂ G := p.closed.affine
  let f := zpowersHom _ x
  let T := zClosureGroup ℂ f.range
  let q : Multiplicative ℤ →* T := zClosureRestrict ℂ f
  have hd : ZDense ℂ (range q) := zDense_range_zClosureRestrict f
  let t := q (ofAdd 1)
  let r (i : ι) : T →* G := (Pi.evalMonoidHom _ i).comp T.subtype
  have hr (i) : Regular ℂ (r i) := regular_subtype_val.apply i
  have ht (i) : r i t = x i := by
    change (zpowersHom _ x (ofAdd 1)) i = x i
    simp
  have he : HasSemisimpleEmbedding ℂ T := by
    refine .of_pi (X := fun i => (taut G).comp (r i)) ?_ (fun i => ?_)
    · exact (CoordEmbedding.piMap (fun (_ : ι) => coordEmbedding_taut (G := G))).comp
        (CoordEmbedding.subgroup_subtype T)
    · apply (((taut_algebraic G).comp (r i) (hr i)).semisimple_comp_iff hd).mp
      refine semisimple_cyclic _ ?_
      change Module.End.IsSemisimple ((taut G).ρ (r i t))
      rw [ht]; exact hx i
  obtain ⟨C,hc⟩ := CompactAPI.exists_form he
  choose a ha using fun i => p.compactForm.conjugates (L := C.map (r i))
    (hc.isCompact.image (hr i).continuous)
  let r' (i) := (MulAut.conj (a i)).toMonoidHom.comp (r i)
  refine ⟨_,?_,reflects_of_compact hc.zDense r'
    (fun i => (regular_const.mul (hr i)).mul regular_const)
    (fun i z hz => ha i _ ⟨_,hz,rfl⟩) t ?_⟩
  · intro i
    exact isConj_iff.mpr ⟨a i, by rw [← ht]; rfl⟩
  · refine hd.mono (range_subset_iff.mpr fun z => ⟨toAdd z,?_⟩)
    change q (ofAdd 1)^toAdd z = _
    rw [← map_zpow,onepow]

end OAI.NumberTheory.Langlands.GM
