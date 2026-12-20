module

public import OAI.NumberTheory.RankCircuits.LT.Base.Signal
import Mathlib.Topology.Algebra.Group.Units

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT
open XL Seed North Filter Topology
open scoped Classical

abbrev Parcel := Finset Nat.Primes
abbrev Ide (K : Type) [Field K] [NumberField K] := (Ade K)ˣ

variable {K : Type} [Field K] [NumberField K]

@[expose] def runs (S : Parcel) : Set Row
  | none => True
  | some p => p ∈ S

lemma runs_some {S : Parcel} {p : Nat.Primes} : some p ∈ runs S ↔ p ∈ S := Iff.rfl
lemma runs_none {S : Parcel} : none ∈ runs S := trivial

abbrev Trunk (S : Parcel) (K : Type) [Field K] [NumberField K] :=
  (r : runs S) → (B K r.1)ˣ

@[expose] def trunk (S : Parcel) : Ide K →* Trunk S K :=
  MonoidHom.pi (fun r => Ade.getU r.1)

/-- Tending to one in the rows runs S (including infinity). -/
@[expose] def head (S : Parcel) : Filter (Ide K) :=
  comap (trunk S) (𝓝 1)

variable {S : Parcel}

lemma tendsto_head {ι : Type*} {l : Filter ι} {f : ι → Ide K} :
    Tendsto f l (head S) ↔
      ∀ r ∈ runs S, Tendsto (fun i => Ade.getU r (f i)) l (𝓝 1) := by
  rw [head, tendsto_comap_iff, tendsto_pi_nhds]
  exact Subtype.forall

lemma head_get {r} (hr : r ∈ runs S) :
    Tendsto (Ade.getU r) (head (K := K) S) (𝓝 1) :=
  tendsto_head.mp tendsto_id _ hr

lemma head_none :
    Tendsto (Ade.getU none) (head (K := K) S) (𝓝 1) :=
  head_get runs_none

lemma head_some {p} (hp : p ∈ S) :
    Tendsto (Ade.getU (some p)) (head (K := K) S) (𝓝 1) :=
  head_get hp

lemma nhds_head : 𝓝 1 ≤ head (K := K) S := by
  rw [← tendsto_id', tendsto_head]
  intro r _
  simpa only [map_one, id_eq] using
    (show Continuous (Ade.getU r (K := K)) from Units.continuous_map
      (Ade.continuous_get r)).tendsto 1

lemma head_anti : Antitone (head (K := K)) := by
  intro S T h
  rw [← tendsto_id', tendsto_head]
  rintro (_|p) hp
  · exact head_none
  · exact head_some (h hp)

lemma tip_mul {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i * g i) l (head S) :=
  tendsto_head.mpr (fun r hr => by
    simpa only [map_mul, mul_one] using
      (tendsto_head.mp hf r hr).mul (tendsto_head.mp hg r hr))

lemma tip_div {ι : Type*} {l : Filter ι} {f g : ι → Ide K}
    (hf : Tendsto f l (head S)) (hg : Tendsto g l (head S)) :
    Tendsto (fun i => f i / g i) l (head S) := by
  simp_rw [tendsto_head, map_div] at *
  exact fun r hr => by simpa only [div_one] using (hf r hr).div' (hg r hr)

lemma trunk_P {p} (hp : p ∉ S) (v : Spot K (some p)) :
    trunk S v.P = 1 := by
  funext r
  have ne : r.val ≠ some p := fun e => hp (runs_some.mp (e ▸ r.prop))
  exact Units.ext (Ade.post_apply_of_ne ne _)

lemma tip {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    {x} (hx : trunk S x = 1) : P x := by
  obtain ⟨_,hu,hu'⟩ := h
  exact hu' (by simpa [hx] using mem_of_mem_nhds hu)

lemma tip_adj {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x) :
    ∀ᶠ x in head S, ∀ y, trunk S y = 1 → P (x / y) := by
  obtain ⟨u,hu,hu'⟩ := h
  refine ⟨u,hu, fun x hx y hy => hu' ?_⟩
  simpa only [Set.mem_preimage, map_div, hy, div_one]

/-- Weak approximation. -/
class Gust : Prop where
  dense {K : Type} [Field K] [NumberField K] (S : Parcel) :
    DenseRange (fun x : Kˣ => trunk S (Ade.diagU x))

variable [Gust]

lemma adjust {P : Ide K → Prop} (h : ∀ᶠ x in head S, P x)
    (x : Ide K) : ∃ a, P (x * Ade.diagU a) := by
  obtain ⟨u,hu,hu'⟩ := h
  let t := trunk S x
  have h : ∀ᶠ z in 𝓝 t⁻¹, t * z ∈ u :=
    tendsto_const_nhds.mul tendsto_id (by simpa)
  obtain ⟨_, h, a, rfl⟩ := mem_closure_iff_nhds.mp (Gust.dense S t⁻¹) _ h
  exact ⟨a, hu' (by simpa using h)⟩

/-- Correct by principals. -/
lemma correct {A : Type*} [CommMonoid A] (f : Ide K →* A)
    (near : ∀ᶠ a in comap Ade.diagU (head S), f (Ade.diagU a) = 1) :
    ∃ θ : Ide K →* A,
      (∀ a, θ (Ade.diagU a) = 1) ∧
      (∀ᶠ x in head S, θ x = f x) ∧
      Set.range θ ⊆ Set.range f := by
  obtain ⟨u, hu, kill⟩ := near
  obtain ⟨w, hw, b, hb, h⟩ := mem_prod_iff.mp (tip_div tendsto_fst tendsto_snd hu)
  obtain ⟨c,hc,d,hd,g⟩ := mem_prod_iff.mp (tip_mul tendsto_fst tendsto_snd hw)
  choose a ha using adjust (eventually_mem_set.mpr (inter_mem hb (inter_mem hc hd)))
  let θ (x : Ide K) := f (x * Ade.diagU (a x))
  have eq (x : Ide K) (z : Kˣ) (hz : x * Ade.diagU z ∈ w) :
      θ x = f (x * Ade.diagU z) := by
    have j : (x * Ade.diagU z) / (x * Ade.diagU (a x)) ∈ u :=
      h (a:=(_, _)) ⟨hz,(ha x).1⟩
    rw [mul_div_mul_left_eq_div, ← map_div] at j
    have s : f (Ade.diagU (z / a x)) = 1 := kill j
    unfold θ
    rw [← mul_one (f _), ← s, ← map_mul, map_div, mul_assoc,
      mul_div_cancel]
  have prin (y) : θ (Ade.diagU y) = 1 := by
    rw [eq _ y⁻¹, map_inv, mul_inv_cancel, map_one]
    simpa only [map_inv, mul_inv_cancel] using mem_of_mem_nhds (nhds_head hw)
  have mul (x y) : θ (x*y) = θ x * θ y := by
    rw [eq _ (a x * a y), map_mul Ade.diagU, mul_mul_mul_comm]
    · exact map_mul ..
    · rw [map_mul, mul_mul_mul_comm]
      exact g (a:=(_,_)) ⟨(ha x).2.1,(ha y).2.2⟩
  refine ⟨⟨⟨θ, by simpa using prin 1⟩, mul⟩, prin, ?_, ?_⟩
  · filter_upwards [hw] with x hx
    simpa using eq x 1 (by simpa)
  · rintro _ ⟨x,rfl⟩; exact ⟨_,rfl⟩
