module
public import OAI.NumberTheory.RankCircuits.LT.Base.IntU
public import OAI.NumberTheory.RankCircuits.LT.Base.Approx

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}

@[fun_prop] lemma Ade.continuous_getU (r : Row) : Continuous (getU r (K:=K)) :=
  Units.continuous_map (continuous_get _)

@[fun_prop] lemma Ade.continuous_postU (r : Row) : Continuous (postU r (K:=K)) :=
  Units.continuous_map (continuous_post _)

@[fun_prop] lemma Ade.continuous_mapU (f : K →+* L) : Continuous (mapU f) :=
  Units.continuous_map (continuous_map _)

@[fun_prop] lemma Place.continuous_readU (v : Place K) : Continuous v.readU :=
  Units.continuous_map v.continuous_read

@[fun_prop] lemma Place.continuous_postU (v : Place K) : Continuous v.postU :=
  Units.continuous_map v.continuous_post

@[fun_prop] lemma Spot.continuous_readU (v : Spot K r) : Continuous v.readU :=
  Units.continuous_map v.continuous_read

@[fun_prop] lemma Spot.continuous_postU (v : Spot K r) : Continuous v.postU :=
  Units.continuous_map v.continuous_post

@[fun_prop] lemma Spot.continuous_mapU {v : Spot K r} {w : Spot L r} (f : K →+* L)
    (h : w.under f = v) : Continuous (mapU f h) :=
  Units.continuous_map (continuous_map _ _)

@[fun_prop] lemma B.continuous_mapU (r : Row) (f : K →+* L) : Continuous (mapU r f) :=
  Units.continuous_map (continuous_map _ _)

variable {ι : Type*} {l : Filter ι}

lemma units_tendsto {M : Type*} [Monoid M] [TopologicalSpace M] {f : ι → Mˣ} {x : Mˣ} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun i => (f i).val) l (𝓝 x.val) ∧
      Tendsto (fun i => (f i)⁻¹.val) l (𝓝 x⁻¹.val) := by
  rw [Units.isEmbedding_embedProduct.tendsto_nhds_iff, nhds_prod_eq, tendsto_prod_iff',
    MulOpposite.opHomeomorph.symm.isEmbedding.tendsto_nhds_iff]
  rfl

namespace B

lemma tendstoU {f : ι → (B K r)ˣ} {x : (B K r)ˣ} :
    Tendsto f l (𝓝 x) ↔ ∀ v : Spot K r, Tendsto (fun i => v.readU (f i)) l (𝓝 (v.readU x)) := by
  simp only [units_tendsto, tendsto_spot, forall_and]
  rfl

lemma mkU (x : ∀ v : Spot K r, v.Fˣ) : ∃ y : (B K r)ˣ, ∀ v, v.readU y = x v := by
  obtain ⟨y,hy⟩ := spot_surjective (fun v => (x v).val)
  obtain ⟨z,hz⟩ := spot_surjective (fun v => (x v)⁻¹.val)
  have : y*z = 1 := ext_spot (by simp [hy,hz])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun v => Units.ext (hy v)⟩

end B
namespace Ade

lemma tendstoU {f : ι → (Ade K)ˣ} {x : (Ade K)ˣ} :
    Tendsto f l (𝓝 x) ↔
    (∀ r, Tendsto (fun i => getU r (f i)) l (𝓝 (getU r x))) ∧
      ∀ᶠ ir : ι × Row in l ×ˢ cofinite, getU ir.2 (f ir.1) ∈ B.intU K ir.2 := by
  simp only [units_tendsto, tendsto, forall_and, B.mem_intU, eventually_and]
  exact and_and_and_comm

lemma tendstoU_place {f : ι → (Ade K)ˣ} {x : (Ade K)ˣ} :
    Tendsto f l (𝓝 x) ↔
    (∀ v : Place K, Tendsto (fun i => v.readU (f i)) l (𝓝 (v.readU x))) ∧
      ∀ᶠ iv : ι × Place K in l ×ˢ cofinite, iv.2.readU (f iv.1) ∈ iv.2.intU := by
  simp only [units_tendsto, tendsto_place, forall_and, Place.intU, Spot.mem_intU, eventually_and]
  exact and_and_and_comm

lemma extU {x y : (Ade K)ˣ} (h : ∀ r, getU r x = getU r y) : x = y :=
  Units.ext (ext fun r => congrArg Units.val (h r))

lemma extU_place {x y : (Ade K)ˣ} (h : ∀ v : Place K, v.readU x = v.readU y) : x = y :=
  Units.ext (ext_place fun v => congrArg Units.val (h v))

lemma mkU (x : ∀ r, (B K r)ˣ) (h : ∀ᶠ r in cofinite, x r ∈ B.intU K r) :
    ∃ y : (Ade K)ˣ, ∀ r, getU r y = x r := by
  let y := mk (fun r => (x r).val) (h.mono fun _ hx => (B.mem_intU.mp hx).1)
  let z := mk (fun r => (x r)⁻¹.val) (h.mono fun _ hx => (B.mem_intU.mp hx).2)
  have : y*z = 1 := ext (by simp [y,z])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun _ => Units.ext (mk_apply ..)⟩

lemma mkU_place (x : ∀ v : Place K, v.Fˣ) (h : ∀ᶠ v in cofinite, x v ∈ v.intU) :
    ∃ y : (Ade K)ˣ, ∀ v, v.readU y = x v := by
  obtain ⟨y,hy⟩ := mk_place (fun v => (x v).val) (h.mono fun _ hx => (Spot.mem_intU.mp hx).1)
  obtain ⟨z,hz⟩ := mk_place (fun v => (x v)⁻¹.val) (h.mono fun _ hx => (Spot.mem_intU.mp hx).2)
  have : y*z = 1 := ext_place (by simp [hy,hz])
  exact ⟨⟨y,z,this,mul_comm z y |>.trans this⟩, fun v => Units.ext (hy v)⟩

lemma weakU (K : Type) [Field K] [NumberField K] :
    DenseRange (fun x : Kˣ => fun r => B.diagU r x) := by
  intro x
  let D (a : K) := fun r => B.diag r a
  let y := fun r => (x r).val
  let l := comap D (𝓝 y)
  have : l.NeBot := comap_neBot fun _ h => (weak K).mem_nhds h
  have hd := tendsto_pi_nhds.mp (show Tendsto D l (𝓝 y) from tendsto_comap)
  have h : ∀ᶠ a in l, a ≠ 0 := by
    filter_upwards [(hd none).eventually_ne (x none).ne_zero] with a ha
    rintro rfl
    exact ha (map_zero _)
  let g (a : K) : Kˣ := if ha : a ≠ 0 then Units.mk0 a ha else 1
  have ht : Tendsto (fun a => fun r => B.diagU r (g a)) l (𝓝 x) := by
    rw [tendsto_pi_nhds]
    intro r
    refine Units.isOpenEmbedding_val.isEmbedding.tendsto_nhds_iff.mpr ((hd r).congr' (h.mono ?_))
    intro a ha
    simp [D,g,B.diagU,ha]
  exact mem_closure_of_tendsto ht (Eventually.of_forall fun a => ⟨g a,rfl⟩)
