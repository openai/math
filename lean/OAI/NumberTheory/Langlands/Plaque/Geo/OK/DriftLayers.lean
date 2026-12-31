module

public import OAI.NumberTheory.Langlands.Plaque.Geo.GeoLayers
import OAI.NumberTheory.Langlands.Tiling

/-!
# Layers robust under a small common left translation

Compared to `OK.variable_layers`, we need uniformity over translates of the
net. Split the footprint using an intermediate scale and a first application
of layering. Within one layer, fine conflicts after a small translation
imply fine conflicts without translation: distinct intermediate centers have
disjoint shadows even after this error, and about one intermediate center
any conflict uses *exactly* aligned offset (isotropy discreteness).
-/

open Set Filter Topology
open scoped Pointwise

namespace OAI.NumberTheory.Langlands.Plaque.Geo.OK

open Topology.Langlands

variable {J D H : Type} [Group J] [MulAction Jᵐᵒᵖ D]
  [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace J] [TopologicalSpace D] [Group H] [TopologicalSpace H]
  {G : Geo J D H} {K : Subgroup J} (ok : G.OK)
  [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
  [SecondCountableTopology J] [BorelSpace J]
  [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [BorelSpace H]
  {n : ℕ} {C : CubeChart H n}

set_option linter.unusedSectionVars false

include ok

lemma horizontal_open (d : D) :
    IsOpen {z : G.Frame × G.Frame | G.view d z.1 = G.view d z.2 → z.1.1 = z.2.1} := by
  let := ok.topGroup
  have op : IsOpen {f : G.Frame | G.view d f = d → f.1 = 1} := by
    rw [isOpen_iff_mem_nhds]
    intro f hf
    by_cases h : G.view d f = d
    · have := ok.open_reads.preimage
        (show Continuous (fun g : G.Frame ↦ (d,g,f)) by fun_prop)
      filter_upwards [this.mem_nhds (x := f) (fun _ => rfl)] with g hg hg'
      exact (congrArg Prod.fst (hg (hg'.trans h.symm))).trans (hf h)
    · have := (isClosed_eq (ok.continuous_view d) (continuous_const (y := d))).isOpen_compl
      filter_upwards [this.mem_nhds h] with g hg hg' using absurd hg' hg
  convert op.preimage
    (show Continuous (fun z : G.Frame × G.Frame ↦ z.1 * z.2⁻¹) by fun_prop) using 1
  ext ⟨f,g⟩
  change (_ → _) ↔ (G.view d (f*g⁻¹) = d → f.1*g.1⁻¹ = 1)
  refine imp_congr ?_ mul_inv_eq_one.symm
  change (G.view d f = G.view d g) ↔ _
  constructor
  · intro h
    rw [← ok.act, h, ok.act, mul_inv_cancel, ok.view_one]
  · intro h
    simpa [ok.act] using congrArg (G.view · g) h

lemma horizontal_tube (d : D) {T : Set J} (hT : IsCompact T)
    {L : Set H} (hL : IsCompact L) :
    ∃ U ∈ 𝓝 (1:H), ∀ u ∈ L, ∀ f g : G.Frame, f.2.1 ∈ T → g.2.1 ∈ T →
      u⁻¹ * f.1 ∈ U → u⁻¹ * g.1 ∈ U →
      G.view d f = G.view d g → f.1 = g.1 := by
  let := ok.compact
  have hV := hT.prod (isCompact_univ (X := G.V))
  let z (p : (H × (J × G.V) × (J × G.V)) × H × H) : G.Frame × G.Frame :=
    ((p.1.1 * p.2.1, p.1.2.1),(p.1.1 * p.2.2,p.1.2.2))
  obtain ⟨U,hU,H⟩ := widen (y := (1:H)) (hL.prod (hV.prod hV))
    ((ok.horizontal_open d).preimage (show Continuous z by unfold z; fun_prop))
    (fun _ _ _ => rfl)
  refine ⟨U,hU,?_⟩
  rintro u hu ⟨f,F⟩ ⟨g,G'⟩ hF hG hf hg
  have := H (u,F,G') ⟨hu,⟨hF,trivial⟩,hG,trivial⟩ _ hf _ hg
  change G.view d (u*(u⁻¹*f),F) = G.view d (u*(u⁻¹*g),G') → u*(u⁻¹*f) = u*(u⁻¹*g) at this
  simpa using this

omit ok in
lemma scale {w : ℝ} (hw : 0 < w) : Tendsto (w * ·) (𝓝[>] 0) (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, eventually_mem_nhdsWithin.mono (fun _ => mul_pos hw)⟩
  have h : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id'.mpr nhdsWithin_le_nhds
  simpa using h.const_mul w

omit ok in
public lemma perturbations (hc : C.Local) {L : Set H} (hL : IsCompact L) :
    ∀ᶠ r in 𝓝[>] 0, ∃ U ∈ 𝓝 (1:H),
      ∀ δ ∈ U, ∀ u ∈ L, ∀ x : H, u⁻¹*x ∈ C.cube r →
      ∀ f ∈ U, u⁻¹*(δ*x*f) ∈ C.cube (5*r) := by
  filter_upwards [self_mem_nhdsWithin, hc.recenter tendsto_id tendsto_id,
    hc.recenter (scale (show (0:ℝ) < 3 by norm_num)) tendsto_id]
    with r hr p q
  obtain ⟨W,hw,hwo,h1⟩ := mem_nhds_iff.mp (hc.cube_mem_nhds hr)
  obtain ⟨U,hU,H⟩ := widen (y := (1:H)) hL
    (hwo.preimage
      (show Continuous (fun z : H × H × H ↦ z.1⁻¹ * z.2.1 * z.1) by fun_prop))
    (by simpa using fun _ _ => h1)
  refine ⟨U ∩ C.cube r, inter_mem hU (hc.cube_mem_nhds hr), ?_⟩
  intro δ hδ u hu x hx f hf
  have hd' : u⁻¹ * δ * u ∈ C.cube r := hw (H u hu δ hδ.1 δ hδ.1)
  rw [show 5*r = 3*r + 2*r by ring]
  refine q.2 ⟨u⁻¹*(δ*x), ?_, _, Or.inl hf.2, mul_assoc ..⟩
  rw [show 3*r = r + 2*r by ring]
  exact p.2 ⟨_,hd',_,Or.inl hx, by simp [mul_assoc]⟩

lemma view_shift (d : D) (x : H) (f : G.Frame) :
    G.view (G.shift d x) f = G.view d (x*f.1,f.2) := by
  rw [← ok.as_shift, ok.act]
  congr 1
  exact Prod.ext rfl (one_mul _)

lemma shadow_base {d : D} {B : Set H} {T : Set J} {u x : H} (f : G.Frame)
    (hf : u⁻¹*(x*f.1) ∈ B) (hT : f.2.1 ∈ T) :
    G.view (G.shift d x) f ∈ G.shadow (G.shift d u) B T := by
  refine ⟨(u⁻¹*(x*f.1),f.2),⟨hf,hT,trivial⟩,?_⟩
  rw [ok.view_shift, ok.view_shift]
  simp

lemma common_move (d : D) (a b : H) (F F' : J × G.V)
    (h : G.view d (a,F) = G.view d (a,F')) :
    G.view d (b,F) = G.view d (b,F') := by
  have h' := congrArg (G.view · (a⁻¹*b,1)) h
  simpa [ok.act] using h'

lemma buckets (hc : C.OK G.ν) (hK : IsCO K) {T : Set J} (hT : IsCompact T) :
    ∃ N : ℕ, ∀ {P : G.Foot}, P.Reads K →
      ∃ U ∈ 𝓝 (1:H), ∃ A : Fin N → Set H,
        (∀ x ∈ closure (P.mask : Set H), ∃ i, x ∈ A i) ∧
        ∀ i, ∀ x ∈ A i, ∀ y ∈ A i, ∀ V ⊆ U, ∀ δ ∈ U,
          Disjoint (G.shadow (G.shift P.base x) V T) (G.shadow (G.shift P.base y) V T) →
          Disjoint (G.shadow (G.shift P.base (δ*x)) V T)
            (G.shadow (G.shift P.base (δ*y)) V T) := by
  have hp : (0:ℝ) < 5 := by norm_num
  obtain ⟨N,_,_,lay⟩ := ok.layers hc hK hT zero_lt_one hp
  refine ⟨N,?_⟩
  intro P hP
  have hL : IsCompact (closure (P.mask : Set H)) := P.mask.property.compact
  obtain ⟨W,hW,tube⟩ := ok.horizontal_tube P.base hT hL
  have small := ((scale hp).mono_right nhdsWithin_le_nhds).eventually
    (hc.near_cube (eventually_mem_set.mpr hW))
  obtain ⟨r,⟨U,hU,pert⟩,sm,l⟩ :=
    ((perturbations hc.toLocal hL).and (small.and (lay hP))).exists
  obtain ⟨s,sub,cov,_,sep⟩ := l _ Subset.rfl
  rw [one_mul] at cov
  refine ⟨U,hU,fun i => {x | ∃ u ∈ s i, u⁻¹*x ∈ C.cube r},cov,?_⟩
  rintro i x ⟨u,hu,hx⟩ y ⟨v,hv,hy⟩ V hV δ hδ dj
  rw [disjoint_left]
  rintro _ ⟨f,hf,rfl⟩ ⟨g,hg,e⟩
  have hf' := pert δ hδ u (sub i hu) x hx f.1 (hV hf.1)
  have hg' := pert δ hδ v (sub i hv) y hy g.1 (hV hg.1)
  obtain rfl : u = v := by
    by_contra ne
    have h := ok.shadow_base (d := P.base) g hg' hg.2.1
    rw [e] at h
    exact disjoint_left.mp (sep i hu hv ne) (ok.shadow_base f hf' hf.2.1) h
  rw [ok.view_shift, ok.view_shift] at e
  have eq : δ*y*g.1 = δ*x*f.1 :=
    tube u (sub i hu) (δ*y*g.1,g.2) (δ*x*f.1,f.2) hg.2.1 hf.2.1 (sm _ hg') (sm _ hf') e
  rw [eq] at e
  have eq' : y*g.1 = x*f.1 := mul_left_cancel (a := δ) (by simpa [mul_assoc] using eq)
  refine disjoint_left.mp dj ⟨f,hf,rfl⟩ ⟨g,hg,?_⟩
  rw [ok.view_shift, ok.view_shift, eq']
  exact ok.common_move _ _ _ _ _ e

omit ok in
lemma slots (k : ℕ) {M : ℝ} (hM : 0 < M) {u : ℝ} (hu : u ∈ Ioc 0 1)
    {N : ℕ} (h : (M+1) * (k+1:ℝ) ≤ N * u) :
    ∃ n : ℕ, M ≤ n * u ∧ Nonempty (Fin k × Fin n ↪ Fin N) := by
  let n := ⌈M/u⌉₊
  refine ⟨n, (div_le_iff₀ hu.1).mp (Nat.le_ceil _), ?_⟩
  rw [Function.Embedding.nonempty_iff_card_le]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have le : (n:ℝ) * u ≤ M+1 := by
    calc
      _ ≤ (M/u + 1)*u := mul_le_mul_of_nonneg_right
        (Nat.ceil_lt_add_one (div_nonneg hM.le hu.1.le)).le hu.1.le
      _ = M + u := by rw [add_mul, div_mul_cancel₀ _ hu.1.ne', one_mul]
      _ ≤ M+1 := by gcongr; exact hu.2
  have : (k:ℝ) * n ≤ N := by
    apply le_of_mul_le_mul_right _ hu.1
    rw [mul_assoc]
    refine le_trans ?_ h
    rw [mul_comm (M+1)]
    exact mul_le_mul (le_add_of_nonneg_right zero_le_one) le
      (mul_nonneg (by positivity) hu.1.le) (by positivity)
  exact_mod_cast this

/-- Nets on a footprint with layers non-interacting after any small left translation. -/
public theorem drift_layers (hc : C.OK G.ν) (hK : IsCO K) {T : Set J} (hT : IsCompact T)
    {b : ℝ} (hb : 0 < b) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {P : G.Foot}, P.Reads K → ∃ U ∈ 𝓝 (1:H),
      ∀ᶠ r in 𝓝[>] 0,
        ∀ {a : ℝ}, a ∈ Ioc 0 1 → ∀ {N : ℕ}, M ≤ N * a^n →
        ∀ A ⊆ closure (P.mask : Set H),
        ∃ Z : Fin N → Finset H,
          (∀ x ∈ A, ∃ i, ∃ y ∈ Z i, y⁻¹*x ∈ C.cube (a*r)) ∧
          ∀ i, (Z i : Set H) ⊆ A ∧
            ((Z i).card : ℝ) * r^n ≤ M ∧
            ∀ δ ∈ U, (Z i : Set H).PairwiseDisjoint
              (fun g => G.shadow (G.shift P.base (δ*g)) (C.cube (b*r)) T) := by
  classical
  obtain ⟨k,buckets⟩ := ok.buckets hc hK hT
  obtain ⟨M,hM,lay⟩ := ok.variable_layers hc hK hT hb
  have mm : M ≤ (M+1)*(k+1:ℝ) := by
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (by positivity)))
  refine ⟨_,hM.trans_le mm,?_⟩
  intro P hP
  obtain ⟨U,hU,B,cov,sep⟩ := buckets hP
  refine ⟨U,hU,?_⟩
  filter_upwards [lay hP, ((scale hb).mono_right nhdsWithin_le_nhds).eventually
    (hc.near_cube (eventually_mem_set.mpr hU))]
    with r l sm a ha N hN A hA
  obtain ⟨m,hm,⟨e⟩⟩ := slots k hM
    ⟨pow_pos ha.1 n,pow_le_one₀ ha.1.le ha.2⟩ hN
  choose z sub cover mass size dj using
    fun i => l ha hm (A ∩ B i) (inter_subset_left.trans hA)
  let Z := Function.extend e (Function.uncurry z) (fun _ => ∅)
  have eq i j : Z (e (i,j)) = z i j := e.injective.extend_apply _ _ (i,j)
  refine ⟨Z,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := cov x (hA hx)
    obtain ⟨j,hj⟩ := cover i x ⟨hx,hi⟩
    exact ⟨e (i,j), by rwa [eq]⟩
  · intro i
    by_cases h : i ∈ range e
    · obtain ⟨⟨i,j⟩,rfl⟩ := h
      rw [eq]
      exact ⟨(sub i j).trans inter_subset_left,(size i j).trans mm,fun δ hδ x hx y hy ne =>
        sep i _ (sub i j hx).2 _ (sub i j hy).2 _ (fun _ => sm _) δ hδ (dj i j hx hy ne)⟩
    · rw [show Z i = ∅ from Function.extend_apply' _ _ i h]
      simp [(hM.trans_le mm).le, Set.PairwiseDisjoint]

end OAI.NumberTheory.Langlands.Plaque.Geo.OK
