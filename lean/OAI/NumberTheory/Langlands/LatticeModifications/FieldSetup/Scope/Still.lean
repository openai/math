module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.LatticeModificationsWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
import OAI.NumberTheory.Langlands.LatticeModifications.J.Congruence
import OAI.NumberTheory.Langlands.LatticeModifications.Tack
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof

/-!
# Small marking stability, uniform across moving tags
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands

open Filter _root_.Topology Tags.String Coil _root_.OAI.NumberTheory.Langlands.Witt Fr

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

local notation "B" => Tag.z (pTag p)

lemma heavy_congr {j : l.J} {m : ℕ} (h : (J.gauge j).Near m) (t : ℝ) (e) :
    IntM t (((B ^ m)⁻¹).val • ((l.field.gauge j e).val - 1)) := by
  let f := CpUnram.resLift p
  let g := Witt.Frame.of (p := p.val) (R := Tilt p (Cp p))
  let φ := g.comp (Laurent.map (p := p.val) f)
  intro i k
  change IsInt t (((B ^ m)⁻¹).val *
    (φ ((J.gauge j e).val i k) - (1 : Matrix (Fin S.n) _ _) i k))
  have h₁ :
      φ ((J.gauge j e).val i k) - (1 : Matrix (Fin S.n) _ _) i k =
      φ (((Gauge.matrix (J.gauge j) - 1) e i k)) := by
    simp [Matrix.one_apply, apply_ite φ]
    rfl
  obtain ⟨w,hw⟩ := Laurent.fil_iff.mp (h e i k)
  rw [h₁, ← hw, Laurent.pz_natCast, map_mul,map_pow,map_natCast,← pTag_val,
    ← Units.val_pow_eq_pow_val, ← mul_assoc, ← Units.val_mul,inv_mul_cancel,
    Units.val_one,one_mul]
  simp only [φ,g,RingHom.comp_apply,Laurent.map_of,← Frame.algebraMap_eq]
  exact isInt_algebraMap _

public lemma Quake.still (q : l.Quake) {s} (x : q.String s)
    {d : ℝ} (hd : 0 < d) (H : ℝ) :
    ∀ᶠ j in 𝓝 (1 : l.J), ∀ z, TagSynch d z q.tag →
      let q' : l.Quake := {q with tag := z}
      ∀ y : q'.String s, Synch d x y → Synch H y (q'.shift j y) := by
  let X := q.plate 1 x
  obtain ⟨d₁,hd₁,hr⟩ := TagSynch.residual q.tag
  obtain ⟨n,d₂,hd₂,hc⟩ := X.exists_thick
  let t := min d (min d₁ d₂)
  have ht : 0 < t := lt_min hd (lt_min hd₁ hd₂)
  have td : t ≤ d := min_le_left ..
  replace hr := hr.mono (show t ≤ d₁ from (min_le_right ..).trans (min_le_left ..))
  replace hc := hc.mono_depth (show t ≤ d₂ from (min_le_right ..).trans (min_le_right ..))
  let U := max H 1
  obtain ⟨m,hm⟩ := Plate.uniform_cold p (l := l) ht n U
  have := J.haveValid
  filter_upwards [(J.isCO_congruence p l.ground.k S.n l.perm (m+m)).mem_nhds] with j hj z hz
  intro q' y hy
  let Y := q'.plate 1 y
  have hs : Y.Shallow t := by
    intro i
    have := (hz.mono td).trans hr i
    rw [← Tags.comap_depth, Ideal.mem_comap,map_sub] at this
    change (z i).z.val - _ ∈ _
    simp only [Tag.z_val]
    simp at this
    exact this
  have px := q.presents_plate 1 x
  have py := q'.presents_plate 1 y
  have cy : Y.Clear n t := Plate.clear_iff.mpr (fun e => by
    have hyx := (hy.mono td).lat (Fin.last _)
    rw [← px.vertex,← py.vertex] at hyx
    exact (Plate.clear_iff.mp hc e).both (Coset.Close.mate hyx e) (.refl _))
  refine Synch.mono (s := H) (t := U) ⟨?_,?_⟩ (le_max_left ..)
  · intro i
    rw [shift_lat,← py.vertex]
    have hU : 0 < U := zero_lt_one.trans_le (le_max_right ..)
    refine (Coset.close_iff_mate hU).mpr (fun e => ?_)
    change Mate U (Y.vertex i e) (l.field.gauge j e * _)
    refine mate_latch (hm py.realized hs cy i e) ?_ ?_
    · rw [← pow_add]
      exact heavy_congr hj.2 _ _
    · rw [← pow_add, ← Pi.inv_apply (l.field.gauge j), ← map_inv]
      exact heavy_congr ((J.congruence ..).inv_mem hj).2 _ _
  · intro i
    rw [shift_aux]; exact .refl ..


public lemma Quake.synch_whirl' (q : l.Quake) {s} {x : q.String s}
    {z} {y : ({q with tag := z} : l.Quake).String s} {d} (h : Synch d x y) (j : l.J) :
    Synch d (q.shift j x) (({q with tag := z} : l.Quake).shift j y) :=
  ⟨fun i => (h.lat i).smul (.refl ..), fun i => h.aux i⟩

public lemma Quake.local_shift (q : l.Quake) {s} (x : q.String s) (j₀) (H : ℝ) :
    ∀ᶠ j in 𝓝 j₀, Synch H (q.shift j₀ x) (q.shift j x) := by
  have h : Tendsto (fun j => j₀⁻¹ * j) (𝓝 j₀) (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := j₀⁻¹)).mul (@tendsto_id _ (𝓝 j₀))
  filter_upwards [h.eventually (q.still x zero_lt_one H)] with j hj
  simpa [← Quake.shift_mul] using q.synch_whirl' (hj _ (.refl _) x (.refl _)) j₀

public lemma Quake.compact_shift (q : l.Quake) {s} (x : q.String s)
    {K : Set l.J} (hk : IsCompact K) (H : ℝ) :
    ∃ t : Finset l.J, (t : Set _) ⊆ K ∧
      ∀ j ∈ K, ∃ i ∈ t, Synch H (q.shift i x) (q.shift j x) := by
  obtain ⟨t,ht,hs⟩ := hk.elim_nhds_subcover _ (fun i _ => q.local_shift x i H)
  refine ⟨t, fun _ hi => ht _ hi, fun j hj => ?_⟩
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (hs hj)
  exact ⟨i,hi,h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
