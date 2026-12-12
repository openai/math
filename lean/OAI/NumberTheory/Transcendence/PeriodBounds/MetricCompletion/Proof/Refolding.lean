module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.LabelPermutations
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Similarity

/-!
# Refolding the Arena

Basic fields; solution side.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput.Record

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Reel
open scoped Alphabet
open Topology

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)] [NegligiblePermutation]
variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]
variable {F} (r : F.Record)
variable {X Y : Type}

lemma flare_ready : r.A.FlagInterpolation where
  lookup x l j f := by
    have := r.A.alphabet x
    rw [← r.dist_embed, r.embed_run, r.embed_pack, r.embed_anchor]
    conv_rhs =>
      rw [← r.dist_embed, r.embed_run, r.embed_pack, r.embed_anchor]
    exact F.lookup_beam l (r.embed x) j f

variable (n : ℕ)

section
variable [Alphabet X]

omit [NegligiblePermutation] [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

variable (F X) in
lemma send_beam (t : ℝ) :
    emit (F.born X n) (((F.beamLine X).pack (F.beamLine X)) t) = F.beamLine X t :=
  (F.paint_beam X n t).emit_dup _

variable (F X) in
lemma ratio_emit (p q : F.room (F.old X ◇ F.old X)) :
    dist (emit (F.born X n) p) (emit (F.born X n) q) = (√2)⁻¹ * dist p q := by
  rw [dist_emit, div_eq_inv_mul]

end

lemma can_seek [Alphabet X] (p : F.room (F.old X ◇ F.old X)) :
    emit (F.born X n) p ∈ (F.beamLine X).parallel ↔ p ∈ Set.range r.pair := by
  rw [r.range_pair X X]
  exact Ratio.parallel_iff (ratio_emit F X n) (send_beam F X n) (by positivity) p

def send (x : r.A (X × X)) : r.A X :=
  letI := (Arena.alphabets x).1
  r.seek ((r.can_seek n (r.pair x)).mpr (Set.mem_range_self _))

lemma embed_send [Alphabet X] (x : r.A (X × X)) :
    r.embed (r.send n x) = emit (F.born X n) (r.pair x) :=
  r.embed_seek _

lemma bijective : Function.Bijective (r.send (X := X) n) := by
  constructor
  · intro x y h
    have := (Arena.alphabets x).1
    have e := congrArg r.embed h
    rw [r.embed_send, r.embed_send] at e
    exact r.isometry_pair.injective ((emit _).injective e)
  · intro y
    have := r.A.alphabet y
    obtain ⟨p,hp⟩ := (emit (F.born X n)).surjective (r.embed y)
    obtain ⟨x,rfl⟩ := (r.can_seek n p).mp (hp.symm ▸ r.parallel y)
    exact ⟨x,r.embed_injective ((r.embed_send n x).trans hp)⟩

def fan : r.A (X × X) ≃ r.A X :=
  Equiv.ofBijective _ (r.bijective n)

lemma embed_fan [Alphabet X] (x : r.A (X × X)) :
    r.embed (r.fan n x) = emit (F.born X n) (r.pair x) :=
  r.embed_send n x

lemma dist_fan (x y : r.A (X × X)) :
    dist (r.fan n x) (r.fan n y) = dist x y / √2 := by
  have := (Arena.alphabets x).1
  rw [← r.dist_embed, r.embed_fan, r.embed_fan, dist_emit, r.isometry_pair.dist_eq]

omit [OperatorBounds] [Stabilize.{1,1}] [Digit] [NegligiblePermutation] in
private lemma wet_empty {X Y : Type 1} [MetricSpace X] [MetricSpace Y] [WSpace X] [WSpace Y]
    [IsEmpty X] (f : X → Y) : WMap f where
  continuous := continuous_of_discreteTopology
  map u := isEmptyElim (u 1)

lemma wMap_fan : WMap (r.fan (X := X) n) := by
  rcases isEmpty_or_nonempty (r.A (X × X)) with _ | ⟨⟨x⟩⟩
  · exact wet_empty _
  have := (Arena.alphabets x).1
  apply r.reflect_wMap
  rw [show r.embed ∘ r.fan n = emit (F.born X n) ∘ r.pair from funext (r.embed_fan n)]
  exact (wMap_emit _).comp r.wMap_pair

lemma wMap_fan_symm : WMap (r.fan (X := X) n).symm := by
  rcases isEmpty_or_nonempty (r.A X) with _ | ⟨⟨x⟩⟩
  · exact wet_empty _
  have := r.A.alphabet x
  apply r.reflect_wMap
  have e : r.embed ∘ (r.fan n).symm = run (F.oldZip X X) ∘
      (emit (F.born X n)).symm ∘ r.embed := by
    funext y
    obtain ⟨z,rfl⟩ := (r.fan n).surjective y
    simp only [Function.comp_apply, r.embed_fan, Equiv.symm_apply_apply, r.zip_pair]
  rw [e]
  exact (PreservesInterpolation.wMap_run _).comp ((wMap_emit_symm _).comp r.wMap_embed)

lemma tendsto_fan (x : r.A X) :
    Tendsto (fun n => r.fan n (x ⊠ x)) atTop (𝓝 x) := by
  have := r.A.alphabet x
  rw [Metric.tendsto_nhds]
  intro ε h
  filter_upwards [emit_late (r.embed x) h] with m hm
  rw [← r.dist_embed, r.embed_fan, r.pair_pack]
  exact hm _

variable (X) in
lemma fan_anchor [Alphabet X] (s : ℝ) :
    r.fan n (r.A.anchor (X × X) s) = r.A.anchor X s := by
  apply r.embed_injective
  rw [r.embed_fan, r.A.anchor_prod, r.pair_pack, r.embed_anchor]
  exact send_beam F X n s

lemma fan_read [Alphabet X] (f : X → Y) (s : ℝ) :
    r.fan n (r.A.read f s ⊠ r.A.read f s) = r.A.read f s := by
  apply r.embed_injective
  rw [r.embed_fan, r.pair_pack]
  exact (r.paint_read n f s).emit_dup _

lemma length_fan (x : r.A (X × X)) :
    r.A.length (r.fan n x) = r.A.length x / 2 := by
  have := (Arena.alphabets x).1
  have h : ∀ u v : r.A (X × X), dist (r.fan n u) (r.fan n v) = (√2)⁻¹ * dist u v :=
    fun _ _ => by rw [r.dist_fan, div_eq_inv_mul]
  rw [r.A.length_def, r.A.length_def,
    Ratio.bus_pos (r := r.A.anchorLine (X × X)) (s := r.A.anchorLine X) h (r.fan_anchor X n),
    inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput.Record
