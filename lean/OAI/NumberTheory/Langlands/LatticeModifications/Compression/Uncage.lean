module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.JointHeat
public import OAI.NumberTheory.Langlands.EN.CanvasBasic
import OAI.NumberTheory.Langlands.EN.HeatSplitClosure
import OAI.NumberTheory.Langlands.EntropySplit
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles

/-!
# Uncaging a catalyst

An exact joint-heating rule for certain inputs X. Suppose that after
a relabeling of the message controlled by catalyst (call this the
cage gate), X is a product with cold catalyst; moreover if that
catalyst were hot, the gate would act trivially. Then joint heating
to full duration gives exactly the independent hot catalyst and
the other factor cooled in the noise letter. We don't need estimates
on X or its deficits here.

We also apply this when the remaining factor is approximately of
the following form: target on message, hot on noise relabeled
under control of message.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression
open EN Lab

variable {H : Geo finiteKit} {A N M : Lab finiteKit} {T : ℝ}

/-- An uncaging verification via two canvas identities. -/
structure Uncage (T : ℝ) (X : State H ((A.prod N).prod M)) (Y : State H (N.prod M))
    (f : A → Gate M M) : Prop where
  cold : tile id X =
    tile (fun i => i.1.1) (0 : State H A) *
      tile (fun i => (i.1.2, f i.1.1 i.2)) Y
  hot :
    tile (fun i : (A.prod N).prod M => i.1.1) (anchor H A T) *
      tile (fun i => (i.1.2, f i.1.1 i.2)) Y =
    tile (fun i => i.1.1) (anchor H A T) * tile (fun i => (i.1.2, i.2)) Y

namespace Uncage

private lemma tile_ctrl [Control H] {I : Type*} {x : State H A} {t}
    (low : LowAll x t) (f : A → Gate M M) (a : I → A) (m : I → M) :
    tile a x * tile m (anchor H M t) =
      tile a x * tile (fun i => f (a i) (m i)) (anchor H M t) := by
  let e : Gate (A.prod M) (A.prod M) :=
    ⟨⟨fun i => (i.1, f i.1 i.2), fun i => (i.1, (f i.1).symm i.2),
      fun _ => Prod.ext rfl (Gate.symm_apply_apply ..),
      fun _ => Prod.ext rfl (Gate.apply_symm_apply ..)⟩, trivial⟩
  exact tile_eq_tile.mpr ⟨e, fun _ => rfl, low.control _ (fun _ => rfl)⟩

private def cage (f : A → Gate M M) :
    Gate ((A.prod N).prod M) (A.prod (N.prod M)) :=
  ⟨⟨fun i => (i.1.1, i.1.2, f i.1.1 i.2), fun i => ((i.1, i.2.1), (f i.1).symm i.2.2),
    fun _ => Prod.ext rfl (Gate.symm_apply_apply ..),
    fun _ => Prod.ext rfl (Prod.ext rfl (Gate.apply_symm_apply ..))⟩, trivial⟩

private abbrev ν (H : Geo finiteKit) (N M : Lab finiteKit) := coolDir H (.fst N M)


variable [Control H]

private lemma push_cage (f : A → Gate M M) (x : State H A) (low : LowAll x 0)
    (n : State H N) :
    push (cage f) ((x ⊗ₑ n) ⊗ₑ 0) = (x ⊗ₑ n ⊗ₑ 0) := by
  let a (i : (A.prod N).prod M) := i.1.1
  let m (i : (A.prod N).prod M) := i.2
  let b (i : (A.prod N).prod M) := i.1.2
  rw [←tile_iff_push]
  have h := tile_ctrl low f a m
  rw [anchor_zero] at h
  change tile a x * tile b n * tile m 0 =
    tile a x * (tile b n * tile (fun i => f (a i) (m i)) 0)
  rw [mul_right_comm, h, mul_right_comm, mul_assoc]

private lemma sends_joint (f : A → Gate M M) :
    SendsDir (cage f) (joint H A N M)
      (tensDir (thermalDir H A 1) (ν H N M)) := by
  intro t ht
  rw [joint_spec _ _ _ _ ht, tensDir_zero_ray _ _ ht, thermalDir_ray _ _ _ ht,
    mul_one, zero_warm, ν, coolDir_ray _ _ ht, readLine_fst]
  exact push_cage _ _ ((lowAll_anchor _ _ _).mono ht) _

private lemma sends_noise (f : A → Gate M M) :
    SendsDir (cage f) (coolDir H (noisePiece A N M)) (tensDir 0 (ν H N M)) := by
  intro t ht
  rw [coolDir_ray _ _ ht, noisePiece, readLine_comp, readLine_snd,
    tensDir_zero_ray _ _ ht, Tits.zero_ray, ν, coolDir_ray _ _ ht, readLine_fst]
  change push _ (push (Gate.refl _) _) = _
  erw [push_refl]
  exact push_cage _ _ (lowAll_zero _ _) _

variable {X : State H ((A.prod N).prod M)} {Y : State H (N.prod M)}
  {f : A → Gate M M} (h : Uncage T X Y f)
include h

lemma ray (ht : 0 ≤ T) :
    push (.assoc A N M) ((joint ..).ray X T) =
      anchor H A T ⊗ₑ cool (.fst ..) Y T := by
  have hc : push (cage f) X = 0 ⊗ₑ Y := (tile_iff_push ..).mp h.cold
  have hh : push (cage f).symm (anchor H A T ⊗ₑ Y) =
      push (Gate.assoc A N M).symm (anchor H A T ⊗ₑ Y) := by
    rw [←tile_id_eq, tile_gate, tile_gate];exact h.hot
  let θ := coolDir H (noisePiece A N M)
  have hi : (joint ..).ray X T =
      θ.ray (push (cage f).symm (anchor H A T ⊗ₑ Y)) T := by
    apply push_injective (cage f)
    rw [(sends_joint _).ray, (sends_noise _).ray, hc, push_push_symm,
      tensDir_ray, tensDir_ray, thermalDir_ray _ _ _ ht, mul_one, zero_warm, Tits.zero_ray]
  have hs : SendsDir (.assoc A N M) θ (tensDir 0 (ν H N M)) := sends_noise (fun _ => .refl _)
  rw [hi, hh, hs.ray, push_push_symm, tensDir_ray, Tits.zero_ray]
  rfl

lemma deficit_eq :
    deficit T X = T * rate H N - (coolDir H (.fst ..)).busemann 0 Y := by
  have hc : push (cage f) X = 0 ⊗ₑ Y := (tile_iff_push ..).mp h.cold
  rw [deficit, ←(sends_joint f).busemann, hc, busemann_tensDir, Tits.busemann_self, zero_add]

omit h in
private lemma gate_sends {e : Gate (N.prod M) (N.prod M)} (he : ∀ i, (e i).2=i.2) :
    SendsDir e (ν H N M) (ν H N M) := by
  intro t ht
  rw [ν, coolDir_ray _ _ ht, readLine_fst]
  have : LowAll (0 : State H M) (-t) := (lowAll_zero _ _).mono (by linarith)
  apply push_injective (.swap N M)
  rw [push_swap]
  have hh := this.control_self ((Gate.swap M N).trans (e.trans (.swap _ _))) (fun _ => he _)
  rw [push_trans, push_trans, push_swap] at hh
  exact hh



omit h in
private lemma cooled {e : Gate (N.prod M) (N.prod M)} (he : ∀ i, (e i).2=i.2)
    (ht : 0 ≤ T) {P : State H M} (low : LowAll P 0) :
    cool (.fst ..) (push e (anchor H N T ⊗ₑ P)) T = 0 ⊗ₑ P := by
  change (ν H N M).ray _ _ = _
  rw [←(gate_sends he).ray, ν, coolDir_fst, tensDir_ray,
    thermalDir_ray _ _ _ ht, warm_anchor, mul_neg_one, add_neg_cancel, Tits.zero_ray]
  apply push_injective (.swap N M)
  rw [push_swap, ←anchor_zero]
  have hh := low.control_self ((Gate.swap M N).trans (e.trans (.swap _ _))) (fun _ => he _)
  rw [push_trans, push_trans, push_swap] at hh
  exact hh

lemma consequence [Split H] {P : State H M} {r : ℝ}
    (ht : 0 ≤ T) (low : LowAll P 0) (e : Gate (N.prod M) (N.prod M))
    (he : ∀ i, (e i).2=i.2)
    (err : dist Y (push e (anchor H N T ⊗ₑ P)) ≤ r) :
    dist (extract T X) P ≤ r ∧ |deficit T X| ≤ r * √(rate H N) := by
  have hc : dist (cool (.fst ..) Y T) (0 ⊗ₑ P) ≤ r := by
    rw [←cooled he ht low];exact (Tits.ray_dist_le ..).trans err
  constructor
  · have h₁ : dist ((joint ..).ray X T) ((anchor H A T ⊗ₑ 0) ⊗ₑ P) ≤ r := by
      rw [←dist_push (.assoc A N M), h.ray ht, push_assoc]
      simpa
    have h₂ := ((joint H A N M).ray_dist_le _ _ T).trans h₁
    rw [Tits.ray_ray _ _ ht ht, ←two_mul, joint_ray_tens _ _ _ ht] at h₂
    have h₃ := (dist_split_snd_le ..).trans h₂
    rwa [split_tens] at h₃
  · let ξ := coolDir H (.fst N M)
    have hz : ξ.busemann 0 (0 ⊗ₑ P) = 0 := by simp [ξ, coolDir_fst, busemann_tensDir]
    rw [h.deficit_eq, ← coolDir_speed_sq H (.fst N M)]
    change |_ - ξ.busemann 0 Y| ≤ r * √(dist ξ 0 ^ 2)
    rw [Real.sqrt_sq dist_nonneg, ←neg_sub, ←zero_sub,
      ←ξ.busemann_ray' 0 Y ht]
    rw [←hz]
    rw [ξ.busemann_sub]
    exact (ξ.abs_busemann ..).trans (mul_le_mul_of_nonneg_right hc dist_nonneg)
end Uncage
end OAI.NumberTheory.Langlands.LatticeModifications.Compression
