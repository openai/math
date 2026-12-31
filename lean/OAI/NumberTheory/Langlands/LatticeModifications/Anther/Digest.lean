module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anther.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Pouring.Foundry
public import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Manna
import OAI.Combinatorics.Langlands.GapSup

/-!
# Aggregate digestion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Anther

open Combinatorics.Langlands

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}

open scoped _root_.Topology

omit [GenericKit] [VelocityKit] in
lemma small_join {I M : Type} {α : I → Type*} [∀ i, Lattice (α i)] [∀ i, OrderBot (α i)]
    [∀ i, Ranked (α i)] (U : UFrame I) (R : Finset M) {u : I → ℝ} (hu : ∀ i, 0 < u i)
    {k : M → ∀ i, α i} {v : ∀ i, α i}
    (h : ∀ m, Tendsto (fun i => gap (k m i) (v i) / u i) U.f (𝓝 0)) :
    Tendsto (fun i => gap (R.sup fun m => k m i) (v i) / u i) U.f (𝓝 0) := by
  have hw : Tendsto (fun i => ∑ m ∈ R, gap (k m i) (v i) / u i) U.f (𝓝 0) := by
    simpa using tendsto_finsetSum R (fun m _ => h m)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hw
    (fun i => div_nonneg (gap_nonneg ..) (hu i).le) (fun i => ?_)
  rw [← Finset.sum_div]
  exact div_le_div_of_nonneg_right (gap_sup_left ..) (hu i).le

omit [GenericKit] [VelocityKit] in
private lemma estimate {α : Type*} [Lattice α] [Ranked α] {a b : α} {z u ε : ℝ}
    (p : 0 < u) (l : (z - ε/4)*u ≤ rk a) (r : rk b ≤ (z+ε/4)*u)
    (s : gap a b / u < ε/4) : rdist a b / u < ε := by
  rw [div_lt_iff₀ p] at s ⊢
  unfold rdist gap
  rw [inf_comm b]
  unfold gap at s
  linarith

lemma digest [Serre.Available.{0}] {c : Census} (fuel : Moray.Fuel D r c o l)
    (ab : Abundant o D (c.emblem l))
    (po : Pouring o D (c.emblem l)) :
    Digest o l D r := by
  intro g P y t K f j p I U d u v M s x b A n ga be pay cut tier live pos k wax ε hε
  have pe : 0 < ε/4 := by positivity
  have cam := ga.campaign fuel be p
  obtain ⟨R,lo⟩ := (ab cam s cut tier live pos k wax).1 _ pe
  obtain ⟨_,_,_,_,on⟩ := pay.2
  have hi := (on tier live pos).1 _ pe
  refine ⟨R, fun R' sub => ?_⟩
  have pq := cam.sound.pos K
  have sm := small_join U R' (fun i => t.unit_pos B.gears _) (k := k)
    (fun m => po.upper cam pay tier live pos _ (s.earns cut m)
      (cam.morning cut pq (by linarith) m) _ (wax m))
  filter_upwards [lo,hi,sm.eventually (gt_mem_nhds pe)] with i l h u
  exact estimate (t.unit_pos ..) (l.trans (rk_mono (Finset.sup_mono sub))) h u

end OAI.NumberTheory.Langlands.LatticeModifications.Anther
