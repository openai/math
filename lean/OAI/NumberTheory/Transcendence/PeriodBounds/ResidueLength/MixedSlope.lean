module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.AlphabetGates
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.IteratedLimits
import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CorrectionSlope
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicCrossing

/-!
# Crossing and slope in the mixed system

Transport the LatinSquare crossing and Needle error estimate to old-young
pairs in the room for *Arithmetic estimates* H2; mount the RecenteringSystem calculation.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT RecenteringSystem Reel Filter Topology
open scoped Alphabet NNReal

variable [Crossing.Claims] [Stabilize.{1,1}] [Digit] (F : ThermalInput) [F.Policy]
  [Fact (FlagTests.FlagTemplateLaws F.C)] {X Y : Type} [Alphabet X] [Alphabet Y]
  [AddCommGroup X] [AddCommGroup Y]

omit [Crossing.Claims] [Stabilize] [Digit] in
private theorem poolNe (F : ThermalInput) : F.pool2.NeBot :=
  (map_neBot_iff Prod.fst).mp (F.large_pool2.symm ▸ (inferInstance : (atTop : Filter ℕ).NeBot))
attribute [local instance] poolNe

omit [AddCommGroup X] in
private lemma washes_tile (t : ℝ) :
    F.IteratedLimit (fun n _ => F.flask n X 0 t) (F.tile X 0 t) :=
  ⟨_, tendsto_const_nhds, Eventually.of_forall (fun n => F.paint_tile X n 0 t)⟩

private def bendD (e : X ≃ Y) (n : ℕ)
    (a : Dome F.C F.Bin (F.page n X)) (b : Dome F.C F.Bin (F.page n Y))
    (s : ℝ) :=
  dist
    (run (F.mapG n e ⨷ F.mapG n e)
      (run (Needle.g (F.sites n) X) (a ⊠ F.flask n X 0 s)))
    (run (Needle.g (F.sites n) Y) (b ⊠ F.flask n Y 0 s)) / F.unit n

private lemma slopeD [NegligiblePermutation] (e : X ≃ Y) (n : ℕ) (a b)
    (s : ℝ) (hs : 0 ≤ s) :
    F.bendD e n a b s ≤ F.bendD e n a b 0 + 2*s*error e := by
  have sc : F.k * √((F.sites n).v / 2) = F.unit n := by
    apply (sq_eq_sq₀ (mul_nonneg F.k_pos.le (Real.sqrt_nonneg _)) (F.unit_pos n).le).mp
    rw [mul_pow, Real.sq_sqrt (div_nonneg (F.sites n).v_nonneg (by norm_num)), F.unit_sq]
    change _ * (2^n / 2) = _
    ring
  have h := Needle.cost (F.sites n) F.skein e a b (F.k*s) (mul_nonneg F.k_pos.le hs)
  dsimp only at h
  rw [show 2 * (F.k*s) * (√((F.sites n).v/2) * error e) =
      (2*s*error e)*F.unit n by rw [← sc]; ring] at h
  have k := div_le_div_of_nonneg_right h (F.unit_pos n).le
  rw [add_div, mul_div_cancel_right₀ _ (F.unit_pos n).ne'] at k
  simp only [bendD, flask, mul_zero]
  exact k

private lemma IteratedLimit.run_as {F : ThermalInput} [F.Policy] [Fact (FlagTests.FlagTemplateLaws F.C)]
    {A B : Reel F.sea.Reg} {x : ∀ n, F.LevelSequence A n} {p : F.room A} (h : F.IteratedLimit x p)
    (g : A ⇝ B) (d : ∀ n j, ((A.obj n).obj j).val ⇝ ((B.obj n).obj j).val)
    (e : ∀ n j, F.hatch (g.g n) j = d n j) :
    F.IteratedLimit (fun n j => Wiring.run (d n j) (x n j)) (Wiring.run g p) := by
  simp only [← e]
  exact h.run g

section
variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

private lemma flash_washes {a} {x : F.room (F.old X)} (h : F.IteratedLimit a x) (s : ℝ≥0) :
    F.IteratedLimit (A := F.fresh X ◇ F.old X) (fun n j => run (Needle.g (F.sites n) X)
      (a n j ⊠ F.flask n X 0 s)) (F.duplex.flash X x s) :=
  (h.pack (F.washes_tile (X := X) s)).run_as (B := F.fresh X ◇ F.old X) (F.duplex.g X)
    (fun n _ => Needle.g (F.sites n) X) (fun _ _ => rfl)

lemma duplex_slope [NegligiblePermutation] (e : X ≃ Y) (x : F.room (F.old X)) (y : F.room (F.old Y)) (s : ℝ≥0) :
    F.duplex.bend X e x y s ≤ F.duplex.bend X e x y 0 + 2*s*error e := by
  have lim (t : ℝ≥0) :
      Tendsto (fun i => F.bendD e i.1 (F.wash x i.1 i.2) (F.wash y i.1 i.2) t)
        F.pool2 (𝓝 (F.duplex.bend X e x y t)) := by
    have h := ((F.flash_washes (F.washes x) t).run_as (B := F.fresh Y ◇ F.old Y) (F.duplex.both e)
      (fun n _ => F.mapG n e ⨷ F.mapG n e) (fun _ _ => rfl)).dist
      (F.flash_washes (F.washes y) t)
    unfold bend bendD
    exact h
  exact le_of_tendsto_of_tendsto' (lim s) ((lim 0).add_const _) fun _ =>
    F.slopeD e _ _ _ s s.coe_nonneg
end

open Crossing

private lemma crossingD (n : ℕ) {b t : ℝ} (ht : 0 ≤ t) (hb : b ≤ -t) :
    dist (F.flask n X 0 0 ⊠ F.flask n X b (-t))
        (run (Needle.g (F.sites n) X) (F.flask n X b 0 ⊠ F.flask n X 0 t)) /
        F.unit n = (t+t) * √(width X) := by
  refine (sq_eq_sq₀ (div_nonneg dist_nonneg (F.unit_pos n).le) (by positivity)).mp ?_
  have neg : -t ≤ 0 := neg_nonpos.mpr ht
  have h := (Claims.paths F.C F.C.jarLeague).highPath (F.warm_page n X)
    (fun i => @Equiv.addLeft (Fin ((F.sites n).length i) → X) _)
    (fun i => latin_add (Fin ((F.sites n).length i) → X))
    (F.k_mono (hb.trans neg)) (F.k_mono (le_refl 0))
    (Or.inl ⟨F.k_mono hb, F.k_mono neg, rfl⟩) (Or.inr ⟨F.k_mono ht, rfl⟩)

  rw [div_pow]
  apply (div_eq_iff (pow_ne_zero _ (F.unit_pos n).ne')).mpr
  rw [Needle.g, run_seq, ← run_swap (F.flask n X b (-t)), dist_run]
  simp only [flask, ← CoreState.dist_val, CoreState.val_pack, CoreState.val_run,
    Dome.val_ghz, ← AuxiliaryCompletion.put_pack, ← AuxiliaryCompletion.put_run, AuxiliaryCompletion.dist_put]
  rw [← CoreState.dist_val, CoreState.val_pack, CoreState.val_run, CoreState.val_pack,
      F.rate_page] at h
  refine h.trans ?_
  rw [mul_pow (t+t), Real.sq_sqrt (width_nonneg X), F.unit_sq]
  ring

variable (X)
variable [∀ A, WSpace (Dome F.C F.Bin A)] [PreservesInterpolation (Dome F.C F.Bin)]

lemma duplex_opposite (s : ℝ≥0) :
    dist (F.duplex.r X s) (F.duplex.c X s) = (s+s : ℝ) * √(width X) := by
  have old (t : ℝ) :
      F.IteratedLimit (fun n j => F.flask n X (F.bottom j) t) (F.beam X t) :=
    ⟨_, tendsto_const_nhds, Eventually.of_forall fun n => F.paint_beam X n t⟩
  have h := ((F.washes_tile (X := X) 0).pack (old (-s))).dist
    (F.flash_washes (old 0) s)
  have k := tendsto_nhds_unique_of_eventuallyEq h (tendsto_const_nhds
    (x := (s+s : ℝ) * √(width X)))
    (eventually_curry_iff.mpr (Eventually.of_forall fun _ =>
      (F.bottom_le (-s)).mono fun _ hj => F.crossingD _ s.coe_nonneg hj))
  exact k

variable [NegligiblePermutation]

def mount (r : F.Record) : F.duplex.Mount r.A where
  put := r.embed
  dist_put := r.dist_embed
  wMap_put := r.wMap_embed
  put_anchor := r.embed_anchor
  put_pack := r.embed_pack
  put_run := r.embed_run

  js X _ _ := F.key_js X
  ju X _ _ := F.key_ju X
  sl X _ _ := F.key_sl X
  usu X _ _ := F.key_usu X
  zip X Y _ _ _ _ := F.key_zip X Y
  run_gold e t := F.map_tile e 0 t
  gold_pack X Y _ _ t := (F.zip_tile X Y 0 t).symm
  key_add {X Y} _ _ _ _ e := F.key_equiv X Y e
  key_fix X _ _ t := F.oldTileKey_fix X X _ t.coe_nonneg le_rfl
  opposite X _ _ := F.duplex_opposite X
  slope := F.duplex_slope

end OAI.NumberTheory.Transcendence.PeriodBounds.ThermalInput
