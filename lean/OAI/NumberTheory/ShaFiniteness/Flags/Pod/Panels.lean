module

public import OAI.NumberTheory.ShaFiniteness.Flags.Pod.Sampler

/-!
# Rectangle statistics on the multiplex
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Pod
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq XTR
open OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096


@[internal] def pickLane (z : Samples) (i : Slots) : Path :=
  relay (isnd i) (z (ifst i))

lemma pickLane_pair (z : Samples) (i : Keys) (q : GroupOnly) :
    pickLane z (ipair i q) = relay q (z i) := by standardize; rfl

lemma pickLane_move (z : Samples) (i : Slots) (g : Gate) :
    pickLane z (move (std g) i) = relay (compress g) (pickLane z i) := by standardize; rfl

variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

section RAvg

variable {I : NSA.Obj.{0}} [Testable I] [HFinite I] [Nonempty I]
    {f : I → G.R}

lemma ravg_unit (lf : Legal f) (b : ∀ i, 0 ≤ f i ∧ f i ≤ 1) :
    0 ≤ ravg f ∧ ravg f ≤ 1 :=
  ⟨(ravg_const 0).symm.le.trans (ravg_mono (by legal) lf (fun i => (b i).1)),
   (ravg_mono lf (h := fun _ => 1) (by legal) (fun i => (b i).2)).trans (ravg_const 1).le⟩

lemma ravg_div (x : G.R) (lf : Legal f) : ravg f / x = ravg fun i => f i / x := by
  simp only [div_eq_inv_mul, ravg_mul _ lf]

end RAvg

lemma relay_bijective (q : GroupOnly) : Function.Bijective (relay (n := lanes) q) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  standardize; exact Equiv.bijective _

lemma ravg_relay {f : Path → G.R} (lf : Legal f) (q : GroupOnly) :
    (ravg fun l => f (relay q l)) = ravg f :=
  ravg_reindex _ (by legal) (relay_bijective q) lf

lemma ravg_symmetrize {f : Path → G.R} (lf : Legal f) :
    (ravg fun l => ravg fun q => f (relay q l)) = ravg f := by
  have e : (ravg fun l => ravg fun q => f (relay q l)) =
      ravg (fun q => ravg fun l => f (relay q l)) := reval_comm _ _ (by legal)
  simp_rw [e,ravg_relay lf,ravg_const]

set_option backward.isDefEq.respectTransparency false in
lemma sample_pick (f : (ℕ → ℕ) → Path → G.R) (lf : ∀ k, Legal (f k))
    (b : ∀ k i, 0 ≤ f k i ∧ f k i ≤ 1) :
    ∃ z : Samples, ∀ k,
      sts (ravg fun i => f k (pickLane z i)) = sts (ravg (f k)) := by
  obtain ⟨z,h⟩ := sample_stats (fun k l => ravg fun q => f k (relay q l))
    (by intro k; have := lf k; legal)
    (fun k l => ravg_unit (by have := lf k; legal) (fun q => b k _))
  refine ⟨z, fun k => ?_⟩
  have lk := lf k
  rw [ravg_prod (by legal)]
  simpa only [pickLane_pair,ravg_symmetrize lk] using h k

abbrev Probe := Gate × Vec × ℝ
abbrev Book (V : C.Obj) := Cert V precision certRadius lanes fullMenu

open Cardinal in
private lemma code : ∃ p : (ℕ → ℕ) → Probe × Probe, Function.Surjective p := by
  have prod {A B : Type} (a : #A ≤ 𝔠) (b : #B ≤ 𝔠) : #(A × B) ≤ 𝔠 := by
    simpa [mk_prod] using mul_le_mul' a b
  have v : #Vec ≤ 𝔠 := calc
    _ ≤ #(ℕ → ℝ) := mk_le_of_injective DFunLike.coe_injective
    _ = _ := by simp [mk_real]
  have r : #Probe ≤ 𝔠 := prod (mk_le_aleph0.trans aleph0_lt_continuum.le)
    (prod v mk_real.le)
  obtain ⟨e⟩ : #(Probe × Probe) ≤ #(ℕ → ℕ) :=
    (prod r r).trans (by simp)
  exact ⟨_, (Function.leftInverse_invFun e.injective).surjective⟩

variable (c : Book V)

def rectangle (p : Probe) (l : Path) : V.Sub :=
  (c.flag (vector p.2.1) (relay (compress p.1) l)).cut (std p.2.2)

@[legal] lemma legal_rectangle (p) : Legal (rectangle c p) := by unfold rectangle; legal

def intersection (p q : Probe) (l : Path) : G.R :=
  (rectangle c p l ⊓ rectangle c q l).dim / V.dim

@[legal] lemma legal_intersection (p q) : Legal (intersection c p q) := by
  unfold intersection; legal

lemma intersection_unit (pos : 0 < V.dim) (p q) (l) :
    0 ≤ intersection c p q l ∧ intersection c p q l ≤ 1 :=
  ⟨div_nonneg (HX.Obj.Sub.dim_nonneg _) pos.le, (div_le_one pos).mpr (HX.Obj.Sub.dim_le _)⟩

lemma compress_one : compress 1 = 1 := by standardize; exact Window.render_one _

lemma relay_one (l : Path) : relay (compress 1) l = l := by
  rw [compress_one]; standardize; rfl

variable {L : Type*} [RankLat L]

/-- Rectangular-panel interface for constructing the meter. -/
structure Panels (action : GateAction L) (cheap : CompleteSublattice L) where
  panel : Probe → L
  dim_pos : 0 < V.dim
  value (p q) : len (panel p ⊓ panel q) = total L * sts (ravg (intersection c p q))
  rotate (g : Gate) (a t) : action g (panel (g,a,t)) = panel (1,a,t)
  mem (p) : panel p ∈ cheap

abbrev Sensor := Slots ⟶ᵢ (Temp Keys ×ᵢ (Path ×ᵢ fixed ℝ))

def sensor (z : Samples) (p : Probe) : Sensor :=
  opack (fun i => ipair (vector p.2.1)
    (ipair (relay (compress p.1) (pickLane z i)) (std p.2.2)))

lemma sensor_apply (z : Samples) (p : Probe) (i : Slots) :
    sensor z p i = ipair (vector p.2.1)
      (ipair (relay (compress p.1) (pickLane z i)) (std p.2.2)) := by
  unfold sensor; standardize; rfl

lemma panel_sub (z : Samples) (p : Probe) (i : Slots) :
    model.sub c (sensor z p i) = rectangle c p (pickLane z i) := by
  rw [sensor_apply, sub]
  simp; rfl

lemma panels (s : model.Leaves c L) : Nonempty (Panels c s.action s.cheap) := by
  obtain ⟨p,hp⟩ := code
  obtain ⟨z,h⟩ := sample_pick (fun k => intersection c (p k).1 (p k).2)
    (by intros; legal) (fun k => intersection_unit c s.dim_pos _ _)
  have stat a b : sts (ravg fun i => intersection c a b (pickLane z i)) =
      sts (ravg (intersection c a b)) := by
    obtain ⟨k,hk⟩ := hp (a,b)
    simpa only [hk] using h k
  refine ⟨⟨fun a => s.leaf (sensor z a), s.dim_pos, ?_, ?_, fun a => s.mem _⟩⟩
  · intro a b
    rw [s.length, ← stat]
    simp_rw [panel_sub]
    rw [ravg_div _ (by legal)]
    rfl
  · intro g a t
    exact s.equivariant g _ _ (fun i => by
      change sensor z _ (move _ i) = sensor z _ i
      rw [sensor_apply, sensor_apply, relay_one, pickLane_move])
