module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.ApproximateComparisons
public import OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison.TripodLimit
public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Extension

/-!
# Synchronization of product registers

Compare a family of product registers with a limit state after changing coordinates or
adjoining factors with zero measurement.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
open OAI.NumberTheory.Transcendence.Schanuel Filter OAI.Analysis OAI.NumberTheory.Transcendence.Schanuel.Calibration Circuit Pairing MetricComparison OAI.NumberTheory.Transcendence.Schanuel.Growth
open scoped Alphabet

section
variable {p : Plan} {f : SelectedScales p} {E : StateFamily f} {W X Y Z : Rack}

lemma play_one (y : Family f E X) : play 1 y = y := Family.run_id y

lemma play_mul (g h : PairedOperator f X) (y : Family f E X) :
    play (g * h) y = play g (play h y) :=
  funext fun _ => funext fun _ => funext fun _ => run_seq ..

lemma play_par (g : PairedOperator f X) (h : PairedOperator f Y) (x : Family f E X) (y : Family f E Y) :
    play (g.par h) (x.pack y) = (play g x).pack (play h y) :=
  funext fun _ => funext fun _ => funext fun _ => run_par ..

lemma play_whirr (e : Perm X X) (x : Family f E X) :
    play (whirr f e) x = x.perm e := rfl

lemma perm_close {ε : ℝ} {x y : Family f E X} (h : Close ε x y) (e : Perm X Y) :
    Close ε (x.perm e) (y.perm e) :=
  h.run (e.act f)

/-- Swap middle factors. -/
def interlace (W X Y Z : Rack) :
    Perm ((W.prod X).prod (Y.prod Z)) ((W.prod Y).prod (X.prod Z)) :=
  (Perm.assoc _ _ _).trans (((Perm.refl _).prod
    ((Perm.assoc _ _ _).symm.trans (((Perm.swap _ _).prod (.refl _)).trans (.assoc _ _ _)))).trans
    (Perm.assoc _ _ _).symm)

private lemma interlace_pack
    (w : Family f E W) (x : Family f E X) (y : Family f E Y) (z : Family f E Z) :
    ((w.pack x).pack (y.pack z)).perm (interlace W X Y Z) = (w.pack y).pack (x.pack z) := by
  simp only [interlace, Family.perm_trans, Family.perm_prod, Family.perm_refl,
    Family.perm_assoc, Family.perm_assoc_symm, Family.perm_swap]

end

variable [StateSpace.Facts] [Recenter.Laws] {p : ℕ} [Fact p.Prime] {j : CalibrationProblem p}
variable {s : MeasurementStage j}

variable (X Y : ℕ → Type)
variable [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)]
variable [∀ n, Alphabet (Y n)] [∀ n, AddCommGroup (Y n)]
variable [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)]
variable [∀ n, Fintype (Y n)] [∀ n, DecidableEq (Y n)]

abbrev Frame (s : MeasurementStage j) (X : ℕ → Type) [∀ n, Alphabet (X n)] [∀ n, AddCommGroup (X n)] :=
  LimitState s.batch (fun i => X (s.f.n i))

/-- Reordering to access a frame in a payload rack. -/
structure RegisterAccess (R : Rack) where
  M : Rack
  key : Perm R (M.prod (bandRack X))

variable {R T : Rack}

/-- Band relabeling. -/
abbrev mapPerm (M : Rack) (e : ∀ n, X n ≃ Y n) :
    Perm (M.prod (bandRack X)) (M.prod (bandRack Y)) :=
  (Perm.refl _).prod (fun n _ => Equiv.arrowCongr (.refl _) (e n))

/-- Pack band registers with spectator axes. -/
def bridge (M N : Rack) :
    Perm ((M.prod (bandRack X)).prod (N.prod (bandRack Y)))
      ((M.prod N).prod (bandRack (fun n => X n × Y n))) :=
  (interlace _ _ _ _).trans ((Perm.refl _).prod (MeasurementData.zip X Y))

def basic (M : Rack) : RegisterAccess X (M.prod (bandRack X)) := ⟨M, .refl _⟩

variable {X} (k : RegisterAccess X R)

abbrev RegisterAccess.relabel (e : ∀ n, X n ≃ Y n) (k : RegisterAccess X R) : RegisterAccess Y R :=
  ⟨k.M, k.key.trans (mapPerm X Y k.M e)⟩

variable {Y}

def RegisterAccess.pack (l : RegisterAccess Y T) : RegisterAccess (fun n => X n × Y n) (R.prod T) :=
  ⟨k.M.prod l.M, (k.key.prod l.key).trans (bridge X Y k.M l.M)⟩

/-- Transport relabeling to a spin of payload rack. -/
def spin (e : ∀ n, X n ≃ X n) : PairedOperator s.f R :=
  whirr s.f ((k.relabel X e).key.trans k.key.symm)

variable {k}

def RegistersAgree (b : MeasurementData s) (k : RegisterAccess X R) (ε : ℝ) (x : Frame s X)
    (z : Family s.f b.E R) : Prop :=
  ∃ U y, b.RecordsWithin X U x y ∧ Close ε (z.perm k.key) (project b k.M _ y)

variable {b : MeasurementData s} {ε δ : ℝ} {x : Frame s X} {z : Family s.f b.E R}

lemma sync_basic {M U y} (h : b.RecordsWithin X U x y)
    {z : Family s.f b.E (M.prod (bandRack X))} (hz : Close ε z (project b M _ y)) :
    RegistersAgree b (basic X M) ε x z :=
  ⟨_, _, h, by simpa only [basic, Family.perm_refl]⟩

namespace RegistersAgree

variable (Y) in
lemma relabel (h : RegistersAgree b k ε x z) (e : ∀ n, X n ≃ Y n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    RegistersAgree b (k.relabel Y e) ε (x.relabel (fun i => e (s.f.n i))) z := by
  obtain ⟨_,_,h,hz⟩ := h
  refine ⟨_, _, h.relabel Y he, ?_⟩
  have H := perm_close hz (mapPerm X Y k.M e)
  rw [← Family.perm_trans, project, mapPerm, Family.perm_prod, Family.perm_refl] at H
  exact H

lemma spin_play (h : RegistersAgree b k ε x z) (e : ∀ n, X n ≃ X n)
    (he : s.batch.QuasiAdditiveEquiv (fun i => e (s.f.n i))) :
    RegistersAgree b k ε (x.relabel (fun i => e (s.f.n i))) (play (spin k e) z) := by
  obtain ⟨_,_,h,hz⟩ := h.relabel X e he
  refine ⟨_, _, h, ?_⟩
  have : k.key.symm.trans k.key = Perm.refl _ := funext fun _ => funext fun _ =>
    Equiv.symm_trans_self _
  rw [spin, play_whirr, Family.perm_trans, ← Family.perm_trans _ k.key.symm,
    this, Family.perm_refl]
  exact hz

lemma pack (h : RegistersAgree b k ε x z) {l : RegisterAccess Y T} {y w} (g : RegistersAgree b l δ y w) :
    RegistersAgree b (k.pack l) (ε + δ) (x.pack y) (z.pack w) := by
  obtain ⟨U,_,h,hz⟩ := h
  obtain ⟨V,_,g,gw⟩ := g
  refine ⟨_, _, (h.mono (le_max_left U V)).pack (g.mono (le_max_right U V)), ?_⟩
  have H := perm_close (hz.pack gw) (bridge X Y k.M l.M)
  rw [← Family.perm_prod, ← Family.perm_trans, project, project, bridge,
    Family.perm_trans _ (interlace _ _ _ _), interlace_pack, Family.perm_prod,
    Family.perm_refl, Family.pack_cold] at H
  exact H

end RegistersAgree

def Slim (s : MeasurementStage j) (X : ℕ → Type) :=
  ∃ W, ∀ᶠ i in s.f.V, s.batch.weight i * width (X (s.f.n i)) ≤ W

namespace RegistersAgree

open Topology

variable {y : Frame s X} {w : Family s.f b.E R}

lemma clear (slim : Slim s X) (h : RegistersAgree b k ε x z) (g : RegistersAgree b k δ y w) :
    Clear (x.sq y) := by
  obtain ⟨U,_,h,_⟩ := h
  obtain ⟨V,_,g,_⟩ := g
  obtain ⟨C,bd⟩ := b.exists_dist_le_of_recordsWithin X slim (max U V)
  obtain ⟨a,c,h,_⟩ := h.mono (le_max_left U V)
  obtain ⟨a',c',g,_⟩ := g.mono (le_max_right U V)
  let d i := dist (b.disk X i (a i)) (b.disk X i (a' i))
  have hmem : ∀ᶠ i in s.f.V, d i ∈ Set.Icc 0 (C+C) := by
    filter_upwards [bd (b.recordsWithin_of_disk X c h), bd (b.recordsWithin_of_disk X c' g)] with i ha ha'
    exact ⟨dist_nonneg, (dist_triangle_right ..).trans (add_le_add ha ha')⟩
  obtain ⟨t,ht,L⟩ := (isCompact_Icc (a := 0) (b := C+C)).ultrafilter_le_nhds (s.f.V.map d)
    (le_principal_iff.mpr hmem)
  change Tendsto d s.f.V (𝓝 t) at L
  refine ModelComparison.clear ((h.sq_eq g).symm.trans (s.batch.eval_tendsto_iff.mpr ?_)) ht.1
  exact (L.pow 2).congr' ((c.and c').mono fun _ hi => b.disk_dist_sq X hi.1 hi.2)

lemma sound (slim : Slim s X) (h : RegistersAgree b k ε x z) (g : RegistersAgree b k δ y w) :
    ∃ d, Tendsto d s.f.V (𝓝 (rad (x.sq y))) ∧
      ∀ᶠ i in s.f.V, ∀ θ, dist (dist (z i () θ) (w i () θ)) (d i) ≤ ε + δ := by
  have hc := h.clear slim g
  obtain ⟨_,u,h,hz⟩ := h
  obtain ⟨_,v,g,gw⟩ := g
  have L := h.tendsto g hc
  rw [Real.sqrt_sq (rad_nonneg _)] at L
  refine ⟨_, L, ?_⟩
  filter_upwards [hz, gw] with i hi gi θ
  have H := (dist_dist_dist_le ..).trans (add_le_add (hi () θ) (gi () θ))
  simpa only [Family.perm, Family.run, dist_run, project, Family.pack, dist_pack_left] using H

end RegistersAgree
end OAI.NumberTheory.Transcendence.PadicSchanuel.ModelComparison
