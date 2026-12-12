module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.PairedHoles
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.EnergyBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.EnergyLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Stability

/-!
# Mooring and tab invariance

Proof of `Mooring`, `TabInvariance` and `TabIsometry`.
Transport along isometries uses `Spring.scale` for ratio 1
(as in PeriodBounds.ResidueLength.ShiftCosts).
-/

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open TopologicalSpace SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Metric

universe u v

variable {U : Opens ℂ} {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T]
  {p : T → U} {l : ℝ}

namespace Moor

private lemma shape {x y : U} (h : Twins U x y l) : Shape x y l := by
  have : Nonempty U := ⟨x⟩
  let a (i : Bool) : ℂ := (ends x y i : U)
  have sub (i) : closedBall (a i) (Real.exp l) ⊆ (U : Set ℂ) := by
    cases i
    · exact h.left
    · exact h.right
  have sound (i) : (pair x y l i).sound := by
    intro z hz
    change z ∈ closedBall 0 (Real.exp l) at hz
    change 1*z + a i ∈ (openTile U).source
    rw [one_mul, openTile_source]
    exact sub i (by simpa [mem_closedBall] using hz)
  have tile (i z) (hz : z ∈ (pair x y l i).tile.source) :
      ((pair x y l i).tile z : ℂ) = a i + z := by
    change 1*z + a i ∈ (openTile U).source at hz
    simpa only [pair, Tile.coe_affine, openTile_symm, one_mul, add_comm z]
      using (openTile U).left_inv hz
  have disk (i : Bool) {v} (hv : v ∈ (pair x y l i).disk) :
      (v : ℂ) ∈ closedBall (a i) (Real.exp l) := by
    obtain ⟨z, hz, rfl⟩ := hv
    rw [tile i z (sound i hz)]
    change z ∈ closedBall 0 (Real.exp l) at hz
    simpa [mem_closedBall] using hz
  have disj : Disjoint (pair x y l false).disk (pair x y l true).disk :=
    Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp (closedBall_disjoint_closedBall
      (by rw [← two_mul]; exact h.sep)) (disk false hx) (disk true hy)
  refine ⟨⟨sound, ?_⟩, fun _ => rfl, ?_, fun i => tile i _⟩
  · rintro (_|_) (_|_) ne
    exacts [(ne rfl).elim, disj, disj.symm, (ne rfl).elim]
  · exact fun i => Subtype.ext ((tile i 0 (sound i (mem_closedBall_self
      (Real.exp_pos _).le))).trans (add_zero _))

/-- Center lift at which the duo window opens. -/
@[expose] public def station {p : T → U} (x y : T) : deck p ⊕ deck p → T :=
  Sum.elim (fun γ => γ.val x) (fun γ => γ.val y)

omit [ChartedSpace ℂ T] in
public lemma project_station (x y : T) (j : deck p ⊕ deck p) :
    p (station x y j) = ends (p x) (p y) (side j) := by
  cases j <;> exact deck_act ..

public lemma duo_bin (r : Roof p) (x y : r.T) (l : ℝ) (j) :
    r.duo x y l j = r.bin (station x y j) l := by cases j <;> rfl

variable [Portage]

public lemma duo_center (r : Roof p) (x y : r.T) (l : ℝ) (j) :
    (r.duo x y l j).center = r.cap.ι (station x y j) := by
  rw [duo_bin]
  change r.win _ 0 = _
  rw [(Portage.clean r).apply, (Portage.clean r).clear.center]

private lemma relay (r : Roof p) {x y : r.T} (h : Twins U (r.b x) (r.b y) l) :
    Relay r.cap r.b (pair (r.b x) (r.b y) l) (r.duo x y l) side := by
  have s := shape h
  have c := Portage.clean r
  have legal := c.duo_legal h
  refine ⟨legal, ?_, ?_, ?_⟩
  · intro j
    rw [duo_bin]; rfl
  · intro j z hz
    have hwin := legal.sound j hz
    rw [duo_bin] at hwin hz ⊢
    change z ∈ (r.win _).source at hwin
    rw [c.source] at hwin
    refine ⟨_, c.apply _ z, Subtype.ext ?_⟩
    rw [c.clear.add _ hwin, s.tile _ (s.legal.sound _ hz), project_station _ _ j]
  · intro i t ht
    rw [s.center] at ht
    cases i
    · obtain ⟨γ, hg⟩ := r.b_reg.transitive (x := x) ht.symm
      exact ⟨.inl γ, rfl, (duo_center ..).trans (congrArg _ hg)⟩
    · obtain ⟨γ, hg⟩ := r.b_reg.transitive (x := y) ht.symm
      exact ⟨.inr γ, rfl, (duo_center ..).trans (congrArg _ hg)⟩

end Moor

open Moor

public theorem Mooring.of_prerequisites [Portage] : Mooring.{u} where
  shape := Moor.shape
  relay r _ _ _ h := Moor.relay r h
  fare_eq := by
    intro U _ _ _ _ r x y l h _ _ _ _ _ ker _ _ law _ _ hs ht
    have hr : Twins U (r.b (r.q x)) (r.b (r.q y)) l := by rwa [r.comm, r.comm]
    have rel := Moor.relay r hr
    rw [r.comm, r.comm] at rel
    refine law.fare_roof r ker rel (fun j => ?_)
    rw [duo_center]
    rcases j with δ | δ
    · obtain ⟨γ, rfl⟩ := r.ψ_surj δ
      exact ⟨γ, congrArg _ (r.q_equiv γ x).symm, hs γ⟩
    · obtain ⟨γ, rfl⟩ := r.ψ_surj δ
      exact ⟨γ, congrArg _ (r.q_equiv γ y).symm, ht γ⟩

public theorem TabInvariance.of_prerequisites [Portage] [Charge.{u}] :
    TabInvariance.{u} where
  zero := by
    intro _ _ _ _ _ r x y l h X _ _ _ _ _ _ z
    have : Nonempty X := ⟨z⟩
    have c : Sum.elim (fun _ : SurfaceMetric.deck r.b => z) (fun _ : SurfaceMetric.deck r.b => z) = fun _ => z :=
      funext (by rintro (_|_) <;> rfl)
    rw [Roof.tab, c, (Charge.for_fee ((Portage.clean r).duo_legal h) X).const, zero_div]
  deck := by
    intro _ _ _ _ _ r x y l h X _ _ _ _ _ _ g t a b
    have : Nonempty X := ⟨a 1⟩
    let e := Equiv.sumCongr (Equiv.mulRight g) (Equiv.mulRight t)
    have ports : r.duo (g.val x) (t.val y) l = r.duo x y l ∘ e :=
      funext (by rintro (_|_) <;> rfl)
    have values : Sum.elim (fun γ => a (γ*g)) (fun γ => b (γ*t)) = Sum.elim a b ∘ e :=
      funext (by rintro (_|_) <;> rfl)
    rw [Roof.tab, Roof.tab, ports, values,
      (Charge.for_fee ((Portage.clean r).duo_legal h) X).reindex]

public theorem TabIsometry.of_prerequisites [Portage] [Spring.{u,v}] :
    TabIsometry.{u,v} where
  map := by
    intro _ _ _ _ _ r x y l h X _ _ _ _ _ _ Y _ _ _ _ _ _ f hw hi a b
    have : Nonempty X := ⟨a 1⟩
    have : Nonempty Y := ⟨f (a 1)⟩
    have data : Sum.elim (f ∘ a) (f ∘ b) = f ∘ Sum.elim a b :=
      funext (by rintro (_|_) <;> rfl)
    rw [Roof.tab, Roof.tab, data, Spring.scale hw (r := 1) (by simp [hi.dist_eq])
      ((Portage.clean r).duo_legal h), one_pow, one_mul]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
