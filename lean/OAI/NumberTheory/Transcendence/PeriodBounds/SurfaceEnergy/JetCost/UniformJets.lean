module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.PresentationFormulas
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.UniformDiskBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetWidths.Width
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Hoop pad construction

Spherical holes give uniform control of jets along a disk. This is
a `Disk.Pad`, too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation Circuit Disk ShiftedLattice Filter Topology JetWidths

variable {ι : Type} {b : ChargeScale ι} {δ ε c d M : ℝ}

lemma poly_span {n : ι → ℕ+} (h : Span b.climate n M)
    (hc : ∀ i, b.step i ≤ c * b.t i) :
    b.Polyn (fun i => (n i).val) := by
  obtain ⟨D,hD⟩ := exists_gt (c * M)
  refine ChargeScale.Polyn.of_pow (k := 1) (C := D) ?_
  filter_upwards [(h.tendsto.const_mul c).eventually (ge_mem_nhds hD)] with i hi
  rw [pow_one, ← div_eq_mul_inv]
  apply (le_div_iff₀' (b.step_pos i)).mpr
  apply le_trans (mul_le_mul_of_nonneg_right (hc i) (Nat.cast_nonneg _))
  rw [mul_assoc]
  exact hi

lemma axes_full (S : Mask (Safe b.arch)) [Mask.Full S] : HasAxes S := by
  intro δ h
  refine ⟨jetAxis b δ,Mask.Full.poly ?_,rfl⟩
  obtain ⟨c,hc⟩ := Mask.Full.lower (S := S)
  change b.Polyn fun i => Fintype.card (Fin (slice b.climate δ i))
  simp only [Fintype.card_fin]
  exact poly_span (span_slice _ h) hc

private lemma mesh (w : ThermalScale ι) (hm : 0 < M) (hc : 0 < c) (hd : 0 < d) :
    ∃ (δ : ℝ) (n : ι → ℕ+), 0 < δ ∧ δ ≤ d ∧
      Mesh w n (slice w δ) M δ c ∧
      ∃ C : ℝ, ∀ i, ((n i).val : ℝ) ≤ C * (slice w δ i).val := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (max (1/c) (M/d)))
  obtain ⟨hk,hc',hd'⟩ := (by simpa only [max_lt_iff] using hk :
    (1:ℝ) < k ∧ 1/c < k ∧ M/d < k)
  have k0 : (0:ℝ) < k := zero_lt_one.trans hk
  let k' : ℕ+ := ⟨k,by exact_mod_cast k0⟩
  have h := span_slice w (div_pos hm k0)
  refine ⟨_, fun i => slice w (M / k) i * k', h.pos,
    (div_le_iff₀' k0).mpr ((div_le_iff₀ hd).mp hd'.le), ⟨?_,h,?_,?_⟩, k, ?_⟩
  · have := h.prod k'
    rw [show k'.val = k from rfl, div_mul_cancel₀ _ k0.ne'] at this
    exact this
  · intro i
    exact le_trans (show 2 ≤ k from by exact_mod_cast hk)
      (Nat.le_mul_of_pos_left k (PNat.pos _))
  · intro i
    rw [PNat.mul_coe,Nat.cast_mul,mul_left_comm]
    exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀' hc).mp hc'.le)
  · intro i
    rw [PNat.mul_coe,Nat.cast_mul,mul_comm]; exact le_rfl

variable {J : Type} {P : J → Port (OnePoint ℂ)}

private lemma damp (h : Hoop P) {z : ℂ} (hz : ‖z‖ ≤ 1) : OnePoint.some z ∈ MeromorphicJets.wet P :=
  ⟨h.loaded _,ocean_subset_sea (h.clear (by simpa [Metric.mem_closedBall] using hz))⟩

variable {side : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {X : Safe b.arch}

section
variable [OperatorBounds]

local notation "F" => PriceSystem.arch b side p
local notation "Air" => b.env side p

/-- Making the foil pad into a vane. -/
private lemma vane (m : Disk.Pad Air X.post)
    (prnt : Printed m.x)
    (bd : ∃ C, ∀ i, m.src.bulk i ≤ C * X.bulk i) :
    ∃ v : Vane side p X, v.pad = m := by
  obtain ⟨a,ea⟩ := prnt.hall
  have h (z) : ∃ y : Hall F X, Through z → y.toCell = m z := by
    by_cases hz : Through z
    · exact ((prnt.pushes (m.pushes z hz)).hall).imp fun _ e _ => e
    · exact ⟨hallO F X,fun h => (hz h).elim⟩
  choose y hy using h
  refine ⟨⟨m,bd,a,?_,ea,y,hy _⟩,rfl⟩
  change Printed a.toCell
  rwa [ea]

variable [Stabilize.{1,1}] [Window.Supports]

private def Under {Y : Safe b.arch} (a : J → Hall F X)
    (v : Vane side p (X ◇ Y)) (P : J → Port (OnePoint ℂ)) (ε : ℝ) : Prop :=
  ∀ z : ι → ℂ, Through z → ∀ ζ, Tendsto z b.U (𝓝 ζ) →
    Strip (pane (v.out z)) (SurfaceEnergy.fill P (pane ∘ a) ζ ⊠ pane (hallO F Y)) ε

section
variable [Fintype J] [DecidableEq J] [Nonempty J] [Water.{1}]
variable {R : ℝ} {s : MeromorphicJets.Seed (OnePoint ℂ) J} {t : MeromorphicJets.Scope (OnePoint ℂ)}

private lemma pin (h : Hoop P)
    (k : Harbor.{1} s P) (ht : t.Ready s P)
    (a : J → Hall F X)
    (ga : ∀ j, AmbientLattice.Good (a j).val)
    (ha : ∀ j, Strip (a j) (hallO F X) R)
    (he : 0 < ε) :
    ∃ (δ : ℝ) (v : Vane side p (X ◇ jetAxis b δ)), 0 < δ ∧ Under a v P ε := by
  obtain ⟨C,_,c,hc,M,hM,view⟩ := k.view ht R
  obtain ⟨d,hd,view⟩ := view M le_rfl ε he
  obtain ⟨δ,n,hd',e,mesh,D,bd⟩ := mesh b.climate hM hc hd
  let q := slice b.climate δ
  have f (Y : ThermalReg b.climate) (z) (hz : Through z) :
      Focus.{1} (W := Air) s P t Y n q R C δ ε (OnePoint.some ∘ z) :=
    view δ hd' e (W := Air) Y mesh _ (fun i => damp h (hz i))
  let x := fun j => (a j).toCell
  let m : Disk.Pad Air (X ◇ jetAxis b δ).post :=
    { src := letter X.post J n
      x := page s P n x
      val z := jet s P t n q x (OnePoint.some ∘ z)
      mat i z := jetMat s P t X.post n q (fun _ => OnePoint.some z) i
      cost := ε
      hol := by
        intro i j l z hz
        have hh := k.hol ht X.post n q i j l
          (damp h (by simpa [Metric.mem_closedBall] using hz : ‖z‖ ≤ 1))
        exact holAt_iff_analyticAt.mp (hh.comp z (Sail.land.hol (Set.mem_univ _)))
      boundedSurj z hz := (f _ z hz).floats
      pushes z hz := (f _ z hz).pushes _ }
  have recs (Y) : Records (W := Air) s P Y n M := k.records Y mesh.depth
  have px : Printed m.x := by
    have sh : Printed (sheet n x) := printed_film ga _
    exact sh.cropped sh (recs X.post).easy
  have mb : ∃ C, ∀ i, m.src.bulk i ≤ C * (X ◇ jetAxis b δ).bulk i := by
    refine ⟨Fintype.card J * D, fun i => ?_⟩
    change (Fintype.card (X i × J × Fin (n i)) : ℝ) ≤
      _ * Fintype.card (X i × Fin (slice b.climate δ i))
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
    rw [mul_left_comm (_ * D), mul_assoc _ D]
    gcongr; exact bd i
  obtain ⟨v,ev⟩ := vane m px mb
  refine ⟨δ,v,hd',?_⟩
  intro z hz ζ hzζ
  rw [pane,v.agrees hz,ev]
  have hx (j) : Strip (x j) (cellO Air X.post) R := by
    rw [← Stable.strip_pure]
    exact (pane_strip ..).mpr (ha j)
  exact harbor_squeeze h.legal recs (fun Y => f Y z hz)
    (h.loaded _) ((OnePoint.continuous_coe.tendsto ζ).comp hzζ)
    hx ((Water.supply h.legal _).solve (pane ∘ a))

end

private lemma replace {Y Z : Safe b.arch} {a : J → Hall F X}
    {v : Vane side p (X ◇ Y)} (u : Under a v P ε)
    (d : Z.toFrame.dim = Y.toFrame.dim) :
    ∃ r : Vane side p (X ◇ Z), Under a r P ε := by
  let e (i) : Y i ≃ Z i := Fintype.equivOfCardEq
    (Nat.cast_injective (R := ℝ) (congrFun d.symm i))
  let g : Y.post ⇝ Z.post := MatrixIso.perm e
  let f : X.post ◇ Y.post ⇝ X.post ◇ Z.post := idG ⨷ g
  have hf : BoundedSurj b.climate _ _ f.mat 0 := by
    unfold f g
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    exact boundedSurj_perm ..
  have o : run g (pane (hallO F Y)) = pane (hallO F Z) := by
    rw [pane,pane, ← Stable.pure_run]
    exact congrArg Stable.pure (MatrixIso.run_perm_base (Cell Air) (A := Y.post) (B := Z.post) e)
  let hat : X ◇ Y ⇝ X ◇ Z := AdmissibleGate.ofDoor f
  refine ⟨v.turn hat hf, ?_⟩
  intro z hz ζ l
  have h := (LatticeAction.strip_run f ..).mpr (u z hz ζ l)
  change Strip (pane (run hat (v.out z))) _ _
  rw [pane, Zone.toCell_run, Stable.pure_run]
  dsimp only [f] at h
  rw [run_par, run_id, o] at h
  exact h

end

theorem TranslatedPoints.of_prerequisites :
    JetWidths.Sail.{1} → MeromorphicJets.Streams → Water.{1} → TranslatedPoints := by
  intro _ r _
  refine ⟨fun S _ => axes_full S,?_⟩
  intro ι b side p _ _ _ X J _ _ P h a ga R ha S U f ε he
  classical
  let := Fintype.ofFinite J
  obtain ⟨s,hs⟩ := r.exists_good h.legal
  obtain ⟨t,ht⟩ := (r.current h.legal hs).exists_scope
  obtain ⟨δ,v,hd,u⟩ := pin h (JetWidths.Sail.harbor h.legal hs) ht a ga ha he
  obtain ⟨Y,y,d⟩ := f.axes δ hd
  exact ⟨Y,y,replace u d⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
