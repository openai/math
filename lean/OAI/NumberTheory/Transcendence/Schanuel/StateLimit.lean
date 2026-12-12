module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalSystem.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Ultralimit

/-!
# Pointed ultralimits of wire spaces

For families with a metric rig structure and a compatible family of base sequences,
the pointed ultralimits inherit the wire space structure.

`Circuit.Tangent` is a type synonym to remember the whole wire family. Use `CAT.UL.Lim`
as the representation relation. Use a type annotation at e.g.
`Lim x (a ⊠ b : Tangent ...)` so the wire family can be inferred.

Also records the constant diagonal in ordinary UL and the example
`StateLimit`, the pointed ultralimit at cold for a thermal engine.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open CAT CAT.UL Filter Circuit

section
variable {ι : Type*} (U : Ultrafilter ι) {R : Type*} [GateSystem R]
    (X : ι → R → Type*) [∀ i A, MetricSpace (X i A)] [∀ i, Wires (X i)]
    (o : ∀ A i, X i A)

namespace Circuit

class Pointed : Prop where
  run_near {A B} (g : A ⇝ B) : Near U (fun i => run g (o A i)) (o B)
  pack_near (A B) : Near U (fun i => o A i ⊠ o B i) (o (A ◇ B))
  vac_near : Near U (fun _ => vac) (o unitR)

abbrev Tangent (A : R) : Type _ := UL U (o A)

end Circuit

variable {U X o} {A B : R}

variable [∀ i, IsometricGates (X i)] [Pointed U X o]

namespace CAT.UL
variable {x : ∀ i, X i A} {y : ∀ i, X i B} {a : Tangent U X o A} {b : Tangent U X o B}

lemma Near.run (h : Near U x (o A)) (g : A ⇝ B) : Near U (fun i => run g (x i)) (o B) := by
  refine .trans ?_ (Pointed.run_near g)
  simpa only [Near, dist_run] using h

lemma Near.pack (hx : Near U x (o A)) (hy : Near U y (o B)) :
    Near U (fun i => x i ⊠ y i) (o (A ◇ B)) := by
  refine .trans ?_ (Pointed.pack_near _ _)
  obtain ⟨a, hx⟩ := hx
  obtain ⟨b, hy⟩ := hy
  exact ⟨a+b, (hx.and hy).mono fun i hi => (dist_pack_le ..).trans (add_le_add hi.1 hi.2)⟩

instance : Wiring (Tangent U X o) where
  run g a := (a.lim_rep.bounded.run g).pt
  pack a b := (a.lim_rep.bounded.pack b.lim_rep.bounded).pt
  vac := Pointed.vac_near.pt

lemma Lim.run (hx : Lim x a) (g : A ⇝ B) : Lim (fun i => run g (x i)) (run g a : Tangent U X o B) := by
  refine (a.lim_rep.bounded.run g).lim_pt.congr_dist ?_
  simpa using a.lim_rep.dist hx

lemma Lim.pack (hx : Lim x a) (hy : Lim y b) : Lim (fun i => x i ⊠ y i) (a ⊠ b : Tangent U X o _) := by
  refine (a.lim_rep.bounded.pack b.lim_rep.bounded).lim_pt.congr_dist ?_
  apply squeeze_zero (fun i => dist_nonneg) (fun i => dist_pack_le ..)
  simpa using (a.lim_rep.dist hx).add (b.lim_rep.dist hy)

lemma lim_vac : Lim (fun _ => vac) (vac : Tangent U X o unitR) :=
  Pointed.vac_near.lim_pt

end CAT.UL

theorem CAT.UL.eq_lim {Y : ι → Type*} [∀ i, MetricSpace (Y i)] {p : ∀ i, Y i}
    {x y : ∀ i, Y i} {a b : UL U p} (hx : Lim x a) (hy : Lim y b) (h : ∀ i, x i = y i) : a = b :=
  hx.unique (funext h ▸ hy)

instance : Wires (Tangent U X o) where
  run_id a := eq_lim (a.lim_rep.run _) a.lim_rep fun _ => run_id _
  run_inv _ a := eq_lim ((a.lim_rep.run _).run _) a.lim_rep fun _ => run_inv ..
  run_inv' _ a := eq_lim ((a.lim_rep.run _).run _) a.lim_rep fun _ => run_inv' ..
  run_seq _ _ a := eq_lim (a.lim_rep.run _) ((a.lim_rep.run _).run _) fun _ => run_seq ..
  run_par _ _ a b := eq_lim ((a.lim_rep.pack b.lim_rep).run _) ((a.lim_rep.run _).pack (b.lim_rep.run _))
    fun _ => run_par ..
  run_swap a b := eq_lim ((a.lim_rep.pack b.lim_rep).run _) (b.lim_rep.pack a.lim_rep) fun _ => run_swap ..
  run_assoc a b c := eq_lim (((a.lim_rep.pack b.lim_rep).pack c.lim_rep).run _)
    (a.lim_rep.pack (b.lim_rep.pack c.lim_rep)) fun _ => run_assoc ..
  run_left a := eq_lim ((lim_vac.pack a.lim_rep).run _) a.lim_rep fun _ => run_left _
  run_right a := eq_lim ((a.lim_rep.pack lim_vac).run _) a.lim_rep fun _ => run_right _

instance : IsometricGates (Tangent U X o) where
  dist_run g a b := tendsto_nhds_unique ((a.lim_rep.run g).dist (b.lim_rep.run g))
    (by simpa only [dist_run] using a.lim_rep.dist b.lim_rep)
  dist_pack_right a b c := tendsto_nhds_unique
    ((a.lim_rep.pack c.lim_rep).dist (b.lim_rep.pack c.lim_rep))
    (by simpa only [dist_pack_right] using a.lim_rep.dist b.lim_rep)

instance [∀ i, Nice (X i)] : Nice (Tangent U X o) where
  sq_pack a b c d := tendsto_nhds_unique
    (((a.lim_rep.pack c.lim_rep).dist (b.lim_rep.pack d.lim_rep)).pow 2)
    (by simpa only [sq_pack] using
      ((a.lim_rep.dist b.lim_rep).pow 2).add ((c.lim_rep.dist d.lim_rep).pow 2))

instance [∀ i, Saturated (X i)] : Saturated (Tangent U X o) where
  split {A B} a b := by
    obtain ⟨x, hx⟩ := a.exists_lim
    obtain ⟨y, hy⟩ := b.exists_lim
    choose z hz using fun i => Saturated.split (x i) (y i)
    have hm := (hx.pack hy).dist ((hx.pack hy).run (assocG ⨟ (idG ⨷ swapG) ⨟ invG assocG))
    have hn := Near.of_le_tendsto hm (Eventually.of_forall hz)
    have ho := hn.symm.trans ((hx.bounded).trans
      ((Near.refl _).pack hy.bounded).symm)
    have : Near U z (o A) := by simpa only [Near, dist_pack_right] using ho
    exact ⟨this.pt, le_of_tendsto_of_tendsto' (hx.dist (this.lim_pt.pack hy)) hm hz⟩

/-! ### Constant families -/

namespace CAT.UL
variable (U) {Y : Type*} [MetricSpace Y] (p : Y)

theorem near_const (a b : Y) : Near U (fun _ => a) (fun _ => b) :=
  ⟨_, Eventually.of_forall fun _ => le_rfl⟩

def diag (a : Y) : UL U (fun _ => p) :=
  (near_const U a p).pt

theorem lim_diag (a : Y) : Lim (fun _ => a) (diag U p a) :=
  (near_const U a p).lim_pt

theorem isometry_diag : Isometry (diag U p) :=
  Isometry.of_dist_eq fun a b => tendsto_nhds_unique ((lim_diag U p a).dist (lim_diag U p b))
    tendsto_const_nhds

@[simp]
theorem dist_diag (a b : Y) : dist (diag U p a) (diag U p b) = dist a b :=
  (isometry_diag U p).dist_eq ..

end CAT.UL

instance {Y : R → Type*} [∀ C, MetricSpace (Y C)] [Wires Y] (p : ∀ C, Y C) :
    Pointed U (fun _ => Y) (fun C _ => p C) where
  run_near _ := near_const U _ _
  pack_near _ _ := near_const U _ _
  vac_near := near_const U _ _

instance [Free U] [∀ i A, Space (X i A)] [∀ i A, WSpace (X i A)] [∀ i, PreservesInterpolation (X i)] :
    PreservesInterpolation (Tangent U X o) where
  wMap_run g := wMap (fun _ => PreservesInterpolation.wMap_run g) (continuous_run g) fun _ _ h => h.run g
  wMap_pack := wMap₂ (fun _ => PreservesInterpolation.wMap_pack) (continuous_pack (X := Tangent U X o)) fun _ _ _ _ => Lim.pack

theorem CAT.UL.wMap_diag {Y : Type*} [MetricSpace Y] [Space Y] [WSpace Y]
    (U : Ultrafilter ι) [Free U] (p : Y) : WMap (diag U p) where
  continuous := (isometry_diag U p).continuous
  map u v h := by
    have hc : LimC (fun _ => u) v := by
      intro s t hs
      rw [← h]
      apply (lim_diag U p _).congr_dist
      simp only [dist_comm (u t)]
      exact tendsto_iff_dist_tendsto_zero.mp ((u.continuous.tendsto t).comp hs)
    exact (lim_diag U p _).unique hc.wCenter

end

/-! ### The afterglow of an engine -/

open Presentation

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w)

/-- Constant-sequence case used to see through the last ultralimit in
the ancient wires. No sites or alphabet assumed here, and cold base. -/
abbrev StateLimit : ThermalReg w → Type 1 :=
  Tangent (hyperfilter ℕ) (fun _ => E.state) (fun A _ => E.cold A)

namespace StateLimit

variable {A B : ThermalReg w}

def pure (x : E A) : StateLimit E A := diag _ _ x

theorem lim_pure (x : E A) : Lim (fun _ => x) (pure E x) := lim_diag _ _ x

theorem isometry_pure : Isometry (pure E (A := A)) := isometry_diag _ _

@[simp] theorem dist_pure (x y : E A) : dist (pure E x) (pure E y) = dist x y :=
  (isometry_pure E).dist_eq ..

theorem wMap_pure : WMap (pure E (A := A)) := wMap_diag ..

@[simp] theorem pure_run (g : A ⇝ B) (x : E A) :
    pure E (run g x) = run g (pure E x) :=
  (lim_pure E _).unique ((lim_pure E x).run g)

@[simp] theorem pure_pack (x : E A) (y : E B) :
    pure E (x ⊠ y) = pure E x ⊠ pure E y :=
  (lim_pure E _).unique ((lim_pure E x).pack (lim_pure E y))

@[simp] theorem pure_vac : pure E vac = vac := (lim_pure E _).unique lim_vac

/-- Cold basepoint. -/
def cold (A : ThermalReg w) : StateLimit E A := pure E (E.cold A)

@[simp] theorem pack_cold (A B : ThermalReg w) : cold E A ⊠ cold E B = cold E (A ◇ B) := by
  simp [cold, ← E.pack_cold]

@[simp] theorem run_cold (e : ∀ i, A i ≃ B i) :
    run (MatrixIso.perm e) (cold E A) = cold E B := by
  simp [cold, ← pure_run, E.run_cold]

@[simp] theorem cold_unit : cold E unitR = vac := by simp [cold, E.cold_unit]

theorem run_congr {g h : A ⇝ B} (e : ∀ᶠ i in (w.U : Filter ι), g.mat i = h.mat i)
    (a : StateLimit E A) : run g a = run h a :=
  eq_lim (a.lim_rep.run _) (a.lim_rep.run _) fun _ => E.run_congr e _

end StateLimit
