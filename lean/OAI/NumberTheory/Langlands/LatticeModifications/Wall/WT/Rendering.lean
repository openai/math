module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Replay
public import OAI.NumberTheory.Langlands.LatticeModifications.ScaleAudit

/-!
# On air

Finite step replay, for prices on the continuous measurements.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open _root_.Filter _root_.Topology AG Space
variable {R : Roster} {D : Setting R} {w : List (Step R.n R.E)}
    [ChowBM R.k] [Biv (Space R.k)] [MarkProper R.p R.k R.n R.E]
    [AG.Good (pt R.k)] [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas D)

open Ordnance ChartBook

variable {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {b : A.ChartBook σ}

def rendered (Λ : MarkCH D.stepRep w →ₗ[ℂ] b.Prices)
    (U : Filter b.Spot) (L : MarkCH C.rep w →ₗ[ℂ] ℂ) :=
  ListensTo C L ∧ ∀ z,
    Tendsto (recites (Λ z)) U (𝓝 (L (boardStep C z)))

variable {C}
    {Λ : MarkCH D.stepRep w →ₗ[ℂ] b.Prices}
    {U : Filter b.Spot} {L : MarkCH C.rep w →ₗ[ℂ] ℂ}

namespace rendered

/-- For *any* marked input, the asymptotic reading is literally the
reading on **every** step sample in the replay (eventually). -/
lemma rendering (h : rendered C Λ U L) (x) :
    ∀ᶠ z in replay C x, Tendsto (recites (Λ z)) U (𝓝 (L x)) := by
  filter_upwards [replayed C x L h.1] with z e
  rw [← e]
  exact h.2 z

lemma unique [U.NeBot] (h : rendered C Λ U L) {L'}
    (g : rendered C Λ U L') : L = L' := by
  refine LinearMap.ext fun x => ?_
  have := replay_neBot C x
  obtain ⟨_,a,b⟩ := ((h.rendering x).and (g.rendering x)).exists
  exact tendsto_nhds_unique a b

lemma mk {V : Ultrafilter b.Spot}
    (g : ∀ z, Λ z ∈ b.purse)
    (k : ListensTo C L)
    (h : ∀ {a} (x : Op (bounded R.p R.k R.σ w a).toPt) y,
      Now V (Λ (MarkCH.inject D.stepRep x y))
        (L (MarkCH.inject C.rep x (C.embark y)))) :
    rendered C Λ V L := by
  refine ⟨k, fun z => ?_⟩
  let G : Submodule ℂ (MarkCH D.stepRep w) :=
    { carrier := {z | Tendsto (recites (Λ z)) V (𝓝 (L (boardStep C z)))}
      zero_mem' := by
        simp only [Set.mem_ofPred_eq,map_zero]
        refine tendsto_const_nhds.congr (fun s => ?_)
        simp only [recites,map_zero,Pi.zero_apply]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_add,map_add,map_add]
        refine (hx.add hy).congr (fun _ => ?_)
        simp only [recites,map_add,Pi.add_apply]
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq] at *
        rw [map_smul,map_smul,map_smul]
        refine (tendsto_const_nhds.smul hx).congr (fun _ => ?_)
        simp only [recites,map_smul,Pi.smul_apply] }
  suffices e : G.mkQ = 0 from (Submodule.Quotient.mk_eq_zero G).mp (LinearMap.congr_fun e z)
  refine MarkCH.inject_ext _ fun _ x y => (Submodule.Quotient.mk_eq_zero G).mpr ?_
  change Tendsto _ _ _
  rw [boardStep_inject]
  exact h x y _ (recorded (g _)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.rendered

namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.WT

open Lab Film AG Space _root_.Filter Ordnance ChartBook
variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ : Type} [Finite σ] [Finite τ]
    [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {d : Dial S σ} {b : B.ChartBook τ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {a : ℕ} {W : Input S i a} {u : Plan A d i j e W}
    [MarkProper R.p R.k R.n R.E] [AG.Good (pt R.k)]
    {f : Chord A σ B τ} {p : Freight (A.alcove d) b f}


variable [ChowPointAPI R.k] [ProperCancel (Space R.k)]
    (C : Canvas A.D)

/-- Chamber case. -/
theorem Compact.finish (h : Compact A d i j e)
    {U : Ultrafilter (A.alcove d).Spot} (g : Closing j U) :
    ∃ L, rendered C (measure A d i j e) U L ∧
      ∀ {a} {W : Input S i a} {u : Plan A d i j e W} {l : Allowance j},
        l.Applies u →
        ∀ N, (∀ᶠ s in (U : Filter (A.alcove d).Spot), s.meter.Cap l.tag l.r N) →
        ∀ y, ‖L (MarkCH.inject C.rep W y)‖ ≤ l.K * N * ‖y‖ := by
  obtain ⟨L,k⟩ := h.completion g C
  exact ⟨L, rendered.mk h.purse (fun x => (k x).2.1) (fun x => (k x).1),
    fun {_ W u l} a => (k W).2.2 u l.order l.pos a.rate⟩

/-- Shipped: any exporting channel. Caps only needed at the image
aperture of this shipment. -/
theorem Channel.finish (h : Channel p i j e)
    {U : Ultrafilter b.Spot} (hi : (U : Filter b.Spot) ≤ b.season)
    (g : ∀ (t : RateTag), t.j = j → ∀ r : ℝ, 0 < r →
      ∃ N, ∀ᶠ s in (U : Filter b.Spot), s.meter.CapAt (rx f.width 1) t r N) :
    ∃ L, rendered C (shipped p i j e) U L ∧
      ∀ {a} {W : Input S i a} {u : Plan A d i j e W} {l : Allowance j},
        l.Applies u →
        ∀ N, (∀ᶠ s in (U : Filter b.Spot), s.meter.CapAt (rx f.width 1) l.tag l.r N) →
        ∀ y, ‖L (MarkCH.inject C.rep W y)‖ ≤ l.K * N * ‖y‖ := by
  obtain ⟨L,k⟩ := h.compact.delivery h.sa h.pg C hi g
  exact ⟨L, rendered.mk h.sent (fun x => (k x).1) (fun x => (k x).2.1),
    fun {_ W u l} a => (k W).2.2 u l.order l.pos a.rate⟩

theorem Channel.broadcast_step (h : Channel p i j e)
    {F : Matinee b} (v : F.Valid) (z) :
    v.redeem (shipped p i j e z) = broadcast p i j e C v (boardStep C z) := by
  suffices g : v.redeem ∘ₗ shipped p i j e = broadcast p i j e C v ∘ₗ boardStep C from
    LinearMap.congr_fun g z
  refine MarkCH.inject_ext _ fun _ x y => ?_
  simp only [LinearMap.comp_apply,boardStep_inject]
  exact (h.step C v x y).symm

/-- Shipped horizontal prices. -/
theorem Channel.air (h : Channel p i j e)
    {F : Matinee b} (v : F.Valid) (x) :
    ∀ᶠ z in replay C x, v.redeem (shipped p i j e z) = broadcast p i j e C v x := by
  simp_rw [h.broadcast_step C v]
  exact replay_poly C F.dim _ (fun W => h.continuous C v W)
    (broadcast_degree p i j e C v) x

theorem Compact.air (h : Compact A d i j e) [R.Valid]
    (g : (A.alcove d).Scaffold)
    (room : Chamber A d i j e ((charged R).sign A d i j e))
    {F : Matinee (A.alcove d)} (v : F.Valid) (x) :
    ∀ᶠ z in replay C x, v.redeem (measure A d i j e z) =
      feature C ((charged R).sign A d i j e) F x := by
  have eq : v.redeem ∘ₗ measure A d i j e =
      feature C ((charged R).sign A d i j e) F ∘ₗ boardStep C := by
    refine MarkCH.inject_ext _ fun _ W y => ?_
    simp only [LinearMap.comp_apply,boardStep_inject]
    exact h.feature_step g room v C W y
  filter_upwards [replay_poly C F.dim (feature C _ F)
    (fun W => room.feature_continuous C v W) (feature_degree C) x] with z hz
  exact (LinearMap.congr_fun eq z).trans hz

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
