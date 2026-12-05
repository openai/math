module
public import OAI.Yamabe.Monopole.TorusLift
public import OAI.Yamabe.Monopole.GaugeQuotients

namespace OAI

/-!
# Connected diagonal centralizers in effective gauge group
-/
@[expose] public noncomputable section
namespace Yamabe.Monopole

namespace DiagonalTorus

/-- Map to effective gauge group (four-element kernel). -/
def gauge : DiagonalTorus →* GaugeGroup := GaugeGroup.proj0.comp lift

theorem gauge_apply (d) : gauge d = GaugeGroup.proj0 (lift d) := rfl

@[fun_prop] theorem continuous_gauge : Continuous gauge :=
  GaugeGroup.proj0_cover.continuous.comp continuous_lift

/-- First ineffective sign. -/
def k1 : DiagonalTorus := ![-1,1,-1,-1]

/-- Second ineffective sign. -/
def k2 : DiagonalTorus := ![1,-1,-1,1]

theorem lift_k1 : lift k1 = GaugeGroup.k1 := by
  apply CoveringGaugeGroup.ext
  · intro i; fin_cases i <;> simp [k1, GaugeGroup.k1, Sp1.diag_neg]
  · rfl

theorem lift_k2 : lift k2 = GaugeGroup.k2 := by
  apply CoveringGaugeGroup.ext
  · intro i; fin_cases i <;> simp [k2, GaugeGroup.k2, Sp1.diag_neg]
  · rfl

theorem gauge_eq_one (d) :
    gauge d = 1 ↔ d = 1 ∨ d = k1 ∨ d = k2 ∨ d = k1 * k2 := by
  rw [gauge_apply, GaugeGroup.proj0_eq_one, ← lift_k1, ← lift_k2,
    ← map_one lift, ← map_mul]
  simp only [lift_injective.eq_iff]

end DiagonalTorus

/-- Image of the diagonal, enlarged to all of Sp(1) on factors in `s`. -/
def Centralizer (s : Finset (Fin 3)) : Subgroup GaugeGroup :=
    (LiftedCentralizer s).map GaugeGroup.proj0

theorem DiagonalTorus.gauge_mem (d : DiagonalTorus) (s) : DiagonalTorus.gauge d ∈ Centralizer s :=
  ⟨_, DiagonalTorus.lift_mem d s, rfl⟩

namespace Centralizer

variable {s s' : Finset (Fin 3)}

theorem mono (h : s ⊆ s') : Centralizer s ≤ Centralizer s' :=
  Subgroup.map_mono (LiftedCentralizer.mono h)

theorem ker_le (s) : GaugeGroup.proj0.ker ≤ LiftedCentralizer s := by
  intro g hg
  rcases (GaugeGroup.proj0_eq_one _).mp hg with rfl | rfl | rfl | rfl
  · exact one_mem _
  · rw [← DiagonalTorus.lift_k1]; apply DiagonalTorus.lift_mem
  · rw [← DiagonalTorus.lift_k2]; apply DiagonalTorus.lift_mem
  · rw [← DiagonalTorus.lift_k1, ← DiagonalTorus.lift_k2, ← map_mul]; apply DiagonalTorus.lift_mem

theorem proj_mem (s) (g : CoveringGaugeGroup) :
    GaugeGroup.proj0 g ∈ Centralizer s ↔ g ∈ LiftedCentralizer s := by
  constructor
  · rintro ⟨x,hx,e⟩
    have h : x⁻¹ * g ∈ GaugeGroup.proj0.ker := by
      change GaugeGroup.proj0 _ = 1
      rw [map_mul, map_inv, e, inv_mul_cancel]
    simpa using mul_mem hx (ker_le s h)
  · exact fun hg => ⟨_,hg,rfl⟩

theorem empty : Centralizer ∅ = DiagonalTorus.gauge.range := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [LiftedCentralizer.empty] at hx
    rcases hx with ⟨d,rfl⟩
    exact ⟨d,rfl⟩
  · rintro _ ⟨_,rfl⟩; apply DiagonalTorus.gauge_mem

theorem univ : Centralizer Finset.univ = ⊤ := by
  apply top_unique
  intro g _
  rcases GaugeGroup.proj0_surjective g with ⟨_,rfl⟩
  rw [proj_mem, LiftedCentralizer.univ]; trivial

theorem conj_diag {g} (hg : g ∈ Centralizer s) :
    ∃ d, ∃ k ∈ Centralizer s, k * DiagonalTorus.gauge d * k⁻¹ = g := by
  rcases hg with ⟨x,hx,rfl⟩
  rcases LiftedCentralizer.conj_diag hx with ⟨d,k,hk,rfl⟩
  exact ⟨d,GaugeGroup.proj0 k,⟨k,hk,rfl⟩,by simp [DiagonalTorus.gauge_apply]⟩

theorem compact (s) : IsCompact (Centralizer s : Set GaugeGroup) :=
  (LiftedCentralizer.closed s).isCompact.image GaugeGroup.proj0_cover.continuous

theorem closed (s) : IsClosed (Centralizer s : Set GaugeGroup) := (compact s).isClosed

instance (s) : CompactSpace (Centralizer s) :=
  isCompact_iff_compactSpace.mp (compact s)

instance (s) : PathConnectedSpace (Centralizer s) := by
  have h : IsPathConnected (LiftedCentralizer s : Set CoveringGaugeGroup) :=
    isPathConnected_iff_pathConnectedSpace.mpr (inferInstance : PathConnectedSpace (LiftedCentralizer s))
  exact isPathConnected_iff_pathConnectedSpace.mp (h.image GaugeGroup.proj0_cover.continuous)

end Centralizer

theorem TorusAngles.comm_proj (t : TorusAngles) (k : CoveringGaugeGroup) :
    Commute (DiagonalTorus.lift t.diag) k ↔ GaugeGroup.proj0 k ∈ Centralizer t.roots := by
  rw [commU, Centralizer.proj_mem]

theorem TorusAngles.comm_cen (t : TorusAngles) {g} (hg : g ∈ Centralizer t.roots) :
    Commute (DiagonalTorus.gauge t.diag) g := by
  rcases hg with ⟨x,hx,rfl⟩
  exact ((t.commU _).mpr hx).map GaugeGroup.proj0

namespace Weight

theorem char_inl (a b c) (d) :
    Weight.char (.inl (a,b,c)) d =
      d 0 ^ (![1,-1] a : ℤ) * d 1 ^ (![1,-1] b : ℤ) * d 2 ^ (![1,-1] c : ℤ) := by
  simp [char_apply, Fin.prod_univ_four, coeff]

theorem char_inr (a b u) (d) :
    Weight.char (.inr (a,b,u)) d =
      d 0 ^ (![1,-1] a : ℤ) * d 1 ^ (![2,0,-2] b : ℤ) * d 3 ^ (![1,-1] u : ℤ) := by
  simp [char_apply, Fin.prod_univ_four, coeff]

private theorem pm (i) : (-1:Circle) ^ (![1,-1] i : ℤ) = -1 := by
  fin_cases i <;> simp

private theorem even (i) : (-1:Circle) ^ (![2,0,-2] i : ℤ) = 1 := by
  fin_cases i <;> simp [zpow_ofNat, pow_two]

theorem char_k1 (w : Weight) : w.char DiagonalTorus.k1 = 1 := by
  rcases w with ⟨a,b,c⟩|⟨a,b,u⟩ <;> simp [char_inl, char_inr, DiagonalTorus.k1, pm]

theorem char_k2 (w : Weight) : w.char DiagonalTorus.k2 = 1 := by
  rcases w with ⟨a,b,c⟩|⟨a,b,u⟩ <;> simp [char_inl, char_inr, DiagonalTorus.k2, pm, even]

end Weight

namespace DiagonalTorus

theorem gauge_eq_one_iff_char (d : DiagonalTorus) :
    gauge d = 1 ↔ ∀ w : Weight, w.char d = 1 := by
  rw [gauge_eq_one]
  constructor
  · rintro (rfl|rfl|rfl|rfl) w <;> simp [Weight.char_k1, Weight.char_k2]
  · intro h
    have e : d 0 * d 1 * d 2 = 1 := by
      simpa [Weight.char_inl] using h (.inl (0,0,0))
    have a : d 0 = (d 0)⁻¹ := by
      have : (d 0)⁻¹ * d 1 * d 2 = 1 := by
        simpa [Weight.char_inl] using h (.inl (1,0,0))
      exact mul_right_cancel (mul_right_cancel (e.trans this.symm))
    have b : d 1 = (d 1)⁻¹ := by
      have : d 0 * (d 1)⁻¹ * d 2 = 1 := by
        simpa [Weight.char_inl] using h (.inl (0,1,0))
      exact mul_left_cancel (mul_right_cancel (e.trans this.symm))
    have hc : d 2 = (d 0 * d 1)⁻¹ := (inv_eq_of_mul_eq_one_right e).symm
    have hu : d 3 = (d 0)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      simpa [Weight.char_inr] using h (.inr (0,1,0))
    have pm (x : Circle) (hx : x = x⁻¹) : x = 1 ∨ x = -1 := by
      rw [eq_inv_iff_mul_eq_one, ← Circle.coe_inj, Circle.coe_mul, Circle.coe_one,
        mul_self_eq_one_iff] at hx
      exact Or.imp Circle.ext Circle.ext hx
    rcases pm _ a with ha|ha <;> rcases pm _ b with hb|hb
    · left; funext i; fin_cases i <;> simp [hc,hu,ha,hb]
    · right; right; left; funext i; fin_cases i <;> simp [hc,hu,ha,hb,k2]
    · right; left; funext i; fin_cases i <;> simp [hc,hu,ha,hb,k1]
    · right; right; right; funext i; fin_cases i <;> simp [hc,hu,ha,hb,k1,k2]

end DiagonalTorus
end Yamabe.Monopole

end

end OAI
