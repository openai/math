module
-- OAI.NumberTheory.EllipticRank changes: Ukulele; sparse.

public import OAI.NumberTheory.RankCircuits.Bard.Cab
public import OAI.NumberTheory.RankCircuits.Bard.Bale
public import OAI.NumberTheory.RankCircuits.MW.Rotor.Interface

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

namespace Archive

open MW Arena ScaleSeq
variable [PlaceAPI] [SQ.Passage] (z : Archive)

open scoped Square.CastFees
local notation "ρ" => topS.res

open Cabinet

/-- Harp rotor price. -/
@[trop_unfold] abbrev harpPrice := (Q 1000001)⁻¹

abbrev harpRotor : Rotor z.harpCab z.harpStage where
  b := gS
  η := harpPrice
  below := by change _ < QS 1000002; trop
  price := by change _ ∧ _ ∧ (QS 1000002).Mod _; trop
  grid := by change 1 ≺ₐ[(QS 1000002).v] (masterN z.E : ℝˢ); trop

theorem harpB : z.harpRotor.B = z.main.G.res gS.v := rfl

theorem harpP : z.harpRotor.p = z.main.G.res (1/(2*harpPrice)) := rfl

theorem harpCap : z.harpRotor.Cap baleCap := by
  change 0 ≤ baleCap ∧ gS.Mod baleCap; trop

structure Pigment (α : Ink) : Prop where
  seed : Seed z.E α
  unit : z.harpRotor.q α =ₐ[gS.v] 1

-- As in EC.SmallSeed, dense points on a single axis
private theorem knob (E : EC.Env) {t : ℝˢ} (n : 0 ≤ t) :
    ∃ (α : Ink) (v : ℝˢ), Seed E α ∧ tint E α = v^2 ∧
      |v-t| ≤ std (E.C : ℝ) := by
  standardize with n
  let y : EuclideanSpace ℝ (Fin E.r) := EuclideanSpace.single ⟨0,E.r_pos⟩ t
  have yt : ‖y‖ = t := by simp [y,abs_of_nonneg n]
  obtain ⟨p,h,b⟩ := E.dense y
  obtain ⟨α,rfl⟩ := EC.pr_surjective p
  refine ⟨α,‖E.vec (EC.pr α)‖, E.seed.nsmul_mem h _, rfl, ?_⟩
  rw [← yt]
  rw [dist_eq_norm] at b
  exact (abs_norm_sub_norm_le _ _).trans b

theorem exists_pigment : ∃ α, z.Pigment α := by
  let t := hsqrt (z.main.n / harpPrice)
  obtain ⟨α,v,s,q,e⟩ := knob z.E (t:=t) (by unfold t; trop)
  refine ⟨_,s,?_⟩
  change harpPrice * tint z.E α / ((z.main.n:ℝˢ)/1) =ₐ[_] 1
  rw [q]
  have d : t^2 = z.main.n / harpPrice := by unfold t; trop
  have l : v/t =ₐ[gS.v] 1 := by xtrop only [d,e,(v-t)/t]
  have en : harpPrice * v^2 / ((z.main.n:ℝˢ)/1) = (v/t)^2 := by
    rw [div_pow,d]; field_simp
  rw [en]; xtrop only [l]

variable {z} {α : Ink}

theorem Pigment.mark (h : z.Pigment α) : z.harpRotor.Mark α :=
  ⟨h.seed.paint, show gS.Mod _ from by trop only [h.unit]⟩

theorem Pigment.neg (h : z.Pigment α) : z.Pigment (-α) :=
  ⟨h.seed.neg, by rw [Rotor.q_neg]; exact h.unit⟩

theorem Pigment.charge (h : z.Pigment α) :
    (z.harpRotor.charge α).val =ₐ[gS.v] 1 := by
  rw [h.mark.eq]
  change (z.main.G.res (z.harpRotor.q α)).val =ₐ[_] 1
  rtrop only [h.unit]

variable {m : ℕˢ}

theorem Pigment.splash (h : z.Pigment α) (m_ : gS.Mod m) :
    z.harpRotor.Mark (m • α) ∧
    (z.harpRotor.charge (m • α)).val =ₐ[gS.v] (m:ℝˢ)^2 := by
  have s := h.seed
  have v : Seed z.E (m • α) := by
    generalize z.E = E at *
    standardize with s
    rw [map_nsmul]
    exact nsmul_mem s _
  have e : z.harpRotor.q (m • α) = (m:ℝˢ)^2 * z.harpRotor.q α := by
    rw [Rotor.q,tint_nsmul,Rotor.q]; ring
  have t : z.harpRotor.q (m • α) =ₐ[gS.v] (m:ℝˢ)^2 := by xtrop only [e,h.unit,m_]
  have mark : z.harpRotor.Mark (m • α) := ⟨v.paint, show gS.Mod _ from by trop⟩
  rw [mark.eq]
  refine ⟨mark,?_⟩
  change (z.main.G.res (z.harpRotor.q (m • α))).val =ₐ[_] _
  rtrop only [t,m_]

end Archive
end OAI.NumberTheory.RankCircuits
