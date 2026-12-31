module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Sketch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.TagDensity
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Orders.Brackets
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Ordinary

/-! # All pairs admit sketches -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing

open CategoryTheory Sites Forms HeckeLFunctions

variable {k : Type} [Field k] {D : Display k}
variable {P : Type} [AddCommGroup P] [Module ℝ P] [Lattice P]
  [IsOrderedAddMonoid P] {L : Orders D P} [L.Law]
variable (X : D.Test)

lemma traces (h : L.Brackets) (p : P) :
    ∃ (s : L.S) (ρ : P), 0 ≤ ρ ∧ L.Fits s ρ ∧
      ∀ ε : ℝ, 0 < ε → ∃ E, L.Trace s X p (ε • ρ) E := by
  obtain ⟨s,σ,hσ,_,fs,a⟩ := h p⁺ (posPart_nonneg _)
  obtain ⟨t,τ,hτ,_,ft,b⟩ := h p⁻ (negPart_nonneg _)
  refine ⟨s ⊔ t,σ+τ, add_nonneg hσ hτ, (fs.mono le_sup_left).add (ft.mono le_sup_right), ?_⟩
  intro ε he
  obtain ⟨_,_,_,ha⟩ := a X ε he
  obtain ⟨_,_,_,hb⟩ := b X ε he
  rw [smul_add, ← posPart_sub_negPart p, sub_eq_add_neg]
  rw [← Nat.cast_one (R := ℝ)] at ha hb
  exact ⟨_, ((ha.trace Nat.one_pos).res le_sup_left).add
    ((hb.trace Nat.one_pos).res le_sup_right).neg⟩

variable [Points k] [Points.HeightAPI k] [Points.AccessAPI k]
variable {n : ℕ} [NeZero n] {K : Kit k} {b : Bunch K.G.Z n} {X}
  {F : Panel K b X.base.unop} {m : Metering K} {d : Deco X.base.unop}

theorem exists_sketch (h : L.Brackets) (r : Reach L X d)
    (g : ∀ v, ∃ x : Symbol d, F.Tagged (m.marking b) x ((m.marking b).vector v))
    (v : m.Valid) (f : K.Fresh b)
    (t : K.T n) (p : P) :
    ∃ x z, Sketch F m r t p x z := by
  obtain ⟨s,ρ,hρ,fρ,a⟩ := traces X h p
  have step i : ∃ x E, Close m t (toll i) x ∧ Writes L X F s x p (toll i • ρ) E := by
    obtain ⟨x,hx⟩ := Panel.near_tensor g t (toll_pos i)
    obtain ⟨E,hE⟩ := a _ (toll_pos i)
    obtain ⟨d,hd,_⟩ := F.ordinary_tensor d f v x (lt_add_one _)
    refine ⟨x, Trop.map (incCut L X F s).hom d - E,hx.le,d,hd,?_⟩
    rwa [sub_sub_cancel]
  choose x E hx hE using step
  exact ⟨x,_,s,ρ,toll,hρ,fρ,toll_pos,toll_lim,hx,fun i => ⟨_,hE i,rfl⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing
