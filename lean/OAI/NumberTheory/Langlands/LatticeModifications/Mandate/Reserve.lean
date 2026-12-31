module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Base
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face

/-!
# Sparse reserves

Even including the extra width premium 1, we can post a sparse
layout at the clearance rate itself. Uses strictness of the hub
inequalities. This gives one layout, suitable in particular for
every positive aperture and every width earning both hub reserves.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {P : Site l y}


open Filter Topology

namespace Site

lemma Clear.local {g : ℝ} (a : P.Clear g) :
    ∀ᶠ g' in 𝓝 g, P.Clear g' := by
  have p := lt_mem_nhds a.pos
  have s := (continuousAt_id.mul continuousAt_const).eventually
    (lt_mem_nhds a.stock)
  have b (k) := ((continuousAt_id.mul continuousAt_const).mul
    continuousAt_const).eventually (lt_mem_nhds (a.room k))
  filter_upwards [p,s,eventually_all.mpr b] with g' p' s' b'
  exact ⟨p',s',b'⟩

lemma Clear.excess {g : ℝ} (a : P.Clear g) :
    ∃ g' : ℚ, (g' : ℝ) < g ∧ P.Clear g' := by
  obtain ⟨t,ht,ts⟩ := exists_Ioc_subset_of_mem_nhds a.local (exists_lt _)
  obtain ⟨g',h,k⟩ := exists_rat_btwn ht
  exact ⟨g',k,ts ⟨h,k.le⟩⟩

end Site

namespace Layout

structure Reserve (L : Layout P) (g : ℚ) : Prop extends L.Weak where
  rate : 0 < g
  x : (L.C + 1) • L.hx = Pi.single P.i g
  y : (L.C + 1) • L.hy = Pi.single P.j g


lemma reserve (h : P.Good) {g : ℚ} (a : P.Clear g) :
    ∃ L : Layout P, L.Reserve g := by
  obtain ⟨g',hs,c⟩ := a.excess
  let d := g - g'
  have dpos : 0 < d := sub_pos.mpr (by exact_mod_cast hs)
  let L : Layout P := ⟨Pi.single P.i d,Pi.single P.j d,g'/d⟩
  have f : L.C * d = g' := div_mul_cancel₀ _ dpos.ne'
  have f' : (L.C + 1) * d = g := by rw [add_mul,f,one_mul,add_sub_cancel]
  have cp : 0 < L.C := div_pos (by exact_mod_cast c.pos) dpos
  refine ⟨L, coverWeak h c ?_ ?_ cp ?_ ?_, by exact_mod_cast a.pos, ?_, ?_⟩
  · exact Pi.single_nonneg.mpr dpos.le
  · exact Pi.single_nonneg.mpr dpos.le
  · have hx : L.hx P.i = d := Pi.single_eq_same ..
    exact le_of_eq (by unfold wx; rw [hx,← f]; simp)
  · have hy : L.hy P.j = d := Pi.single_eq_same ..
    exact le_of_eq (by unfold wy; rw [hy,← f]; simp)
  · change (_ : ℚ) • Pi.single _ _ = _
    rw [← Pi.single_smul, smul_eq_mul, f']
  · change (_ : ℚ) • Pi.single _ _ = _
    rw [← Pi.single_smul, smul_eq_mul, f']


variable {L : Layout P} {g : ℚ}

private lemma extend_scale {F : Face} {hx : F → ℚ} {c : ℚ} {i : F}
    (h : c • hx = Pi.single i g) (b : ℚ) :
    (c * b) • F.extend hx = Pi.single (i:Col) (g * b) := by
  rw [mul_comm c, mul_smul, ← map_smul, h]
  funext k
  rw [Pi.smul_apply, Face.extend_apply]
  by_cases hk : k = (i:Col)
  · subst k
    rw [dite_eq_left i.property, Subtype.coe_eta, Pi.single_eq_same, Pi.single_eq_same]
    exact mul_comm _ _
  · rw [Pi.single_eq_of_ne hk]
    split
    · rw [Pi.single_eq_of_ne (by exact fun e => hk (congrArg Subtype.val e)), smul_zero]
    · exact smul_zero _

lemma Reserve.ext_x (a : L.Reserve g) (b : ℚ) :
    ((L.C + 1) * b) • P.X.extend L.hx = Pi.single (P.i:Col) (g * b) :=
  extend_scale a.x b

lemma Reserve.ext_y (a : L.Reserve g) (b : ℚ) :
    ((L.C + 1) * b) • P.Y.extend L.hy = Pi.single (P.j:Col) (g * b) :=
  extend_scale a.y b

end Layout
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
