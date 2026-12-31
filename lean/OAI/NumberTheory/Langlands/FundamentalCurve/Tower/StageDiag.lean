module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DiagLength
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# The diagonal-length theorem: certificates at smaller levels

Use **full** addresses also for smaller levels, and understand all
formulas as factoring through the address projection. This is enough
also for asserting continuity and compact-uniform limits on the smaller
levels: `TimeGroup.isProperMap_map`. Smaller-level profiles used via
pullback; see `TimeGroup.kappa_preserving`.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open ArithmeticIntersections Arith TimeGroup
open scoped Ac
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {J : Type} [Finite J] {X : B.R.N} {y i : J} {L : T.Level}
    {z z' : T.Z}

private theorem actAt_lift
    {x : (T.prod J).pred X} (hx : (T.stages fun _ => L).mem x)
    (j : J) {g : T.Z} (h : TimeGroup.map L.proj g = 1) :
    T.act (T.here j g) x = x := by
  rcases g with ⟨b,k⟩
  have : b = 1 := congrArg Prod.fst h
  subst b
  exact T.mem_stage.mp (T.mem_stages.mp hx j) k
    ((L.proj_eq_one k).mp (congrArg Prod.snd h))

namespace DiagLaws
variable (D : T.DiagLaws y i) (hi : i ≠ y)
include D hi

theorem residue_lift (h : TimeGroup.map L.proj z = TimeGroup.map L.proj z')
    {x : (T.prod J).pred X} (hx : (T.stages fun _ => L).mem x) :
    T.residue y i z x = T.residue y i z' x := by
  have e := D.residue_act (T.here y (z' * z⁻¹)) z' x
  rw [actAt_lift hx _ (by rw [map_mul, map_inv, h, mul_inv_cancel]),
    T.here_ne hi, mul_one, T.here_self, mul_inv_rev, inv_inv, inv_mul_cancel_right] at e
  exact e.trans (T.mem_const.mp ((D.tangent z').mem x) _)

theorem val_lift (h : TimeGroup.map L.proj z = TimeGroup.map L.proj z')
    (s : ℝ) {V : B.R.N → Type} {I : Type} (t : PPTrial V I X)
    (x : ∀ {Y}, V Y → (T.prod J).pred Y)
    (hx : ∀ {Y} (v : V Y), (T.stages fun _ => L).mem (x v)) (a : I → ℝ) :
    (T.diagRead y i z s).val t x a = (T.diagRead y i z' s).val t x a := by
  have e := D.val_act (T.here i (z'⁻¹ * z)) z' s t x a
  simp only [T.here_ne hi.symm, T.here_self, inv_one, one_mul, mul_inv_cancel_left,
    scale_one, actAt_lift (hx _) i (g := z'⁻¹ * z)
      (by rw [map_mul, map_inv, h, inv_mul_cancel])] at e
  exact e

theorem residue_stages (z)
    {x : (T.prod J).pred X} (hx : (T.stages fun _ => L).mem x) :
    (T.stages fun _ => L).mem (T.residue y i z x) := by
  refine T.mem_stages.mpr fun j => T.mem_stage.mpr fun k hk => ?_
  have hk' : TimeGroup.map L.proj (1,k) = 1 :=
    Prod.ext rfl ((L.proj_eq_one k).mpr hk)
  have g (j' : J) : TimeGroup.map L.proj (T.here j (1,k) j') = 1 := by
    by_cases h : j'=j
    · rw [h, T.here_self, hk']
    · rw [T.here_ne h, map_one]
  rw [actAt_eq, ← D.residue_act, actAt_lift hx _ hk']
  exact D.residue_lift hi (by simp [g]) hx

end DiagLaws

namespace Atlas
variable {A : T.Atlas} [A.Valid] {w : NNReal} {f : Profile L.K}

theorem VerticalLaws.jet_stages (V : A.VerticalLaws y) (hf : f.mass ≤ w)
    {x : (T.prod J).pred X} (hx : (T.stages fun _ => L).mem x) :
    (T.stages fun _ => L).mem (A.jet y w (f.pull L.proj) x) := by
  have hf' : (f.pull L.proj).mass ≤ w := by rwa [f.mass_pull _ L.proj_surjective]
  refine T.mem_stages.mpr fun j => T.mem_stage.mpr fun k hk => ?_
  have hk' : TimeGroup.map L.proj (1,k) = 1 :=
    Prod.ext rfl ((L.proj_eq_one k).mpr hk)
  by_cases hj : y = j
  · subst j
    have : (f.pull L.proj).right (1,k) = f.pull L.proj := by
      ext z
      rw [Profile.right_apply, Profile.pull_apply, Profile.pull_apply, map_mul, map_inv,
        hk', inv_one, mul_one]
    rw [V.act_y hf', this]
  · rw [actAt_eq, V.act hf' x (T.here_ne hj _), actAt_lift hx _ hk']

theorem DiagArcLaws.wCut_stages (Laws : A.DiagArcLaws y i) (V : A.VerticalLaws y)
    (D : T.DiagLaws y i) (hi : i ≠ y) (hf : f.mass ≤ w)
    {x : (T.prod J).pred X} (hx : (T.stages fun _ => L).mem x) :
    (T.stages fun _ => L).mem ((A.arc y i).wCut w (f.pull L.proj) x) := by
  have hf' : (f.pull L.proj).mass ≤ w := by rwa [f.mass_pull _ L.proj_surjective]
  have : (f.pull L.proj).right 1 = f.pull L.proj := by ext z; simp
  simpa only [Laws.residue_jet hf', this] using D.residue_stages hi 1 (V.jet_stages hf hx)

end Atlas

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
