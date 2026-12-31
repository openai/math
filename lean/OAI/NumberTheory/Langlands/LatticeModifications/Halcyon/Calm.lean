module

public import OAI.NumberTheory.Langlands.Price.Complete
public import OAI.NumberTheory.Langlands.Price.Comparison
public import OAI.NumberTheory.Langlands.Price.Display
public import OAI.NumberTheory.Langlands.Price.Regular
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
public import OAI.NumberTheory.Langlands.BUPReflect

/-!
# Deforming a display with dense restriction

We work assuming price deformation as in `../../Price/Deformation/DeformationAPI`.
Let F : C → D be exact and have dense image up to isomorphism in the 'Pervades'
sense, measured at a fixed reference price R₀ on D.
Also take G : D → E, and a continuous family of prices S on E
on a connected parameter set. Assume:

* S pulls back all the way to C at every parameter.
* S pulls back to a complete price on D at one parameter; there
  the pullback mass is bounded by a multiple of R₀ mass, with
  bounded phase displacement.

Then S pulls back to a complete price on D at every parameter.
This criterion will help us lift a face-change equivalence to full
mode without having to match **all** wider prices by narrower ones.

For small changes in S, first deform on D with charge induced by G.
To check G still displays, sandwich imaginary charge functionals
(`Price.D`) between their values upstairs on E and downstairs on C;
then the associated r-functions agree by density.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Halcyon

open CategoryTheory DG Price

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

open Filter Topology

variable {C D E : TriCat.{0}} {F : C ⥤ D} {G : D ⥤ E}
  {P P' : Price C} {R R' R₀ : Price D} {S S' : Price E}

def Mirror (R₀ : Price D) (F : C ⥤ D) :=
  R₀.Pervades (fun X => ∃ Y, Nonempty (F.obj Y ≅ X))

private lemma eq_of_mirror (mirror : Mirror R₀ F) (f g : D → ℝ)
    {a b : ℝ}
    (hf : ∀ {X Y} (u : X ⟶ Y), |f Y - f X| ≤ a * R₀.cost u)
    (hg : ∀ {X Y} (u : X ⟶ Y), |g Y - g X| ≤ b * R₀.cost u)
    (on : ∀ x, f (F.obj x) = g (F.obj x)) (X : D) :
    f X = g X := by
  let k := max (a+b) 1
  let δ (Y) := f Y - g Y
  have hk : 0 < k := lt_of_lt_of_le zero_lt_one (le_max_right ..)
  have bound {Y Z} (u : Y ⟶ Z) : |δ Z - δ Y| ≤ k * R₀.cost u := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left (a+b) 1) (R₀.cost_nonneg _))
    dsimp [δ]
    exact abs_le.mpr (by
      have h := abs_le.mp (hf u)
      have j := abs_le.mp (hg u)
      constructor <;> linarith)
  by_contra w
  obtain ⟨Y, ⟨y, ⟨e⟩⟩, Z, u, v, cheap⟩ :=
    mirror X (|δ X| / k) (div_pos (abs_pos.mpr (sub_ne_zero.mpr w)) hk)
  have zero : δ (F.obj y) = 0 := sub_eq_zero.mpr (on y)
  have zero' := bound e.hom
  rw [R₀.cost_isIso, zero, sub_zero, mul_zero, abs_nonpos_iff] at zero'
  have high : |δ X| ≤ k * (R₀.cost u + R₀.cost v) := by
    have h := abs_le.mp (bound u)
    have j := abs_le.mp (bound v)
    exact abs_le.mpr (by constructor <;> linarith)
  exact ((lt_div_iff₀' hk).mp cheap).not_ge high

private lemma r_ascend (ex : TriCat.Exact F) (send : P.Sends R F 1)
    (charge : ∀ X, R.Z (F.obj X) = P.Z X) (p : ℝ) (X : C) :
    P.r p X ≤ R.r p (F.obj X) := by
  have h (q) : P.D q X ≤ R.D q (F.obj X) := by
    obtain ⟨A, B, a, b, t⟩ := P.exists_cut q X
    rw [P.D_eq (A := A) (B := B) ⟨a, b, t⟩, ← charge]
    exact R.turnIm_le_D_of_ext (t.map ex) (send.ge (P.high_ge a)) (send.low b)
  rw [P.r_eq, R.r_eq]
  exact add_le_add (h _) (h _)

private lemma inner (ex : TriCat.Exact F) (b : R.Display S G)
    (t : P.Display S (F ⋙ G)) : P.Display R F where
  exact := ex
  charge X := (b.charge _).symm.trans (t.charge X)
  high _ _ h := b.high_iff.mp (t.high h)
  low _ _ h := b.low_iff.mp (t.low h)

private lemma squeeze (mirror : Mirror R₀ F)
    (lf : TriCat.Exact F) (rt : TriCat.Exact G)
    (complete : R.Complete)
    (apex : P.Display S (F ⋙ G))
    (left : P.Sends R F 1) (right : R.Sends S G 1)
    (charge : ∀ X, S.Z (G.obj X) = R.Z X)
    (a : R₀.MapBounded R (𝟭 _)) (b : R₀.MapBounded S G) :
    R.Display S G := by
  have charge' X := (charge (F.obj X)).symm.trans (apex.charge X)
  have key (p) (X) : R.r p X = S.r p (G.obj X) := by
    obtain ⟨a', ha⟩ := a.cost (D.exact_id)
    obtain ⟨b', hb⟩ := b.cost rt
    refine eq_of_mirror mirror (R.r p) (fun X => S.r p (G.obj X))
      (fun u => (R.abs_r_sub_le_cost p u).trans (ha u))
      (fun u => (S.abs_r_sub_le_cost p (G.map u)).trans (hb u)) (fun Y => ?_) X
    exact le_antisymm (r_ascend rt right charge p _)
      (le_of_eq_of_le (apex.r p Y) (r_ascend lf left charge' p Y))
  refine Sends.display ⟨?_, ?_⟩ rt complete.regular charge
  · intro p X
    rw [sub_zero, R.ge_iff_r, S.ge_iff_r]
    exact fun h q hq => (key q X).symm.trans (h q hq)
  · intro p X
    rw [add_zero, R.low_iff_r, S.low_iff_r]
    exact fun h q hq => (key q X).symm.trans (h q hq)

variable [Price.Deformation]

def Rest (R₀ : Price D) (G : D ⥤ E) (S : Price E) :=
  ∃ R : Price D, R.Complete ∧ R.Display S G ∧ R₀.MapBounded R (𝟭 _)

private lemma smallChange (base : R.Display S G) (c : R.Complete)
    (near : S.Close S' (1/8)) :
    ∃ R' : Price D, R'.Complete ∧ (∀ X, S'.Z (G.obj X) = R'.Z X) ∧
      R.Disp R' (1/2) ∧ R.MapBounded R' (𝟭 _) := by
  let W (X : D) := S'.Z (G.obj X)
  have adj : IsCharge W := fun _ _ _ t => S'.add (t.map base.exact)
  have err : R.Error W (1/4) := fun X => by
    rw [← base.mass, ← base.charge]
    apply (near.error _).trans
    apply mul_le_mul_of_nonneg_right _ (S.mass_nonneg _)
    have k : Real.exp (1/8) ≤ 1 / (1 - 1/8) :=
      Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
    linarith
  obtain ⟨R', c', charge, arc⟩ :=
    Price.Deformation.exists_price R W (1/4) c adj (by norm_num) (by norm_num) err
  rw [← charge] at err
  have disp : R.Disp R' (1/2) := arc.mono (by
    rw [div_le_iff₀ Real.pi_pos]
    linarith [Real.arcsin_le_pi_div_two (1/4)])
  exact ⟨R', c', fun X => congrFun charge.symm X, disp,
    (disp.close err (by norm_num) le_rfl (by norm_num)).mapBounded⟩

private lemma step (mirror : Mirror R₀ F) (exactF : TriCat.Exact F)
    (apex : P.Display S (F ⋙ G)) (apex' : P'.Display S' (F ⋙ G))
    (near : S.Close S' (1/8)) (rest : Rest R₀ G S) :
    Rest R₀ G S' := by
  obtain ⟨R, c, right, bound⟩ := rest
  have left := inner exactF right apex
  obtain ⟨R', c', charge, disp, ahead⟩ := smallChange right c near
  have b : R₀.MapBounded S' G :=
    (bound.trans right.mapBounded).trans near.mapBounded
  refine ⟨R', c', squeeze mirror exactF right.exact c' apex' ?_ ?_ charge
    (bound.trans ahead) b, bound.trans ahead⟩
  · have k := (apex.close apex' near).symm.disp.sends
    exact ((k.trans left.sends).trans disp.sends).mono (by norm_num)
  · exact ((disp.symm.sends.trans right.sends).trans near.disp.sends).mono (by norm_num)

/-- Given a connected family of prices upstairs, with displays from
downstairs to upstairs for each parameter, realization by a complete price
in the middle propagates. -/
theorem stay {ι : Type*} [TopologicalSpace ι] {M : Set ι}
    {P : ι → Price C} {S : ι → Price E} {x y : ι}
    (mirror : Mirror R₀ F) (ex : TriCat.Exact F)
    (apex : ∀ j ∈ M, (P j).Display (S j) (F ⋙ G))
    (cont : ContinuousOn S M) (conn : IsPreconnected M)
    (hx : x ∈ M) (hy : y ∈ M) :
    Rest R₀ G (S x) → Rest R₀ G (S y) := by
  refine conn.induction₂' (fun i j => Rest R₀ G (S i) → Rest R₀ G (S j))
    (fun i hi => ?_) (fun _ _ _ _ _ _ h k r => k (h r)) hx hy
  have small : ∀ᶠ j in 𝓝[M] i, (S i).Close (S j) (1/8) :=
    (cont i hi).eventually ((S i).eventually_close (by norm_num))
  filter_upwards [small, self_mem_nhdsWithin] with j close hj
  exact ⟨step mirror ex (apex _ hi) (apex _ hj) close,
    step mirror ex (apex _ hj) (apex _ hi) close.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Halcyon
