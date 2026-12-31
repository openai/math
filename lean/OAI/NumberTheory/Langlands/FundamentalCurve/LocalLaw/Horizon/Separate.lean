module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Spin
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Cog
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Rose
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.WaveOps

/-!
# Separate moving simple ideals

Peak blowup gives a mixed spectral witness; trace then isolates
cross terms in the quadratic equation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

open Kernel Set Filter Topology LieAlg
open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {S : UDual G → Prop} {d : UDual G → ℝ} {H : Set G}
variable {X : UDual G} {c b : Cut G} {A B : Rose G}

lemma Peak.mixed_witness [RowPW G] (P : Peak S d H)
    {g h : G} (hg : g ∉ H) (hh : h ∉ H) :
    ∃ X, S X ∧ (X.ρ h⁻¹ - 1)*(X.ρ g⁻¹ - 1) ≠ 0 := by
  obtain ⟨f,s,n⟩ := P.mixed g h hg hh
  by_contra! k
  have c a : Continuous (fun x => f (x*a)) :=
    s.continuous.comp (continuous_id.mul continuous_const)
  apply n
  suffices (fun x => f (x*(g*h)) + f x) = fun x => f (x*g) + f (x*h) by
    simpa only [one_mul] using congrFun this 1
  refine RowPW.ext ((c _).add s.continuous) ((c _).add (c _)) (fun X => ?_)
  rw [row_add,row_add,row_right _ s.continuous,row_right _ s.continuous,
    row_right _ s.continuous,mul_inv_rev,map_mul]
  by_cases e : row X f = 0
  · simp [e]
  have a := k X (s.support X e)
  rw [sub_mul,one_mul,mul_sub,mul_one,sub_eq_zero,sub_eq_iff_eq_add] at a
  rw [a,mul_add,mul_sub,mul_one]
  abel

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma spins_cut (o : OnCut c X) : Spins o.ρ o.diff := o.rep.ρ_exp

def Rose.rep (A : Rose G) (X : UDual G) := X.ρ.comp A.a.toMonoidHom

variable [T2Space G]

lemma spins_rose (a : A.Visible c) (o : OnCut c X) :
    Spins (A.rep X) (o.diff.comp a.p.up) := by
  have e : A.rep X = o.ρ.comp (A.toCut c).toMonoidHom := by
    ext1 x
    exact (o.eq _).symm
  rw [e]
  exact (spins_cut o).pre _

variable (M : Gear S d)

def wheel (a : A.Visible c) : Wheel A.A M.V :=
  turn a.p.down (M.j c)

lemma angular_wheel (hc : c.Detected S) (a : A.Visible c) : Angular (wheel M a) :=
  angular_turn _ _ (M.angular _ hc)

lemma wheel_finer (hc : c.Detected S) (hb : b.Detected S) (f : Fac b c)
    (a : A.Visible c) :
    wheel M (a.finer f) = wheel M a := by
  refine LinearMap.ext (fun x => M.natural hb hc f.f f.eq
    ((a.finer f).p.down.toLinearMap.adjoint x)
    (a.p.down.toLinearMap.adjoint x) (fun z => ?_))
  rw [LinearMap.adjoint_inner_left,LinearMap.adjoint_inner_left]
  exact congrArg _ ((a.finer f).p.down_natural a.p _ (A.inc_natural f) z)

omit [T2Space G] [IsTopologicalGroup G] [CompactSpace G] in
lemma pulse_cut (hc : c.Detected S) (hx : S X) (o : OnCut c X) (v : M.V) :
    pulse (M.j c) o.diff v = (-(d X * (d X+1)) * ‖v‖^2) • 1 :=
  M.square _ hc _ hx o _ v

private lemma pair (hc : c.Detected S) (hx : S X) (o : OnCut c X)
    (a : A.Visible c) (b : B.Visible c) (n : a.p.bed ≠ b.p.bed)
    {g h} (k : (A.rep X g - 1)*(B.rep X h - 1) ≠ 0)
    (x y v) : ⟪wheel M a x v,wheel M b y v⟫ = 0 := by
  obtain ⟨u,w,ne⟩ := (spins_rose a o).cross (spins_rose b o) k
  obtain ⟨_,z,p⟩ := exists_packet (M.j c) v
  let d₁ x := o.diff (a.p.up x)
  let d₂ y := o.diff (b.p.up y)
  have pos : 2 * tau (d₂ w*d₂ w*(d₁ u*d₁ u)) ≠ 0 := by
    rw [tau_cross (d₁ u) (d₂ w) (o.rep.diff_skew _) (o.rep.diff_skew _)]
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ (norm_ne_zero_iff.mpr ne))
  have t : tau (d₁ x*d₂ y) = 0 :=
    cyclic.one (o.diff.comp a.p.up) (fun z =>
      a.p.commutes _ (a.p.separate b.p n y) z) x
  refine (mul_eq_zero.mp (show 2 * _ * _ = (0:ℝ) from ?_)).resolve_left pos
  rw [wheel,wheel,p.prod, Finset.mul_sum]
  trans tau (d₁ x * pulse (M.j c) o.diff v * d₂ y) * ⟪u,u⟫ * ⟪w,w⟫
  · rw [p.energy,Finset.mul_sum,Finset.sum_mul,map_sum,Finset.sum_mul,Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ =>
      (cyclic.cross o.diff a.p b.p n x y (z i) u w).symm)
  · rw [pulse_cut M hc hx, mul_smul_comm,mul_one,smul_mul_assoc,map_smul,t,
      smul_zero,zero_mul,zero_mul]

lemma separate [RowPW G] (P : Peak S d H) (hc : c.Detected S)
    (a : A.Visible c) (b : B.Visible c) (n : a.p.bed ≠ b.p.bed)
    (ma : A.Moving H) (mb : B.Moving H) (x y) :
    wheel M b y * wheel M a x = 0 := by
  refine angular_mul_zero (angular_wheel M hc a) _ ((angular_wheel M hc b).skew _)
    (fun z v => ?_) x
  obtain ⟨g,hg⟩ := ma
  obtain ⟨h,hh⟩ := mb
  obtain ⟨X,hx,k⟩ := P.mixed_witness hh hg
  rw [← map_inv, ← map_inv] at k
  obtain ⟨_,he,⟨f⟩,⟨o⟩⟩ := with_cut hc hx
  rw [← wheel_finer M hc he f, ← wheel_finer M hc he f b]
  refine pair M he hx o (a.finer f) (b.finer f) ?_ (g:=g⁻¹) (h:=h⁻¹) k z y v
  intro e
  apply n
  rw [← Rose.bed_map a f, ← Rose.bed_map b f,e]

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
