module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.EtchLimit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.Canvas
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Rack.PolarBase

/-!
# Half and replica-to-scalar
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

omit [Kit] in
private theorem normalized {p x y r b t z : ℝ} (hp : 0 ≤ p)
    (h : Crook p x y r b t z) :
    r/p - x/p * (y/p) ∈ Set.Icc 0 (2*(b/p) - x/p) := by
  rcases hp.eq_or_lt with e|e
  · simp [← e]
  constructor
  · field_simp
    linarith only [h.lower]
  · field_simp
    linarith only [h.upper]

open _root_.MeasureTheory

variable [Bend]

theorem corr (x : L.Cut X i) (y : L.Cut X j) :
    ∀ᵐ z ∂c.sky.κ,
      L.base.frac (L.pairCut x y) z - L.base.frac x z * L.base.frac y z ∈
        Set.Icc 0 (2*L.base.frac (x ⊓ L.base.half X) z - L.base.frac x z) := by
  filter_upwards [L.bent x y (.refl X) le_rfl] with z h
  exact normalized (X.thick.nonneg z) h

theorem halfLaw : L.base.HalfLaw where
  half_le x := by
    filter_upwards [L.corr x x] with z h
    exact sub_nonneg.mp (h.1.trans h.2)
  correlation h x y := by
    have a := L.law.occ_push h.pair (L.pairCut x y)
    unfold pairCut at a
    rw [Rack.push_inf,← Rack.push_trans,← Rack.push_trans,h.left_pair,h.right_pair] at a
    filter_upwards [L.corr x y,a] with z hy hz
    unfold Surface.frac
    rw [hz]
    exact hy

theorem half_canvas (l : L.base.Lenses) : (L.canvas l).HalfLaw :=
  ⟨L.halfLaw.half_le,L.halfLaw.correlation⟩

omit [Bend] in
private theorem rk_by_occ {x : L.Cut X i} {y : L.Cut X j}
    (h : (L.base.occ x).toFun ≤ᵐ[c.sky.κ] (L.base.occ y).toFun) :
    rk x ≤ rk y := by
  rcases (L.base.slot X).rank_spec with k | k
  · rw [L.rk_of_zero k x,L.rk_of_zero k y]
  apply le_of_mul_le_mul_left _ ((L.law.slot_rank X).mp k)
  change L.base.len x ≤ L.base.len y
  rw [L.law.len_eq,L.law.len_eq]
  exact X.side.mass_mono h

theorem replica (w : L.Cut X i) :
    ∃ (Z : Shape c.sky) (m : Z.Starts X), Z.side = X.side ∧
      rdist w (L.base.into m ⊤) ≤ (L.base.slot X).toRack.apartDist w w := by
  let Z : Shape c.sky := ⟨X.side,L.base.occ w ⊓ X.thick⟩
  have le : Z.thick ≤ X.thick := inf_le_right
  have m : Z.Starts X := Filter.Eventually.of_forall le
  let t : L.Cut X i := L.base.into m ⊤
  refine ⟨Z,m,rfl,?_⟩
  have e : Z.thick.toFun =ᵐ[c.sky.κ] (L.base.occ w).toFun :=
    (L.law.occ_le w).mono fun _ h => min_eq_left h
  have eq : (L.base.occ t).toFun =ᵐ[c.sky.κ] (L.base.occ w).toFun := by
    filter_upwards [L.law.occ_into m (⊤ : L.Cut Z i),L.law.occ_top (X := Z) (A := i),e]
      with z k a b
    exact k.trans (a.trans b)
  have a : rk (L.pairCut w w) ≤ rk (w ⊓ t) := by
    apply rk_by_occ
    filter_upwards [L.bent w w m le,e] with z g k
    have r := g.mark
    rwa [k,sub_self,abs_zero,add_zero] at r
  change rdist w t ≤ _
  unfold Rack.apartDist rdist gap
  rw [Rack.rk_push,Rack.rk_push]
  refine add_le_add (sub_le_sub le_rfl a) (sub_le_sub (L.rk_by_occ eq.le) ?_)
  rwa [inf_comm t w, inf_comm ((L.base.slot X).push (.right i i) w)]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
