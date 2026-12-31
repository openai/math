module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom.FacetPlay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.WovenMap
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.RedExact

/-!
# Reducing into a slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [Loft A]
  {c : Backdrop T} [c.Valid] {S : Static} {b : MountOp S B.R} [Braced b]
  (L : Loom c A b) (s : Side) {X Y : Shape c.sky} {i j : Alphabet}

/-- Reduction of a board predicate. -/
def spatter (X : Shape c.sky) (d : Spot c b i) : L.Cut X i :=
  Classical.epsilon (fun x => ∀ s,
    L.facet s x = (L.r s).drop c (s.form X.thick) (raw d))

theorem facet_spatter (X : Shape c.sky) (d : Spot c b i) :
    L.facet s (L.spatter X d) = (L.r s).drop c (s.form X.thick) (raw d) := by
  have h := (L.r .low).paired_red (L.r .high) (native c.q X.thick)
    (show (board c).mem (raw d) from d.ofDual.2)
  rw [turn_inflate L.ne'] at h
  obtain ⟨x,hx,hx'⟩ := L.has_pair h
  have k : ∃ y : L.Cut X i, ∀ s,
      L.facet s y = (L.r s).drop c (s.form X.thick) (raw d) :=
    ⟨x, fun | .low => hx | .high => hx'⟩
  exact Classical.epsilon_spec k s

theorem spatter_mono (X : Shape c.sky) :
    Monotone (fun d : Spot c b i => L.spatter X d) := by
  intro x y h
  rw [← L.facet_le .low, facet_spatter, facet_spatter]
  exact (L.r .low).mono_red _ (show raw y ≤ raw x from h)

theorem spatter_st (X : Shape c.sky) (d : S.Cut i) :
    L.spatter X ((field c b).st d) = (L.base.slot X).st d := by
  apply L.facet_inj .low
  rw [facet_spatter, raw_st, facet_st]

theorem spatter_push (X : Shape c.sky) (p : Port i j) (d : Spot c b i) :
    L.spatter X ((field c b).push p d) = (L.base.slot X).push p (L.spatter X d) := by
  obtain ⟨k,g,rfl⟩ := p.exists_gate
  apply L.facet_inj .low
  rw [facet_spatter, raw_push, MountOp.coach_trans, MountOp.coach_left, MountOp.coach_gate,
    Rack.push_trans, facet_gate, facet_left, facet_spatter,lhs,drop,
    ← iso_red, ← iso_red, red_cyl]

theorem crop_spatter (m : Y.Starts X) (d : Spot c b i) :
    (L.base.crop m).cut (L.spatter X d) = L.spatter Y d := by
  apply L.facet_inj .low
  rw [facet_crop,facet_spatter,facet_spatter]
  exact (((L.r .low).fits_slot (inflate c.q X.thick) (b.spark i)).bound.widen_eq
    (letter_anti (c := c) (p := Y.thick) m) _).symm

theorem rk_of_zero (h : (L.base.slot X).rank = 0) (x : L.Cut X i) :
    rk x = 0 := le_antisymm ((Rack.rk_le_rank _ x).trans h.le) (rk_nonneg x)

theorem rk_spatter (X : Shape c.sky) (d : Spot c b i) :
    rk (L.spatter X d) = (L.base.slot X).rank * rk d := by
  rcases (L.base.slot X).rank_spec with h|h
  · rw [L.rk_of_zero h,h,zero_mul]
  rw [h,one_mul]
  apply mul_left_cancel₀ ((L.law.slot_rank X).mp h).ne'
  rw [← L.colen_rk,facet_spatter,drop,colen_red,mass_inflate,
    mass_spark, ← one_raw,X.side.mass_form]
  rfl

/-- Independent lift, by panel cage identity. -/
theorem colen_mix (d : Spot c b i) (x : L.Cut X j) :
    (L.facet s ((L.base.slot X).push (.left i j) (L.spatter X d) ⊓
      (L.base.slot X).push (.right i j) x)).colen =
      rk d * (L.facet s x).colen := by
  have hx := L.fits s x
  have eqn : ((L.r s).M.cagePan (raw d) (L.facet s x)).colen = _ :=
    (L.r s).M.colen_cagePan hx.bound (raw d)
  rw [mass_spark, ← one_raw,
    (L.r s).M.cagePan_eq hx.le] at eqn
  rw [facet_inf,facet_left,facet_right,facet_spatter,lhs,rhs, ← map_sup,
    WireSys.ArithModel.colen_panIso]
  exact eqn

theorem rk_mix {k : Alphabet} {p : Port i k} {q : Port j k} (h : p.Apart q)
    (d : Spot c b i) (x : L.Cut X j) :
    rk ((L.base.slot X).push p (L.spatter X d) ⊓ (L.base.slot X).push q x) =
      rk d * rk x := by
  conv_lhs =>
    rw [← h.left_pair, Rack.push_trans]
    rhs; rhs
    rw [← h.right_pair, Rack.push_trans]
  rw [← Rack.push_inf,Rack.rk_push]
  rcases (L.base.slot X).rank_spec with hz|hz
  · rw [L.rk_of_zero hz,L.rk_of_zero hz,mul_zero]
  apply mul_left_cancel₀ ((L.law.slot_rank X).mp hz).ne'
  rw [← L.colen_rk,L.colen_mix,L.colen_rk,mul_left_comm]

theorem spatter_inf (X : Shape c.sky) {k : Alphabet} {p : Port i k} {q : Port j k} (h : p.Apart q)
    (x : Spot c b i) (y : Spot c b j) :
    L.spatter X ((field c b).push p x ⊓ (field c b).push q y) =
      (L.base.slot X).push p (L.spatter X x) ⊓ (L.base.slot X).push q (L.spatter X y) := by
  apply eq_of_le_of_rk_ge
  · rw [← spatter_push, ← spatter_push]
    exact Monotone.map_inf_le (L.spatter_mono _) _ _
  · rw [L.rk_mix h, rk_spatter, rk_spatter, mul_left_comm]
    exact le_of_eq (congrArg _ (spot_indep c b h x y).symm)

theorem spatter_sup (X : Shape c.sky) {k : Alphabet} {p : Port i k} {q : Port j k} (h : p.Apart q)
    (x : Spot c b i) (y : Spot c b j) :
    L.spatter X ((field c b).push p x ⊔ (field c b).push q y) =
      (L.base.slot X).push p (L.spatter X x) ⊔ (L.base.slot X).push q (L.spatter X y) := by
  symm
  apply eq_of_le_of_rk_ge
  · rw [← spatter_push, ← spatter_push]
    exact Monotone.le_map_sup (L.spatter_mono _) _ _
  · have rk_sup {i : Alphabet} (x y : L.Cut X i) :
        rk (x ⊔ y) = rk x + rk y - rk (x ⊓ y) :=
      eq_sub_of_add_eq (rk_sup_add_rk_inf _ _)
    rw [rk_sup, ← L.spatter_inf X h, ← spatter_push, ← spatter_push]
    simp only [rk_spatter]
    rw [← mul_add, ← mul_sub, ← rk_sup_add_rk_inf,add_sub_cancel_right]

@[instance_reducible]
def reduce (X : Shape c.sky) : Beam (field c b) (L.base.slot X) where
  cut := L.spatter X
  monotone := fun h => L.spatter_mono X h
  bound i := ⟨(L.base.slot X).rank,(L.base.slot X).rank_nonneg, fun x y _ => by
    rw [rk_spatter,rk_spatter,mul_sub]⟩
  cut_push := L.spatter_push X
  cut_st := L.spatter_st X
  cut_box h x d := by rw [L.spatter_inf X h, spatter_st]
  cut_hull h x d := by rw [L.spatter_sup X h, spatter_st]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Loom
