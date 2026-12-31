module

public import OAI.NumberTheory.Langlands.LatticeModifications.Drum.Saturate
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Both

/-!
# Tinting

Score translation on raw arrays descends to Regions using bounded-cost
trays at any fixed tolerance (no uniform tightness as tolerance tends
to zero is required).
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Real Filter _root_.Topology

private theorem via_eps (x y C : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → |x - y| ≤ ε * C) : x = y := by
  have hl : Tendsto (fun ε => ε * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ))).mul_const C (a := 0)
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (ge_of_tendsto hl (eventually_nhdsWithin_of_forall h)))

private lemma middle {ε w y z a b : ℝ} (he : 0 < ε) (hw : 0 ≤ w)
    (e : z = w * y) (ya : y ≤ a) (zb : z ≤ b) (gy : a - y < ε) (gz : b - z < ε) :
    |b - w * a| ≤ ε * (w + 1) := by
  rw [abs_le]
  constructor
  · linarith [mul_le_mul_of_nonneg_left gy.le hw]
  · linarith [mul_le_mul_of_nonneg_left ya hw,mul_nonneg he.le hw]

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {f : Fleet R p} (d : Drum S I) (r : Station I l y) (D : ∀ i, Vox R p (C i))
  (P : Reserve) (A : Badges) (t : d.Tape A)
variable (n : ℕ)

private lemma compare_sales [U.CI] [Serre.Available.{u}]
    {sites : I → Type} {x y : Capsule C sites} {hx : x.Valid U} {hy : y.Valid U}
    {v L h a a'} (ha : x.Sold hx v L h a) (ha' : y.Sold hy v L h a')
    {w : ℝ} (hw : 0 ≤ w) (ok : ∀ X, x.ListOK U L X ↔ y.ListOK U L X)
    (eq : ∀ X b c, x.Quote v L h b X → y.Quote v L h c X → rk c = w * rk b) :
    rk a' = w * rk a := by
  refine via_eps _ _ (w + 1) fun ε he => ?_
  obtain ⟨X,b,c,hb,ba,gb,hc,ca,gc⟩ := Capsule.sold_both ok ha ha' he
  rw [gap, inf_eq_right.mpr ba] at gb
  rw [gap, inf_eq_right.mpr ca] at gc
  exact middle he hw (eq _ _ _ hb hc) (rk_mono ba) (rk_mono ca) gb gc

namespace Drum

open CategoryTheory.Langlands

variable {d r D P A t n} {q : Gears} {s s' : Badge → ℝ}
    {L : Set (Σ i, r.poses A i)} {X : ∀ i, Finset (r.poses A i)}

local notation "c" => d.capsule r D q P A t
local notation "col" => d.dyed r D q P A t

lemma ok_color :
    (col s).ListOK U L X ↔ (c).ListOK U L X := by
  let w := exp (∑ b ∈ A, (-s) b)
  have hw : 0 < w := exp_pos _
  have eq i : (col s).mass i = w * (c).mass i := by
    rw [mass_eq,mass_eq]
    exact quota_tip ..
  constructor
  · rintro ⟨⟨k,hk⟩,h⟩
    refine ⟨⟨k/w,?_⟩,h⟩
    filter_upwards [hk] with i hi
    rwa [div_mul_eq_mul_div, le_div_iff₀ hw, mul_assoc, mul_comm _ w, ← eq]
  · rintro ⟨⟨k,hk⟩,h⟩
    refine ⟨⟨w*k,?_⟩,h⟩
    filter_upwards [hk] with i hi
    rw [eq, mul_left_comm _ w, mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hw.le

variable [Serre.Available.{u}] {v : Viewport U} {h : ℝ}
  {a : (d.dyed r D q P A t s).aerial.Pic v}
  {a' : (d.dyed r D q P A t s').aerial.Pic v}
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [VelocityKit.{0}] [BT.AptAPI.{0}] [MixAPI.{0}] [ScaleScoreAPI]
  (hf : ColorFast r D A U f)

include hf

lemma ColorFast.quotes
    (hl : ∀ᶠ i in U.f, ∀ x, (⟨i,x⟩ : Σ i, r.poses A i) ∈ L → r.Court A n i x)
    (hX : (col s).Quote v L h a X) (hX' : (col s').Quote v L h a' X) :
    rk a' = exp (∑ b ∈ A, (s b - s' b)) * rk a := by
  obtain ⟨k,hk⟩ := (ok_color.mp hX.toListOK).card
  let g := s' - s
  obtain ⟨B,hB⟩ : ∃ B, ∀ b ∈ A, max |s b| |g b| ≤ B :=
    (A.finite_toSet.image (fun b => max |s b| |g b|)).bddAbove.imp
      (fun _ hb _ h => hb ⟨_, h,rfl⟩)
  rw [show ∑ b ∈ A, (s b - s' b) = -(∑ b ∈ A, g b) by
    simp [g,Finset.sum_sub_distrib]]

  let w := exp (-(∑ b ∈ A, g b))
  refine via_eps _ _ (|h| * k) fun ε he => ?_
  have ha := hX.shows.tendsto
  have ha' := hX'.shows.tendsto
  have h0 := (ha'.sub (ha.const_mul w)).abs
  refine le_of_tendsto h0 ?_
  filter_upwards [hk, hX.sub, hl, hf.translated d P t n B he] with i hi sub court tr
  have hw := v.width_pos i
  let z : Spray r A n i (X i) := {
    W := v.W i
    H := v.width i * |h|
    x := fun j => j.val
    h := fun _ => v.width i * h
    court j := court _ (sub _ j.2)
    nonneg := by positivity
    le _ := mul_le_mul_of_nonneg_left (le_abs_self _) hw.le
  }
  have eq (u) : z.sale d D P t (fun _ => u) = rk ((col u).trays v X h i) :=
    congrArg rk (Finset.sup_attach _ (fun x => (col u).item v i x h))
  have bound := tr z (fun _ => s)
    (fun _ b hb => (max_le_iff.mp (hB b hb)).1) g
    (fun b hb => (max_le_iff.mp (hB b hb)).2)
  change |rk ((col s').trays v X h i) / ((c).sound v).scale i -
    w * (rk ((col s).trays v X h i) / ((c).sound v).scale i)| ≤ _
  have hp := ((c).sound v).scale_pos i
  rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hp, div_le_iff₀ hp]
  rw [eq,eq,show s + g = s' by exact add_sub_cancel ..] at bound
  refine bound.trans ?_
  rw [Spray.pot, Fintype.card_coe, ← d.mass_eq _ _ _ _ _ D q]

  change ε * (v.width i * |h| * _ * _) ≤
    ε * _ * (v.width i * (c).unit i)
  linarith only [mul_le_mul_of_nonneg_left hi
    (show 0 ≤ ε * v.width i * |h| by positivity)]

lemma ColorFast.finish [U.CI] : Tinting U d r D q P A t where
  mono := hf.cut_mono d P t
  raw n B ε he := by
    filter_upwards [hf.translated d P t n B he] with i hi ι _ x hx s hs g hg W H hH h hh
    dsimp only
    rw [mass_eq, mul_assoc, mul_assoc ε, ← mul_assoc H]
    exact hi ⟨W,H,x,h,hx,hH,hh⟩ s hs g hg
  rank := by
    intro n L hl s s' _ _ v h a a' ha ha'
    refine compare_sales (sites := r.poses A) ha ha' (exp_pos _).le ?_ ?_
    · exact fun _ => ok_color.trans ok_color.symm
    · exact fun _ _ _ => hf.quotes hl

end Drum

public theorem Fleet.Rigorous.tint [Serre.Available.{u}] [VelocityKit.{0}]
    [BT.AptAPI.{0}] [MixAPI.{0}] [ScaleScoreAPI]
    (rig : f.Rigorous) (fb : f.Feedback) (hc : f.Clarity l) :
    Fleet.Tint.{u} f l := by
  intro I U _ y r C _ _ _ _ _ _ _ D mem q P A d t hr _
  exact Drum.ColorFast.finish (U := U) (f := f) ⟨rig,mem,hc,fb,hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications
