/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.MW.Desk.Levy
public import OAI.NumberTheory.RankCircuits.MW.Mill.Meets
public import OAI.NumberTheory.RankCircuits.Flags.Mesh

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.MW.Desk

open NSA Growth HX HX.Obj Square Square.Curve
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [C.Compact]
variable {t : Roof G} {W : Curve C H t} [W.Graded]
variable {D : Desk W} {X : C.Obj}
open scoped Bounds

namespace Label
variable (A : D.Label X)

open Tally

def receipt (U V) := A.raw V - D.slope * D.delta U V

@[legal] theorem legal_receipt : Legal A.receipt := by unfold receipt; legal

theorem pull {U V} (v : U ≤ V) {P} (best : ∀ Q, A.receipt V Q ≤ A.receipt V P)
    (Q) : A.receipt U Q ≤ₐ[G.res t.h.v] A.receipt U (Q ⊓ P) := by
  have sort := (Hom.id X).delta_stop_pass U Q V P
  have pre (U) : (Hom.id X).preimage U = U := by ext; simp
  have im (U) : (Hom.id X).image U = U := by
    apply eq_of_forall_ge_iff; intro; rw [Hom.image_le,pre]
  simp only [Hom.stop, Hom.pass, im,pre, inf_of_le_left v, sup_of_le_right v] at sort
  have k :
      D.slope * D.delta U (Q ⊓ P) + D.slope * D.delta V (Q ⊔ P) ≤
        D.slope * D.delta U Q + D.slope * D.delta V P := by
    rw [← mul_add, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ D.slope_nn
    cash only [sort] unfold [delta]
  unfold receipt at *
  trop -triggers only [k,A.raw_super Q P, best (Q ⊔ P)]

theorem repair_cells (s : Grain G) (small : G.res (hcard s.cell) ≼ₐ[G.res t.h.v] 1)
    (F : X.Flag) :
    ∃ Y : X.Flag, Y.On s ∧ ∀ i : s.cell,
      A.deg (F.cut (s.right i)) + A.bump ≤ₐ[G.res t.h.v]
        A.receipt (F.cut (s.right i)) (Y.cut (s.right i)) := by
  obtain ⟨v,lv,b⟩ := (stocked_sub (fun _ : s.cell => X)).max
    (fun i => A.receipt (F.cut (s.right i))) (by unfold receipt; rich)
  let p := fun i j => if s.right j ≤ s.right i then v j else ⊤
  have lp : Legal p := by unfold p; legal
  have self (i) : Sub.meet (p i) ≤ v i := by simpa [p] using Sub.meet_le (p i) i
  have m : Flag.Nested (fun i => Sub.meet (p i)) := by
    intro i j h
    exact Sub.meet_mono (fun k => by
      split_ifs <;> try simp
      exfalso; cash)
  refine ⟨Flag.steps s _ m, Flag.steps_on .., ?_⟩
  intro i; rw [Flag.steps_cut_right]
  obtain ⟨U,e⟩ := A.recovery (F.cut (s.right i))
  rw [e]
  refine (AlmostLE.of_le (b i U)).trans ?_
  have k : A.receipt (F.cut (s.right i)) (v i) -
      A.receipt (F.cut (s.right i)) (Sub.meet (p i)) ≤ₐ[G.res t.h.v] 0 := by
    have eq := meet_telescope (A.receipt (F.cut (s.right i))) (p i) (v i)
    rw [inf_eq_right.mpr (self i)] at eq
    rw [← eq]
    focus_sum; intro j
    by_cases h : s.right j ≤ s.right i
    · rw [show p i j = v j by simp [p,h]]
      trop -triggers only [A.pull (F.antitone h) (b j) (v i ⊓ strip (p i) (past j))]
    · rw [show p i j = ⊤ by simp [p,h], inf_top_eq,sub_self]; exact .of_le le_rfl
  trop -triggers only [k]

/-- Raw normalized flag height as seen by this label. -/
def cost (F : X.Flag) := -F.lift A.raw
@[legal] theorem legal_cost : Legal A.cost := by unfold cost; legal

namespace Home
variable {A} (h : A.Home)
include h

theorem dim : X.dim = D.unit := by
  have : X.dim / D.unit = 1 := h.size
  cash

theorem cost {F} {r} (hf : F.box r) (m : r ≼ₐ[D.r.val] 1) :
    (A.levy h.size).cost F ≤ₐ[D.r] A.cost F := by
  change F.lift A.rate ≤ₐ[D.r] -F.lift A.raw
  layer x
  rw [Flag.cut_zero]
  split
  · rename_i z
    rw [A.rate_top h.size]
    by_cases xlow : x ≤ -r
    · rw [hf.low xlow,A.rate_top h.size]; left; cash
    · exact Or.inr ⟨by trop -triggers only [h.raw_le (F.cut x), h.balanced.top],by trop⟩
  · rw [A.rate_bot,A.raw_bot]
    by_cases high : r < x
    · rw [hf.high high,A.rate_bot,A.raw_bot]; left; cash
    · exact Or.inr ⟨by trop -triggers only [h.raw_le (F.cut x)],by trop⟩

theorem repair_grid {s : Grain G} (small : G.res (hcard s.cell) ≼ₐ[G.res t.h.v] 1)
    {r : ℝˢ} (pos : 0 ≤ r) (m : r ≼ₐ[D.r.val] 1) (low : s.lo = -r) (high : s.hi = r)
    {F : X.Flag} (hf : F.On s) :
    ∃ Y : X.Flag, Y.On s ∧
      A.cost Y + D.slope * (F.d₁ Y / D.unit) ≤ₐ[D.r] (A.levy h.size).cost F := by
  obtain ⟨Y,y,c⟩ := A.repair_cells s small F
  refine ⟨Y,y,?_⟩
  unfold Label.cost Levy.cost
  layer x
  rcases s.cases x with u|u|⟨i,ii⟩
  · have z : x ≤ 0 := by cash
    left; rw [Flag.cut_zero,ite_eq_left z,hf.low u,y.low u]
    simp
  · have z : ¬ x ≤ 0 := by cash
    left; rw [Flag.cut_zero,ite_eq_right z,hf.high u,y.high u]
    simp
  · have tick : A.deg (F.cut x) + A.bump ≤ₐ[D.r]
        A.raw (Y.cut x) - D.slope * ((F.cut x).leak (Y.cut x) + (Y.cut x).leak (F.cut x) : G.R)
          / D.unit := by
      rw [hf.cell ii,y.cell ii,mul_div_assoc]
      change _ ≤ₐ[D.r] A.receipt _ _
      rtrop only [c i]
    refine Or.inr ⟨?_,by trop only [ii.inside,low,high,m]⟩
    rw [Flag.cut_zero]
    dsimp only [levy]
    split
    · rw [A.rate_top h.size]
      trop +ring -triggers only [tick,h.rate_eq (F.cut x),h.balanced.bump,h.balanced.top]
    · rw [A.rate_bot,A.raw_bot]
      trop +ring -triggers only [tick,h.rate_eq (F.cut x),h.balanced.bump]

omit h in
private theorem grid {r : ℝˢ} (pos : 0 ≤ r) (m : r ≼ₐ[D.r.val] 1) :
    ∃ (s : Grain G), G.res (hcard s.cell) ≼ₐ[G.res t.h.v] 1 ∧
      s.lo = -r ∧ s.hi = r ∧ s.Fine ((D.slope.val ^ 2)⁻¹) := by
  let e := (D.slope.val ^ 2)⁻¹
  have ep : 0 < e := by unfold e; rtrop
  have me : t.h.Mod e⁻¹ := by unfold e slope; rtrop
  let s := Grain.mesh G (-r) r e (by cash) ep
  have hw : s.HasMesh (-r) r (min (r - -r) (e/2)) e := Grain.mesh_spec
  refine ⟨s, ?_,hw.lo,hw.hi,hw.fine⟩
  have card : (s.card : ℝˢ) ≤ (r - -r)/e + 2 := Grain.mesh_card
  have cc : (hcard s.cell : ℝˢ) ≤ s.card := by
    change _ ≤ (hcard s.index : ℝˢ)
    have fin := G.small_hFinite s.index
    standardize with fin
    exact_mod_cast Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  rtrop only [m,card,cc,ep,me]


/-- Lift reclipped costs back to raw ones (for height-bounded inputs, this
also recovers the point through any precision much smaller than slope). -/
theorem repair {r} (pos : 0 ≤ r) (m : r ≼ₐ[D.r.val] 1) {F : X.Flag} (hf : F.box r) :
    ∃ Y : X.Flag, Y.box r ∧
      A.cost Y + D.slope * (F.d₁ Y / X.dim) ≤ₐ[D.r] (A.levy h.size).cost F := by
  obtain ⟨s,small,l,u,g⟩ := grid pos m
  have w : F.Within s.lo s.hi := by rw [l,u]; exact hf
  obtain ⟨p,k⟩ := s.exists_pick_cut F (fun u => (A.levy h.size).rate u)
  obtain ⟨Y,y,bill⟩ := h.repair_grid small pos m l u (F.round_on p)
  have c : (A.levy h.size).cost (F.round p) ≤ (A.levy h.size).cost F :=
    w.round_lift_le p _ k
  refine ⟨Y,y.within.mono l.ge u.le,?_⟩
  obtain ⟨lo,hi⟩ := w.round_bounds p g
  have a := Flag.d₁_le_of_bracket lo hi
  have e :
      D.slope * (F.d₁ Y / X.dim) ≤
      D.slope * ((F.round p).d₁ Y / D.unit) +
      D.slope * max (G.res ((D.slope.val ^ 2)⁻¹)) 0 := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ D.slope_nn
    rw [h.dim] at a ⊢
    cash only [a,F.d₁_triangle (F.round p) Y]
  rtrop only [e,bill,c]

end Home
end Label
end OAI.NumberTheory.RankCircuits.MW.Desk
