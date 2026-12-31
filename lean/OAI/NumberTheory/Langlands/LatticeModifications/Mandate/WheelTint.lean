module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Cab.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Hue

/-!
# Width alignment of the unary wings of the wheel

We check `Hue` for peak pressure. Unary wing paints are
horizontal polar lines, clearing the stock criterion as a function of
width at just the two hub indices.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open PIT Supply Ministry


variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable {I : Type} {M : Machine I} {P : Site l y}
variable {Ω : Worth.Mask S}

namespace Site

variable (P) in
lemma legend_polar (R : Province l) (j : ℕ) (G : Face)
    (hs : ∀ c ∈ G, (c : Col).1 = j) (x : G → ℝ) :
    S.clock.bleed ((R.legend y j).paint P.t G x) =
      P.polar G x := by
  have a : G.focus j x = x := by
    ext i
    rw [Face.focus_apply, ite_eq_left (hs i i.property)]
  change S.clock.bleed (P.t.sched.paint G (G.focus j x)) = _
  rw [a]
  exact S.clock.bleed_tint (fun i : G => P.t.side i) _ _


lemma Good.pos_totalDim (h : P.Good) : 0 < S.clock.totalDim := by
  have := h.panels
  exact Finset.sum_pos (fun i _ => h.dim i) Finset.univ_nonempty

end Site

lemma extend_here (s t : PIT.Station I) {x : Qty} (hx : s.F.supports x) :
    s.F.extendTo t.F (s.here x) = t.here x := by
  funext i
  rw [Face.extendTo_apply, Face.extend_apply]
  split
  · rfl
  · rename_i hi
    change 0 = (x i : ℝ)
    rw [hx i hi, Rat.cast_zero]

namespace Cab

variable (r : Cab M P)

lemma wing_face (d : Bool) : (wing r.wheel P.s d).F = P.F.onSlots {P.s.slot d} := rfl

lemma wing_polar (e : Eagle P.s Ω) (d : Bool) (x) :
    S.clock.bleed ((r.floor e).color d x) = P.polar _ x :=
  P.legend_polar _ _ _ (fun _ hc =>
    Finset.mem_singleton.mp (Finset.mem_filter.mp hc).2) x

lemma hue (e : Eagle P.s Ω) (h : P.Good) :
    Clerk.Hue (r.floor e) P.feather.paint where
  panels := h.panels
  dim := h.pos_totalDim
  ap _ := rfl
  band h' := h.band h'
  left h' := h' P.i'
  right h' := h' P.j'
  color {d x} hx := by
    rw [r.wing_polar, ← extend_here _ r.wheel hx]
    exact P.polar_extend (Finset.filter_subset ..) _

lemma broad {e : Eagle P.s Ω} (h : P.Good) (he : e.Valid)
    (hr : e.rent = P.rent)
    {g} (hg : P.Clear g) {x : Qty} {j : ℝ} (hx : P.F.White x) (hj : 0 < j)
    (hx' : g * j ≤ x P.i) (hy' : g * j ≤ x P.j) :
    Clerk.Broad e r.wheel P.feather.paint x j := by
  refine ⟨hx,hj,?_⟩
  rw [he.wide,hr]
  exact h.wide hg (fun i => Rat.cast_nonneg.mpr (hx.nonneg i)) hj hx' hy'

end Cab

namespace Site

lemma side_sub (P : Site l y) (d : Bool) : P.side d ⊆ P.F := by
  cases d; exact P.left; exact P.right

lemma Good.slot_side (h : P.Good) (d) :
    (P.side d).slots = {P.s.slot d} := by
  cases d; exact h.left; exact h.right

lemma Good.slot (h : P.Good) (d) {c} (hc : c ∈ P.side d) : c.1 = P.s.slot d := by
  cases d; exact h.slot_x hc; exact h.slot_y hc

lemma Good.wing (h : P.Good) (d) :
    P.F.onSlots {P.s.slot d} = P.side d := by
  ext c
  rw [Face.onSlots, Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hc,x⟩ => ?_,fun hc => ⟨P.side_sub _ hc, h.slot d hc⟩⟩
  rcases Finset.mem_union.mp hc with c|c <;> cases d
  · exact c
  · exact False.elim (h.sane.diff ((h.slot_x c).symm.trans x))
  · exact False.elim (h.sane.diff (x.symm.trans (h.slot_y c)))
  · exact c

end Site


namespace Cab
variable (r : Cab M P)

lemma side (h : P.Good) (d) : (wing r.wheel P.s d).F = P.side d :=
  h.wing d

lemma wing_color (h : P.Good) (e : Eagle P.s Ω) (d) (x : Qty) :
    (r.floor e).color d ((wing r.wheel P.s d).here x) =
    (r.period e.P d).paint ((r.station (P.side d)).here x) :=
  congrArg (fun G => (e.P.legend y (P.s.slot d)).paint P.t G (fun c => x c))
    (r.side h d)

lemma period_polar (h : P.Good) (R : Province l) (d) (x) :
    S.clock.bleed ((r.period R d).paint x) = P.polar _ x :=
  P.legend_polar R (P.s.slot d) (P.side d) (fun _ => h.slot d) x

lemma yaw_iff (h : P.Good) (e : Eagle P.s Ω) (d) (x : Qty) (f) :
    Clerk.Yaw (r.floor e) d x f ↔
    (P.side d).White x ∧ e.P.O.Live ((r.period e.P d).paint ((r.station (P.side d)).here x)) f := by
  rw [← wing_color _ h]
  exact ⟨fun k => ⟨r.side h d ▸ k.white,k.live⟩,
    fun k => ⟨(r.side h d).symm ▸ k.1,k.2⟩⟩

end Cab

private lemma side_white {F : Face} {z : ℕ} (h : F.slots = {z})
    {u : F → ℚ} (h0 : 0 ≤ u) (i : F) (hi : 0 < u i) :
    F.White (F.extend u) where
  supports := F.supports_extend u
  nonneg := Face.extend_nonneg h0
  positive r hr := by
    have hs : i.val.1 ∈ F.slots := Finset.mem_image_of_mem _ i.property
    rw [h, Finset.mem_singleton] at hs hr
    rw [hr,← hs]
    exact ⟨i.val.2,by rw [Face.extend_apply, dite_eq_left i.property]; exact hi⟩

lemma Layout.Weak.white_x {L : Layout P} (g : L.Weak) (h : P.Good) :
    P.X.White (P.X.extend L.hx) :=
  side_white h.left g.nn_x P.i (Rat.cast_pos.mp (g.left_pos h))

lemma Layout.Weak.white_y {L : Layout P} (g : L.Weak) (h : P.Good) :
    P.Y.White (P.Y.extend L.hy) :=
  side_white h.right g.nn_y P.j (Rat.cast_pos.mp (g.right_pos h))


lemma Cab.period_paint (r : Cab M P) (h : P.Good) (R : Province l) (d) :
    (r.period R d).paint = P.t.sched.paint (P.side d) := by
  apply LinearMap.ext
  intro x
  change P.t.sched.paint _ ((P.side d).focus (P.s.slot d) x) = _
  apply congrArg
  funext i
  exact (Face.focus_apply ..).trans (ite_eq_left (h.slot d i.property))

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
