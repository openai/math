module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Accounting
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Root
public import OAI.NumberTheory.Langlands.AG.EulerPositive
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.AmpleAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Source
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Transfer
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Dispatch
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Face
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb.Compare

/-!
# Calibration of the relay

We transfer not just classes on the total spaces, but also choices
of special-fiber cycle. This reduces both selection and measurement
to polynomial data.

For the monic cover `V`, with projection `θ` from the germ, compare
the two models for measuring special-fiber cycles:
* On the germ, our selected class scaled by `q^d`, where `d`
  is the number of coordinates.
* On the monic cover, the class of the selected factor, scaled by `q`.

These correspond by proper push in a neighborhood on the cover.
Indeed they both come by selection after specializing (Euler class of t)
some total classes. Selection and specialization are compatible with
proper push here. And the total classes correspond by our transfer
theorem (there we computed on the overlap with the raw model).

Thus the local degrees agree. On germ side we can rewrite this in
terms of the budget via the pitch-changing formula. On monic side
it is simply q times the cost (selected fiber multiplicity).
Canceling q gives the formula.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb

open _root_.CategoryTheory AG Space

open Wall Bin

variable {G : Ground}

namespace Vessel

open Langlands

variable {σ ρ : Type} {D : Raw G σ ρ} {M : Root D} (V : Vessel M)

abbrev S := Spec (box V.φ)
abbrev incl : V.S ⟶ V.E := Spec.map V.faceBox
def sel : Set V.S.Pt := ptSpec _ ⁻¹' V.palette

lemma square : IsPullback (π V.φ) V.incl (Spec.map face) (π V.χ) :=
  (changeBox_pushout _ _).spec.flip

def tick : (QC.unit V.E).Sec := clock.pull (π V.χ)

lemma pull_tick : D.ts = (V.tick ^ M.q).pull (Spec.map V.θ) := by
  apply QC.Sec.ext
  intro A y
  change y.hom D.t = (V.tick ^ M.q).eval (V.θ ≫ y)
  erw [QC.Sec.eval_pow, ← M.path_s, map_pow, ← V.into_θ]
  rfl

variable [Finite σ] [Finite ρ]
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AmpleAPI]

lemma specialize [Good V.E] [CarrierAPI G.k] :
    Edge (V.tick ^ M.q) V.incl ∧
      (eulerAt (V.tick ^ M.q) V.incl).eval (fundamental _) = (M.q : ℚ) • fundamental _ := by
  have h := (plane_smooth G.k (I σ ρ)).flat
  have h' := (plane_smooth G.k (J σ ρ)).flat
  have := h.rep.source
  have := h'.rep.source
  obtain ⟨edge, norm⟩ := clock_norm h'
  have e : Edge V.tick V.incl := edge.base V.square
  refine ⟨e.pow M.pos, ?_⟩
  rw [e.eval_pow M.pos, ← pull_fund (flat_proj V.mon) h]
  have cut := edge.eval_pull V.square (flat_proj V.mon) (fundamental _)
  rw [norm, pull_fund (flat_proj V.φ_mon) h'] at cut
  exact congrArg _ cut

section
variable (H : Geometry D) (φ : H.Y ⟶ V.S)
  (w : φ ≫ V.incl = H.i ≫ Spec.map V.θ)
include w

lemma compat (x : H.Y.Pt) (dx : iDim (ptMap φ x) = Nat.card (J σ ρ))
    (av : ptMap V.incl (ptMap φ x) ∈ Set.range (ptMap V.o)) :
    ptMap φ x ∈ V.sel ↔ ptMap H.i x ∈ D.sel := by
  refine V.match_palette ?_ ?_ (top_proj V.φ_mon _ dx)
  · rw [← ptSpec_ptMap, ← ptSpec_ptMap, ← ptMap_comp, ← w, ptMap_comp]
  · rw [← ptSpec_ptMap, ← ptMap_comp, ← w, ptMap_comp]
    exact (away_range ..).mp av

lemma price (over : φ ≫ π V.φ = M.specialMap H) (R : V.Split) :
    ∃ b, Selects (Nat.card (J σ ρ)) V.sel (fundamental _) b ∧
      localDegree (π V.φ) (H.y ≫ φ) b (fundamental _) = R.dispatch.cost := by
  have push : CategoryTheory.IsPushout (into V.χ) face V.faceBox (into V.φ) :=
    changeBox_pushout ..
  let x := push.desc V.dot origin (V.into_dot.trans face_origin.symm)
  have m : V.faceBox ≫ x = V.dot := push.inl_desc ..
  have n : into _ ≫ x = origin := push.inr_desc ..
  have y : H.y ≫ φ = here x := by
    apply V.square.hom_ext
    · rw [Category.assoc, over, M.special_site, π, here_restrict, n]
    · rw [Category.assoc, w, ← Category.assoc, H.lift, V.site, incl, here_restrict, m]
  have z : x.hom (seed _) = 0 := by
    rw [← show V.faceBox.hom (seed _) = seed _ from changeBox_seed ..]
    change (V.faceBox ≫ x).hom _ = 0
    rw [m, V.dot_seed]
  have := plane_qp G.k (J σ ρ)
  rw [y, R.cost]
  exact reward V.φ_mon R.mf R.prod (plane_smooth ..) V.sel
    (fun y dy => R.mask _ (top_proj V.φ_mon _ dy)) x n z

end

variable [CarrierAPI G.k] [AffineEtaleAPI G.k]
  [ChartDimAPI G.k] [ChartChow G.k] [ChartNormalization G.k]

theorem calibrated {H : Geometry D} (W : M.FieldView H) (R : V.Split)
    {a b} (ab : H.Lands a b) :
    (R.dispatch.cost : ℚ) = (M.q : ℚ)^Nat.card ρ * H.budget b := by
  let φ := V.square.lift (M.specialMap H) (H.i ≫ Spec.map V.θ) (by
    rw [Category.assoc, π, ← Spec.map_comp, V.into_θ, M.via_face])
  have over : φ ≫ π V.φ = M.specialMap H := V.square.lift_fst ..
  have w : φ ≫ V.incl = H.i ≫ Spec.map V.θ := V.square.lift_snd ..
  have site : (H.y ≫ H.i) ≫ Spec.map V.θ = here V.dot := by rw [H.lift, V.site]
  have mem : bpt ((H.y ≫ H.i) ≫ Spec.map V.θ) ∈ Set.range (ptMap V.o) := by
    rw [site, o, away_range, here_zero]
    exact V.avoid
  have unique (x) (e : ptMap φ x = bpt (H.y ≫ φ)) : x = bpt H.y := by
    apply ChartDimAPI.injective_pt (ChartDimAPI.closed_immersion H.closed)
    rw [← bpt_comp, H.lift]
    exact V.unique (by rw [← ptMap_comp, ← w, ptMap_comp, e, ← bpt_comp,
      Category.assoc, w, ← Category.assoc, site])
  have hx : Edge D.ts H.i := .intro H.closed H.range
  have d := plane_smooth G.k (J σ ρ)
  have := d.rep.source
  have := ab.good
  have := hx.proper.rep.source
  have := (flat_abs V.mon).rep.source
  have := (flat_abs V.φ_mon).rep.source
  obtain ⟨he, eval⟩ := V.specialize
  obtain ⟨_, _, _, sq, proper, transfer⟩ := V.transfer W ab
  rw [← pull_fund V.open_o.bsmooth.flat (flat_abs V.mon)] at transfer
  obtain ⟨b', hb', price⟩ := V.price H φ w over R
  have sel := (W.selected ab hx).smul M.scale
  rw [← map_smul] at sel
  have sel' := hb'.smul M.q
  rw [← eval] at sel'
  have cost := compare hx he w V.pull_tick sel sel' (bound (flat_abs V.φ_mon))
    sq V.open_o proper transfer (V.compat H φ w) mem unique
    (over.symm ▸ M.iso_special H) (isolated V.φ_mon _) d.duality
  rw [over, cost_smul _ d.duality, cost_smul _ d.duality, price, M.budget H] at cost
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr M.pos.ne') cost.symm

end Vessel

variable (G)
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k] [Good (pt G.k)] [Kit G.k] [AmpleAPI]
variable [CarrierAPI G.k] [AffineEtaleAPI G.k]
  [ChartDimAPI G.k] [ChartChow G.k] [ChartNormalization G.k] [FiniteRoot G.k]

public theorem bulbAPI : API G where
  relay H := by
    obtain ⟨M, ⟨W⟩⟩ := model H
    obtain ⟨V⟩ := vessel W
    obtain ⟨R⟩ := V.splits
    exact ⟨R.dispatch, R.works, fun _ _ => V.calibrated W R⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Bulb
