module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Burst
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.Wheeling
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods

/-!
# Fresh rail launch
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT


namespace Forge
open Supply Cube Filter Finset

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
variable {p : Forge M} {e : Edict M D ι} {θ : ℚ →+ Entry I D}
variable {s : Station I} {g : Guard M} {r : Roles I}
variable {x : p.Box} {i : I}

private lemma gate_walk (h : p.Loaded s g (x i)) (c : g.Coherent i)
    (z : (M.bench i).S.Region) (j) {u v} (a : u ⊆ v) :
    let f := (x.grid.rack i).walk j u v
    g.accepts i f ∧ (M.bench i).s.Supports z f.arr := by
  have regr {d d' X Y} (f : Car (M.R i) (M.bench i).A d X Y) (eq : d = d') :
      g.accepts i f → (M.bench i).s.Supports z f.arr →
        g.accepts i (f.regrade eq) ∧ (M.bench i).s.Supports z (f.regrade eq).arr := by
    cases eq; exact fun l m => ⟨l,m⟩
  have eq : deg ((x.grid.rack i).bag (v \ u)) =
      ((x.grid.rack i).pos v).g - ((x.grid.rack i).pos u).g :=
    (x i).panel.grade_split h.disj a
  dsimp only
  rw [Rack.walk, Rack.take, dite_eq_left eq]
  exact regr _ _ (h.guard c j _) (supported x ..)

private abbrev start (x : p.Box) (θ : ℚ →+ Entry I D) : Launch M D :=
  ⟨p.n+1, θ 1, x.grid.slice 1 0⟩

private lemma touches {a} (h : a ∈ (start x θ).all i) : ∃ j, a ∈ (x i).word j := by
  obtain ⟨v,-,hv⟩ := mem_biUnion.mp h
  change a ∈ undeg (deg ((sectionAt (x i).k 1 0 v).biUnion (x i).word)) at hv
  rw [undeg_deg] at hv
  obtain ⟨j,-,hj⟩ := mem_biUnion.mp hv
  exact ⟨j,hj⟩

variable {good : Launch M D → Prop}

private lemma start_ok (b : e.Basic) (axis : p.Axis e.st θ)
    (u : Usage e.st.U e.st.K e.st.F r x.foot)
    (load : ∀ᶠ i in e.st.U.f, p.Loaded e.st e.guard (x i))
    (fits : ∀ᶠ i in e.st.U.f, Arc.Fits (x i).k 1 (0 : p.Rails → ℕ))
    (w : p.Wins θ e good x.foot x.k) (z : Region M) :
    (start x θ).OK e r z ∧ good (start x θ) := by
  have mot := fun q h => w q
    (slice_box (b := 0) u axis one_pos load fits q h)
  refine ⟨⟨?_,axis.gridFee _,u.mono ?_,?_,?_,fun q h => (mot q h).1⟩,
    (mot _ (.of_forall fun _ => rfl)).2⟩
  · filter_upwards [load,fits] with i h f
    refine ⟨h.sound,?_⟩
    rw [(axis.coordinates 1).2]
    exact h.width f
  · filter_upwards [load] with i h a ha
    obtain ⟨j,hj⟩ := touches ha
    exact (h.chip j).inside hj

  · intro v w vw
    filter_upwards [load,b.guard] with i h c j a d
    exact (gate_walk h c.1 (z i) j (Arc.mono _ 1 0 vw)).2
  · intro v w vw
    filter_upwards [load,b.guard] with i h c j a d
    exact (gate_walk h c.1 (z i) j (Arc.mono _ 1 0 vw)).1

private lemma opening (b : e.Basic)
    (early : p.Early e.st)
    (br : p.mark ≠ none → ∃ l, Daybreak e.st.U e.st.K e.st.F l)
    (many : ManyRoles e.st.U r) {A} (a : RoleSpare e.st.U A) {y : Stamp M} (n : y.Normal e.st) :
    ∃ l j, Blueprint.Reaches e.st.U e.st.K e.st.F l r j ∧
      ∀ᶠ i in e.st.U.f, ∀ X : Tokens,
        X ⊆ (l i).cell p.blueprint.batch (j i) →
        (p.mark = none → X.Steps) →
        Disjoint (A i) X ∧ (e.st.K i).Before X (y.text i) := by
  cases c : p.mark with
  | none =>
    obtain ⟨l,g⟩ := b.stock.has_opening
    obtain ⟨j,d,u⟩ := g.fresh many a
    refine ⟨l,j,⟨g.1,d.lane,d.role,d.mem⟩,?_⟩
    filter_upwards [g.2,u,n.allowed.valid,d.role.le] with i h w v t X sub f
    rw [show p.blueprint.batch = 0 by simp [Blueprint.batch,c]] at sub
    exact ⟨w.mono_right sub,h.before t sub (f rfl).unmarked _ v⟩
  | some m =>
    obtain ⟨l,g⟩ := br (by simp [c])
    obtain ⟨j,d,u⟩ := many.drawer g.growing g.has
      (Pocket.const g.growing p.blueprint.batch) a
    have lt : p.blueprint.batch < e.st.batch := by
      simpa [blueprint,Blueprint.batch,c] using early m c
    refine ⟨l,j,⟨g.growing,d.lane,d.role,d.mem⟩,?_⟩
    filter_upwards [g.breaks,u,n.allowed.valid,n.mark] with i h w v t X sub _

    exact ⟨w.mono_right sub,
      (h.before t.1.1 v (fun f => lt.trans_le (t.2 f)) _).mono sub (Subset.refl _)⟩

local instance {N : Ac.{0}} [Tensor N] (Y : N) : Nonempty (Spigot Y) :=
  ⟨⟨tUnit N,0⟩⟩

/-- Only need affordability for reserves consisting of footprints. -/
public theorem launch_of_footprint (b : e.Basic) (z : Region M)
    (axis : p.Axis e.st θ)
    (early : p.Early e.st)
    (br : p.mark ≠ none → ∃ l, Daybreak e.st.U e.st.K e.st.F l)
    (afford : ∀ P,
      let E := p.footprint P 0 e.st.F
      Reserve e.st E →
      Affordable e.st.U (fun k => p.Stock e.st e.guard E k ∧ p.Wins θ e good E k))
    (many : ManyRoles e.st.U r) {A} (a : RoleSpare e.st.U A) {y : Stamp M} (n : y.Normal e.st) :
    ∃ q, let l : Launch M D := ⟨p.n+1,θ 1,q⟩
      l.OK e r z ∧ apartFrom e.st A l.all ∧ e.st.Before l.all y.text ∧ good l := by
  obtain ⟨l,j,h,u⟩ := opening b early br many a n
  let P (i) : LoomPlan := ⟨l i, fun _ => j i⟩
  let E := p.footprint P 0 e.st.F
  have use := h.reserve_usage p.blueprint
  have v : Reserve e.st E := { use with roles := .of_forall fun _ _ _ => trivial }
  obtain ⟨k,⟨st,w⟩,lim⟩ := afford P v _ (p.blueprint.tendsto_cap.comp h.growing)
  let x := p.pack P 0 e.st.F e.guard k
  have supplies : ∀ᶠ i in e.st.U.f,
      p.blueprint.Supplies e.st.F (l i) (j i) (e.st.K i) (k i) :=
    (lim.and (h.supplies axis.supports axis.nonneg)).mono
      fun _ v => v.2 _ v.1.2

  have load : ∀ᶠ i in e.st.U.f, p.Loaded e.st e.guard (x i) := by
    filter_upwards [supplies,st] with i s g
    exact ⟨s.chip_ok,s.disj,fun j d => Classical.epsilon_spec (g d _ (s.chip_ok j)),
      s.anchor_inside,s.anchor_disjoint,s.anchor_width,
      Classical.epsilon_spec ((M.bench i).has_rank _ (by positivity))⟩
  have h := start_ok (x := x) b axis use load (lim.mono fun _ g => Arc.fits_one g.1)
    (good := good) w z
  refine ⟨_,h.1,?_,?_,h.2⟩
  · filter_upwards [supplies,u] with i s v
    refine disjoint_left.mpr (fun t ht ht' => ?_)
    obtain ⟨j,jt⟩ := touches (x := x) (θ := θ) ht'
    exact disjoint_left.mp (v _ (s.chip_in j) (s.chip_ok j).steps).1 ht jt
  · filter_upwards [supplies,u] with i s v
    intro t ht
    obtain ⟨j,jt⟩ := touches (x := x) (θ := θ) ht
    exact (v _ (s.chip_in j) (s.chip_ok j).steps).2 t jt

public theorem burstLaw : BurstLaw where
  launch burst b _ z m _ a _ n :=
    launch_of_footprint b z burst.axis burst.early burst.breaks (fun _ => burst.affordable _) m a n

end Forge
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
