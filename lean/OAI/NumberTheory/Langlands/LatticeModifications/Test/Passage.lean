module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Passage between testers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab _root_.CategoryTheory _root_.Filter Topology

variable {ι κ σ : Type} {S : Test ι} {U : Test κ}

/-- A safe passage: `F` sends unit packets to unit packets (up to iso),
and a route `p` interpolates the induced map on (negative) labels. -/
structure Passage (F : Enh S.T U.T) (p : Route ι κ) : Prop where
  safe : p.Safe S.cone U.cone
  packet {a} : S.rank a = 1 →
    ∃ b, U.rank b = 1 ∧
      p (-rc (qr (S.label a))) = -rc (qr (U.label b)) ∧
      Nonempty (F.ob (S.gen.obj a) ≅ U.gen.obj b)

namespace Passage

open Euler in
private theorem stencil [Fintype σ] (p : Route σ κ) (b : (σ → ℚ) → κ → ℚ)
    (h : ∀ x, p (-rc (qr x)) = -rc (qr (b x))) :
    ∃ t : Stencil σ κ, p = t.route ∧ ∀ x, b x = t.label x := by
  let t : Stencil σ κ := { origin := b 0, dir := fun i => b (axis i) - b 0 }
  have h0 : p 0 = t.route 0 := by simpa [t] using h 0
  have hi (i) : p (-axis i) = t.route (-axis i) := by
    have a : t.label (axis i) = b (axis i) := by
      rw [Stencil.label,t.mat_axis]
      dsimp [t]
      abel
    have e : p (-rc (qr (axis i))) = t.route (-rc (qr (axis i))) := by
      rw [h,t.route_label,a]
    simpa using e
  have l (i) : p.lin (axis i) = t.route.lin (axis i) := by
    have e : axis i = 0 - (-axis (k := ℂ) i) := by simp
    rw [e, p.lin_sub, t.route.lin_sub, hi, h0]
  have hp : p = t.route := by
    refine Route.ext fun z => ?_
    rw [p.formula z, t.route.formula z, h0, ← map_axis_expansion p.lin,
      ← map_axis_expansion t.route.lin]
    simp only [l]
  refine ⟨t,hp, fun x => ?_⟩
  have e := h x
  rw [hp, t.route_label] at e
  funext i
  have q : (((b x i):ℝ):ℂ) = (((t.label x i):ℝ):ℂ) := congrFun (neg_injective e.symm) i
  exact_mod_cast q

variable {F : Enh S.T U.T} {p : Route ι κ}

theorem staged (h : Passage F p)
    [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι} {α : Probe.Pencil g S.T}
    (a : S.Staged α s) :
    ∃ t : Stencil σ κ, p.comp s.route = t.route ∧ U.Staged (F.comp α) t := by
  have b (x : σ → ℚ) :
      ∃ u, U.rank u = 1 ∧ p.comp s.route (-rc (qr x)) = -rc (qr (U.label u)) ∧
        Nonempty ((F.comp α).ob (Probe.corner g x) ≅ U.gen.obj u) := by
    obtain ⟨v,r,l,⟨i⟩⟩ := a x
    obtain ⟨u,z,c,⟨j⟩⟩ := h.packet r
    refine ⟨u,z,?_,⟨F.h.mapIso i ≪≫ j⟩⟩
    rw [Route.comp_apply,s.route_label,← l,c]
  choose u r c i using b
  obtain ⟨t,e,y⟩ := stencil _ (fun x => U.label (u x)) c
  exact ⟨t,e,fun x => ⟨u x,r x,y x,i x⟩⟩

variable [OperatorLaw] [TariffLaw] [Probe.PricingAPI] [RFLaw]
  {C : DGCat.{0}} [Stable C] {P : Price C.triCat}
  {i : S.Feasible C} {j : U.Feasible C}
  {d e : ℕ}

/-- Restriction along a passage identifies fares, including on faces. -/
theorem fare (h : Passage F p) (r : S.Rich d) (q : U.Rich e) (c : P.Complete)
    {z} (hz : z ∈ S.cone.ctube) (X) :
    (S.venue P i).P.fare z ((F.pre C).obj X) = (U.venue P j).P.fare (p z) X := by
  let := r.finite
  have g : (U.venue P j).P.Quotes (S.venue P i).P (F.pre C).obj (p z) z 1 := by
    refine Chart.Quotes.extend (y := id) (q.priced c).bench (r.priced c).bench
      p.continuous continuous_id
      (fun _ hx => h.safe.maps_closed (S.cone.tube_subset_ctube hx))
      (fun _ hx => S.cone.tube_subset_ctube hx) ?_ hz
    intro x hx
    obtain ⟨σ,f,g,s,α,w,a,rfl,W⟩ := r.operator hx
    obtain ⟨t,l,b⟩ := h.staged a
    have n : ∀ᶠ v in 𝓝 w, s.route v ∈ S.cone.ctube :=
      (s.route.continuous.continuousAt.eventually (S.cone.open_tube.eventually_mem hx)).mono
        (fun _ u => S.cone.tube_subset_ctube u)
    have m : ∀ᶠ v in 𝓝 w, t.route v ∈ U.cone.ctube := by
      rw [← l]
      exact n.mono (fun _ u => h.safe.maps_closed u)
    refine ⟨one_pos,fun Y => ?_⟩
    rw [one_smul,id_eq,← Route.comp_apply,l,
      ← a.fare (h := i) r ⟨P,c⟩ W.mem n, ← b.fare (h := j) q ⟨P,c⟩ W.mem m,
      DGCat.Obj.comp_pre]
    rfl
  simpa using g.fare X

theorem euler_pull [Finite ι] (h : Passage F p)
    (r : S.Rich d) (q : U.Rich e) (c : P.Complete) (X) :
    S.euler P ((F.pre C).obj X) = p.pull (U.euler P X) := by
  refine S.cone.ext_on_tube fun z hz => ?_
  rw [p.eval_pull]
  have k := S.cone.tube_subset_ctube hz
  exact ((r.priced c).bench.fare_Z k _).symm.trans <|
    (congrArg Fare.Z (h.fare r q c k X)).trans
      ((q.priced c).bench.fare_Z (h.safe.maps_closed k) X)

end Passage
end OAI.NumberTheory.Langlands.LatticeModifications.Test
