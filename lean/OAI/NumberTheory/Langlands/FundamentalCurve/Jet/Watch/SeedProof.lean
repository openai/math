module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Watch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TanRect
import OAI.NumberTheory.Langlands.WireSys.Frame
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Rotor.Sonar
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Watch.Plant
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Compact visibility and seed
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter _root_.Topology
open scoped Ac

namespace Watch

open WireSys

variable {B : Base} [B.R.Ambient]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]

variable {D : B.R.wires.SubRightAct (TimeGroup G)}

local notation:max "R₀" => B.R
local notation:max "P" => B.P
local notation:max "M" => B.P.scalarMotion
local notation:max "m" => PrimeMotion.sample (PrimePlaces.scalarMotion B.P)
local notation:max "W" => Arith.wires B.R
local notation:max "C" => Arith.ofN B.R

variable {L : ℝ} {t : Tape B.P L} {l : t.Label Unit}
variable {X : B.R.N}


namespace Hub

variable (h : Hub l D)
include h

local notation:max "box" => TensorPP.rect (WireSys.ten (Arith.wires B.R))

omit h [TopologicalSpace G] [MeasurableSpace G] in
theorem move {u v : (W).pred X} (hu : D.sub.mem u) (hv : D.sub.mem v)
    {Y} (hy : D.sub.mem Y) (le : box u v ≤ Y) (w) :
    box (D.eval w u) (D.eval w v) ≤ D.eval w Y := by
  let f := D.action.act w
  let a : D.sub.sys.pred X := ⟨u,hu⟩
  let b : D.sub.sys.pred X := ⟨v,hv⟩
  let y : D.sub.sys.pred (X ⊗ₒ X) := ⟨Y,hy⟩
  rw [D.eval_of_mem w hu,D.eval_of_mem w hv,D.eval_of_mem w hy]
  change D.sub.sys.ten.rect (f a) (f b) ≤ f y
  rw [← Emb.app_rect, ← inf_eq_left, ← RawPP.Hom.app_inf,
    inf_eq_left.mpr (show D.sub.sys.ten.rect a b ≤ y from le)]

omit h [TopologicalSpace G] [MeasurableSpace G] in
theorem rank {u : (W).pred X} (hu : D.sub.mem u) (z) : rk (D.eval z u) = rk u := by
  erw [D.eval_of_mem z hu,Emb.rk_app,Emb.rk_app]
  rfl

variable [SpCylAPI]
variable {p : Nat.Primes} {u : B.R.wires.pred X} {Y Z : B.R.wires.pred (X ⊗ₒ X)}

local notation:max "A" => C (X ⊗ₒ X)
local notation:max "s" => B.P.spec p

omit h [TopologicalSpace G] [MeasurableSpace G] in
theorem blind [Specialization.Good s] (e : B.P.Eval p) {x y : (W).pred X}
    (lo : box x x ≤ Y) (off : box y x ≤ Z)
    (hit : e.tanDist s (C X) x y = 0) :
    e.tanGap s A Y Z ≤ rk Y - rk x * rk x := by
  have eq : e.tanGap s (C X) x y = 0 :=
    le_antisymm ((e.tanGap_le_tanDist ..).trans_eq hit) (e.tanGap_nonneg ..)
  refine (e.tanGap_triangle s A _ (box x x) _).trans ((add_le_add le_rfl
    (e.tanGap_triangle s A _ (box y x) _)).trans_eq ?_)
  rw [e.tanGap_of_ge s A lo,e.tanGap_of_le' s A off,add_zero,
    WireSys.rk_rect,B.R.wires_rect,B.R.wires_rect]
  apply add_eq_left.mpr
  exact (e.tanGap_tensor s (C X) (C X) x y x).trans (by rw [eq,mul_zero])


variable [EvalRank]

theorem close {U : Set G} (hu : D.sub.mem u) (pos : 0 < rk u)
    (hy : B.D.sub.mem Y) (hz : B.D.sub.mem Z) (disj : Y ⊓ Z = ⊥)
    (lo : box u u ≤ Y)
    (off : ∀ g ∉ U, box (D.eval (1,g) u) u ≤ Z) :
    ∀ᶠ p in cofinite, ∀ (e : B.P.Eval p) (g : G),
      (∀ w, e.tanDist (B.P.spec p) (C X) (D.eval w u) (D.eval (w*(1,g)) u) = 0) →
        g ∈ U := by
  filter_upwards [h.rot.detect ((h.core _).mp hy) ((h.core _).mp hz) (mul_pos pos pos)]
    with p det e g hit
  by_contra hg
  have := h.good p
  obtain ⟨z,k⟩ := det (h.valid p) e
  let w : TimeGroup G := (z.1,1)
  have cmp : e.tanDist (B.P.spec p) (C X) (D.eval w u)
      (D.eval w (D.eval (1,g) u)) = 0 := by
    rw [← D.eval_mul,show (1,g)*w=w*(1,g) by simp [w]]
    exact hit w
  have q := blind e (move hu hu (h.mem hy) lo w)
    (move (D.eval_mem ..) hu (h.mem hz) (off g hg) w) cmp
  rw [rank (h.mem hy), rank hu,h.eval hy,h.eval hz] at q
  rw [gap,disj,(W).rk_bot,sub_zero] at k
  exact k.not_ge q


variable [BorelSpace G] [IsCompactLie G]

theorem seed : ∃ Q, Seed P D Q := by
  obtain ⟨U,small,nss⟩ := IsLie.nss_zpow G
  obtain ⟨X,label,_,reg⟩ := h.cover.regular
  have : D.fiber.sub.sys.Complete := h.cover.complete
  obtain ⟨u,hu,pos,Y,Z,y,z,d,lo,off⟩ := SubRightAct.frame reg
    (h.cover.continuous.comp _ (continuous_const.prodMk continuous_id)) small
  rw [h.cover.fix] at y z
  obtain ⟨Q,sub,c,time⟩ := h.time
  let q := D.probe X u
  let Q' := insert q Q
  have here : q ∈ Q' := Set.mem_insert _ _
  refine plant h.cover h.good (c.insert q)
    (Set.insert_subset (D.probe_mem _ hu) sub) ?_
  filter_upwards [h.close hu pos y z d lo off] with p near
  rintro e ⟨w,g⟩ hz short
  have eq : w = 1 := time p e (w,g) (fun r hr => hz _ (Set.mem_insert_of_mem _ hr)) short
  subst w
  have := h.good p
  refine Prod.ext rfl (nss g (fun n => ?_))
  have pow := (stabilizer Q' (B.P.spec p) e).zpow_mem hz n
  rw [mem_stabilizer,show ((1,g) : TimeGroup G)^n = (1,g^n) by ext <;> simp] at pow
  exact near e _ (pow q here)

end Hub
end Watch
end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
