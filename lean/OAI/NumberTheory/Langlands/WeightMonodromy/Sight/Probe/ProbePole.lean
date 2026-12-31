module

public import OAI.NumberTheory.Langlands.Cabinet
public import OAI.NumberTheory.Langlands.Swivel
import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Graph poles for passive probes

Identification of the positive pole gives straightness
and normality by the swivel results.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe

open Langlands

open Langlands.EN ArithmeticGeometry.Langlands.Adic
open scoped Langlands.Ac

variable {Ω : Type} {p : ℕ} [Fact p.Prime] {d : Drift p} [Env]
  (k : Probe Ω d) {G : Geo finiteKit} [Control G] [Split G]
  (C : WChip G p .base k.level) (x : d.T.X)

local notation "Z" => G.socket
local notation "a" => G.socket.wireFor k.T
local notation "b" => G.socket.wireFor k.S
local notation "c" => G.socket.wireFor (k.T × k.S)

public theorem matrix_idem : IsIdempotentElem (k.matrix C x) :=
  (Z).turn_idem a b c (k.arrow C x)

public theorem point_eq (t : ℝ) :
    k.point C x t = ((Z).poles c).pt .pos (k.matrix C x) t :=
  ((Z).poles_pos_turn a b c (k.arrow C x) t).symm

public theorem weight_matrix :
    ((Z).poles c).weight (k.matrix C x) = G.rate (.ofFinite k.T) :=
  (Z).weight_turn a b c (k.arrow C x)

section

variable [Finite Ω] [Nonempty Ω]


/-- Return to additive coordinates, provided the page equivalence is additive. -/
public theorem ray_eq [AddCommGroup Ω] (e : Ω ≃+ k.T × k.S)
    (he : k.page = e.toEquiv) (t : ℝ) :
    k.ray C x t = ((Z).poles ((Z).wireFor Ω)).pt .pos
      ((Z).castMap e.symm.toAddMonoidHom ≫ₐ k.matrix C x ≫ₐ (Z).castMap e.toAddMonoidHom) t := by
  rw [ray, point_eq, gate]
  simp only [he]
  let π : ALab.ApproxGate (Z).plan.N (.ofFinite (k.T × k.S)) (.ofFinite Ω) :=
    .exact _ ⟨e.symm.toEquiv, trivial⟩ (fun u v => map_add e.symm u v)
  apply (Z).push_poles c _ π
  change (Z).castMap e.symm.toAddMonoidHom ≫ₐ _ = _ ≫ₐ (Z).castMap e.symm.toAddMonoidHom
  rw [Mor.seq_assoc, Mor.seq_assoc,
    show (Z).castMap e.toAddMonoidHom ≫ₐ (Z).castMap e.symm.toAddMonoidHom = aid _ from
       ((Z).castIso e).hom_inv]
  simp

public theorem straight [BT.AptAPI.{0}] : k.Straight C x where
  start := by
    rw [ray, ← dist_eq_zero, dist_push_zero, ← sq_eq_zero_iff]
    exact ((Z).dist_sq_graphPoint a b (k.arrow C x) le_rfl).trans (by simp)
  speed ht hu := by
    rw [ray, ray, dist_push, point_eq, point_eq, ← sq_eq_sq₀ dist_nonneg (by positivity),
      ((Z).poles_valid c).speed .pos (k.matrix_idem C x).vreg ht hu, weight_matrix,
      mul_pow, sq_abs, Real.sq_sqrt (rate_nonneg ..)]
  normal hs _ ht :=
    (Screen.normal_pull ..).mp
      ((Z).normal_graphPoint a b (k.arrow C x) (hs.pull k.gate.symm) ht)

end

omit [Env] in
public theorem probeAPI [BT.AptAPI.{0}] : ProbeAPI where
  straight k := fun chip x => straight k chip x

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
