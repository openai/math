module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cased
public import OAI.NumberTheory.Langlands.LatticeModifications.TerrainSignet
import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.JetLogic

/-!
# Keeping point stamps inside an ordinary cut

We can keep the raw-year optimizer as the ambient point stamp.
Whenever we have ordinary winners too, a valid choice of point cut
inside the ordinary cut is simply the intersection with the
stamp. This keeps literals aligned on singleton missions.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter

variable {I : Type} [GenericKit.{0}] {U : UFrame I}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {A : Badges} {j : ℕ} {u : ℝ}

namespace Station
variable {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  (r : Station I l y) {f : Fleck r.v j} {c : Capsule C (r.poses A)}
  {x x' : ∀ i, c.Cuts i}

lemma lease_strong (h : f.Cased U) (hj : A.slots = {j})
    (g : Ordinary.Hits U c.mass (c.inbox (r.Allows A)) x) (hu : 0 < u) :
    (r.lease A f c).job.Strong U u x := by
  obtain ⟨n,hn⟩ := r.allows_spot h hj
  intro ε he
  filter_upwards [hn, g n _ (div_pos he hu)] with i a b
  filter_upwards [eventually_gt_atTop 0] with d hd
  rintro _ ⟨P,hP,rfl⟩
  calc
    _ ≤ u*d*gap (c.cut i P) (x i) := PointJob.scaledGap _ _ (mul_pos hu hd).le
    _ ≤ u*d*(ε/u*c.mass i) := mul_le_mul_of_nonneg_left
        (b _ ⟨_,a d hd P hP,rfl⟩) (mul_pos hu hd).le
    _ = ε * c.mass i * d := by field_simp
    _ = _ := rfl

lemma lease_keep (h : f.Cased U) (hj : A.slots = {j})
    (p : (r.lease A f c).Redeemable U u)
    (stamp : (r.lease A f c).Redeems U u x)
    (g : Ordinary.Hits U c.mass (c.inbox (r.Allows A)) x') :
    (r.lease A f c).Redeems U u (x ⊓ x') :=
  p.redeems_inf stamp (r.lease_strong h hj g p.pos)

end Station

namespace Mission.Run

variable [VelocityKit.{0}] {B : Backdrop}
  {T : I → WireSys B.N}
  {o : Outpost B} {l : S.Scope o.p} {y : ℕ → S.QuakeShape}
  {r : Run T o l y} {t : Terrain l y} {f : r.Fleck j}
  {z : I → Badge → ℕ}
  {x x' : ∀ i, B.Cuts S (T i) (A.withZoom (z i))}

lemma Live.keep (v : r.Live U t z A)
    (h : f.Cased (r.during U)) (hj : A.slots = {j})
    (p : (r.lease t z A f).Redeemable (r.during U) u)
    (stamp : r.Redeems U z A f u x)
    (g : r.Earns U t z A x') :
    r.Redeems U z A f u (x ⊓ x') := by
  let hx := v.works.takes x
  let hx' := v.works.takes x'
  exact (redeems_iff v p (v.works.inf hx hx')).mpr
    (Station.lease_keep _ h hj p ((redeems_iff v p hx).mp stamp) g)

end Mission.Run
end OAI.NumberTheory.Langlands.LatticeModifications
