module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Slab
public import OAI.NumberTheory.Langlands.LatticeModifications.Operator
public import OAI.NumberTheory.Langlands.Probe.PencilAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Test.SlabQuote
import OAI.NumberTheory.Langlands.LatticeModifications.Test.SlabLink
import OAI.NumberTheory.Langlands.Price.Display

/-!
# Slab law proof

Assuming tester pricing and probe pricing APIs.

To transfer a high phase bound on X through a real horizontal jump,
it suffices by precomposition translation (SlabQuote) to check a high
bound on the moved X. Since X knocks out the mark this in turn follows
from the same bound for the cone (SlabCone). But at that point one
can link from the source pencil directly into the cone (SlabLink),
so spotlight comparison applies.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open DG Lab Collapse

variable [Probe.PricingAPI] [Probe.PencilAPI] [OperatorLaw] [PianoLaw]

variable {ι : Type} {S : Test ι} {k : Mark S.T} {C : DGCat.{0}} [Stable C]
variable {d : ℕ} (P : {p : Price C.triCat // p.Complete}) {h : S.Feasible C}

private lemma cross (r : S.Rich d) {f} (s : S.Shelter k f)
    {z y} (hz : z ∈ S.cone.tube) (hy : y ∈ S.cone.tube) (e : y = z - rc f)
    {X : Enh S.T C} {p} (n : S.Knock k X)
    (x : ((S.venue P.val h).P.price z).High p X) :
    ((S.venue P.val h).P.price y).High p (X.comp k.T) := by
  obtain ⟨σ,_,g,s₁,α,u,A,rfl,a⟩ := r.operator hz
  obtain ⟨τ,_,g',s₂,β,v,B,rfl,b⟩ := r.operator hy
  obtain ⟨F,c⟩ := k.slabCone
  have l := s.slab_link c A B e
  apply c.high n
  apply (B.display r P b.mem hy).high_iff.mp
  change (Probe.price g' P v).High p ((X.comp F).comp β)
  rw [DGCat.Obj.comp_assoc]
  exact a.cross_high P l b.mem ((A.display r P a.mem hz).high x)

private lemma jump (r : S.Rich d) {v w} (m : S.Moves k.T v) (s : S.Shelter k (-w-v))
    {z} (hz : z ∈ S.cone.tube) {X p} (n : S.Knock k X)
    (x : ((S.venue P.val h).P.price z).High p X) :
    ((S.venue P.val h).P.price (z + rc w)).High p X := by
  have hy : z + rc w + rc v ∈ S.cone.tube := by
    simpa only [mem_tube, map_add, im_rc, add_zero] using hz
  rw [← add_sub_cancel_right (z + rc w) (rc v)]
  apply (m.slab_display P r hy).high_iff.mp
  exact cross P r s hz hy (by rw [map_sub,map_neg]; abel) n x

public theorem slab_assembly [TariffLaw] : SlabLaw where
  slabs r p := {
    quote := fun m _ hz => m.slab_quote ⟨_,p⟩ r hz
    high := fun m s _ hz => jump ⟨_,p⟩ r m s hz }

end OAI.NumberTheory.Langlands.LatticeModifications.Test
