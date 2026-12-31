module

public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Exposure

Evaluating at packets: plates for a probe.
The mass at ordinary issuance is precisely packet rank times seed rank.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open Filter PIT
open scoped Topology

set_option autoImplicit false

variable {I D ι : Type} [AddCommGroup D]
  {M : Machine I} (B : Playbill M D ι)

abbrev plate (x : B.seeds.Obj) (p : B.edict.Packet) :=
  B.plate x p.val

abbrev yaw (x : B.seeds.Obj) (p : B.edict.Packet) :=
  (plate B x p).tag.yaw

abbrev seedRank (x : B.seeds.Obj) :=
  rank M B.edict.st.U (B.grove.sheet x).box

def tags (q : Sheet M.N D) : Stamping q.box :=
  fun i _ => B.stamp.mark i

structure Exposure (x : B.seeds.Obj) (p : B.edict.Packet) : Prop where
  valuable : Valuable B.edict.st B.edict.head (plate B x p)
  floats : Floats B.edict.st (plate B x p).tag.width (tags B (plate B x p))
  mass :
    Tendsto (Stamping.mass B.edict.st (tags B (plate B x p)))
      B.edict.st.U.f (𝓝 (seedRank B x * B.test.rank p))

omit [AddCommGroup D] in
lemma tag_mass (q : Sheet M.N D) :
    Stamping.mass B.edict.st (tags B q) =
      fun i => weight M q.box i * B.edict.st.unit B.stamp.mark i := by
  ext i
  simp only [Stamping.mass, tags, ← Finset.sum_mul]; rfl

variable {B}

theorem exposure [CastLaw] {n} (s : B.Stocked n)
    (pad : 0 ≤ B.edict.st.pad)
    {x : B.seeds.Obj} {p : B.edict.Packet}
    (live : B.roll.live x p) :
    Exposure B x p := by
  have val := (s.lit live).valuable pad s.basic.heading
  have mass : Tendsto (Stamping.mass B.edict.st (tags B (plate B x p)))
      B.edict.st.U.f (𝓝 (seedRank B x * B.test.rank p)) := by
    rw [tag_mass]
    exact (s.toSetup.context x).hasMass.mul p.ok.1
  refine ⟨val,⟨val.swarm.toShoal, val.swarm.white, ?_, ?_⟩, mass⟩
  · filter_upwards [(s.cast.marked x p).badge] with i h
    exact fun j => ⟨h.1 j,h.2.1.1,h.2.2⟩
  · exact ⟨_, mass.eventually (ge_mem_nhds (lt_add_one _))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
