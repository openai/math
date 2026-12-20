/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Twin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

def polaris {I : Type} (s t : Stamp) : A.Rod I I :=
  fun c => (c.room s).polar (c.room t) • LinearMap.id

lemma polaris_comm {I : Type} (s t : Stamp) (r : A.Rod I I) :
    Rod.comp (A.polaris s t) r = Rod.comp r (A.polaris s t) := by
  funext c; apply LinearMap.ext; intro x
  exact ((IsLocalization.linearMap_compatibleSMul (.powers c.P.pivot) _ _ _).map_smul
    (r c) ((c.room s).polar (c.room t)) x).symm

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

@[internal] def polaris (s t : Slot) : z.Pen p := ★[A := z.atlas p](A.polaris s t)

lemma polaris_comm (s t) (r : z.Pen p) : z.polaris s t * r = r * z.polaris s t := by
  astd; exact Atlas.polaris_comm _ s t r

variable {z} {s t : Slot}

namespace SplitJoint
open Land
variable (h : z.SplitJoint s t p) {c : z.Cell p}
include h

lemma residue (x : z.yarn c) :
    x - (z.polaris s t).hit x ∈ₗ z.ghost s := by
  astd with h
  refine mem_lanes.mpr (fun i => c.P.mem_I.mpr ?_)
  change c.P.atX _ (_ - c.P.focusOn _ _ * x i) = _
  rw [map_sub,map_mul,(Fork.focus (h c)).1,one_mul,sub_self]

lemma residue' (x : z.yarn c) :
    (z.polaris s t).hit x ∈ₗ z.ghost t := by
  astd with h
  refine mem_lanes.mpr (fun i => c.P.mem_I.mpr ?_)
  change c.P.atX _ (c.P.focusOn _ _ * x i) = _
  rw [map_mul,(Fork.focus (h c)).2,zero_mul]

lemma pull_polaris : (z.polaris s t).pull (z.joint (p := p) s t) = z.slit s t := by
  astd with h; funext c; apply Submodule.ext; intro x
  change _ ∈ lanes _ _ ↔ _ ∈ lanes _ _
  rw [mem_lanes,mem_lanes]
  exact forall_congr' (fun _ => Fork.lands (h c))

lemma sends_polaris :
    (z.polaris (p := p) s t).Sends (z.plain s) (z.freejoint s t) := by
  intro _ x hx
  refine holds_inf.mpr ⟨?_,(h.residue' x).mono (z.ghost_le ..)⟩
  simpa using hx.sub ((h.residue x).mono (z.ghost_le ..))

lemma sends_sum :
    (z.polaris (p := p) s t + z.polaris t s).Sends (z.joint s t) (z.joint s t) := by
  intro _ x hx; rw [Rod.add_hit]
  have d : x - ((z.polaris s t).hit x + (z.polaris t s).hit x) ∈ₗ z.ghost s ⊓ z.ghost t := by
    rw [holds_inf]
    constructor
    · rw [← sub_sub]; exact (h.residue x).sub (h.swap.residue' x)
    · rw [add_comm,← sub_sub]; exact (h.swap.residue x).sub (h.residue' x)
  simpa using hx.sub (d.mono (by rw [h.joint_eq]; exact le_sup_right))

lemma slit_fill : z.slit (p := p) s t ≤ z.ghost s ⊔ (z.joint s t ⊓ z.ghost t) := by
  rw [← h.pull_polaris,le_iff]
  intro _ x hx
  exact holds_sup.mpr ⟨_,_,h.residue x,
    holds_inf.mpr ⟨(z.polaris s t).from_pull _ hx,h.residue' x⟩,sub_add_cancel ..⟩

lemma polaris_onto :
    z.freejoint (p := p) s t ≤ z.joint s t ⊔ (z.polaris s t).send (z.plain s) := by
  rw [le_iff]
  intro _ x hx
  obtain ⟨xs,xt⟩ := holds_inf.mp hx
  rw [z.plain_eq,holds_sup] at xt
  obtain ⟨a,b,ea,tb,rfl⟩ := xt
  have ja := ea.mono (z.earth_joint s t)
  have bs : b ∈ₗ z.plain s := by simpa using xs.sub (ja.mono (z.joint_plain ..))
  have jb := holds_inf.mpr ⟨h.residue b,tb.sub (h.residue' b)⟩
  exact holds_sup.mpr ⟨_,_,ja.add (jb.mono (by rw [h.joint_eq]; exact le_sup_right)),
    (z.polaris s t).into _ bs,by abel⟩

lemma polaris_mono {a b} (l : a ≤ s) (m : b ≤ t) (g : z.SplitJoint a b p) (K) :
    (z.polaris (p := p) s t - z.polaris a b).Sends K (z.joint a b) := by
  intro _ x _; rw [Rod.sub_hit,g.joint_eq]
  refine Holds.mono (holds_inf.mpr ⟨?_,?_⟩) le_sup_right
  · convert (g.residue x).sub ((h.residue x).mono (z.ghost_mono l)) using 1
    abel
  · exact ((h.residue' x).mono (z.ghost_mono m)).sub (g.residue' x)

end SplitJoint

end Params
end OAI.NumberTheory.RankCircuits.Square
