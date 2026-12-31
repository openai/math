module

public import OAI.NumberTheory.Langlands.Panel.BoardLink
public import OAI.NumberTheory.Langlands.SessionRigid
public import OAI.NumberTheory.Langlands.Panel.Session.SessionAPI
public import OAI.NumberTheory.Langlands.Panel.PanelBook
import OAI.NumberTheory.Langlands.Panel.Session.SessionBasic
import OAI.NumberTheory.Langlands.Panel.EvalMix

/-! The macroscopic board. -/

@[expose] public section
noncomputable section

open Filter (Tendsto)
open Topology
namespace OAI.NumberTheory.Langlands.Panel.Session
open CutSeq

variable {τ : Type} {U : UFrame τ} {Ω : τ → Type} (S : Session U Ω)
variable {ι : τ → Type} (L : S.Layouts ι)

abbrev Board := ∀ i, (S.P i).Board (L i)
def packed (a : S.Board L) : S.cuts.lat :=
  S.cuts.lim fun i => (S.P i).stamp (L i) (a i)
def steady (a : S.Board L) : Prop := ∀ i, (S.P i).steady (L i) (a i)
def twist [∀ i, Finite (ι i)] (e : ∀ i, ι i → Equiv.Perm (Ω i)) (a : S.Board L) : S.Board L :=
  fun i => (S.P i).twist (L i) (e i) (a i)
def mark [∀ i, Finite (ι i)] (x : ∀ i, ι i → BookPoint (Ω i)) (t : ℝ) : S.Board L :=
  fun i => (S.P i).mark (L i) (x i) t

variable {S L}

attribute [local instance] CutSeq.latMetric

theorem steady.mem {a} (ha : S.steady L a) : S.packed L a ∈ S.splitCuts L :=
  subset_closure (s := {z | ∃ a, S.steady L a ∧ S.packed L a = z}) ⟨a,ha,rfl⟩

theorem isClosed_splitCuts : IsClosed (S.splitCuts L) := isClosed_closure

theorem splitCuts_induction {p : S.cuts.lat → Prop} (hc : IsClosed {a | p a})
    (hp : ∀ a, S.steady L a → p (S.packed L a))
    {z} (hz : z ∈ S.splitCuts L) : p z := by
  refine closure_minimal ?_ hc hz
  rintro _ ⟨a,ha,rfl⟩
  exact hp a ha

namespace Clean
variable (h : S.Clean L)

include h in
theorem cheapBoard : Cheap U (fun i => (S.P i).J (L i).obj) := by
  obtain ⟨B,hB⟩ := exists_gt S.mass
  exact ⟨B, by simpa only [len_J] using h.tendsto_obj.eventually (ge_mem_nhds hB)⟩

include h in
theorem fee : Tendsto (fun i => ((S.P i).J.relMap (L i).pack).defect (len _)) U.f (𝓝 0) := by
  unfold Clean at h
  exact h.congr fun i => ((S.P i).scales_J.defect_eq _).symm

def lens : Ray (fiber h.cheapBoard) S.cuts :=
  forward h.cheapBoard S.cheap fun i => (S.P i).J.relMap (L i).pack

theorem lens_rigid : h.lens.Rigid := forward_rigid h.cheapBoard S.cheap h.fee

theorem packed_eq (a : S.Board L) :
    S.packed L a = h.lens.cut ((fiber h.cheapBoard).lim a) :=
  (h.lens_rigid.cut_lim a).symm

include h

theorem surj : Function.Surjective (S.packed L) := by
  intro z
  have : ∃ b, h.lens.cut b = z := ⟨_, forward_reverse h.cheapBoard S.cheap h.fee z⟩
  obtain ⟨b,hb⟩ := this
  obtain ⟨a,rfl⟩ := (fiber h.cheapBoard).lim_surjective b
  exact ⟨a,(h.packed_eq a).trans hb⟩

theorem packed_dist (a b : S.Board L) :
    Tendsto (fun i => dist (a i) (b i)) U.f (𝓝 (dist (S.packed L a) (S.packed L b))) := by
  change Tendsto _ _ (𝓝 (rdist (S.packed L a) (S.packed L b)))
  rw [h.packed_eq, h.packed_eq, h.lens_rigid.rdist_eq]
  exact (fiber h.cheapBoard).tendsto_rdist a b

theorem packed_top : S.packed L ⊤ = ⊤ := by
  rw [h.packed_eq, map_top, h.lens_rigid.top]

theorem packed_bot : S.packed L ⊥ = ⊥ := by
  rw [h.packed_eq, map_bot, h.lens_rigid.bot]

theorem packed_sup (a b) : S.packed L (a ⊔ b) = S.packed L a ⊔ S.packed L b := by
  rw [h.packed_eq, h.packed_eq, h.packed_eq, map_sup, h.lens_rigid.sup]

theorem packed_inf (a b) : S.packed L (a ⊓ b) = S.packed L a ⊓ S.packed L b := by
  rw [h.packed_eq, h.packed_eq, h.packed_eq, map_inf, h.lens_rigid.inf]

variable [∀ i, Finite (ι i)]

theorem turn_packed (e a) : (S.turn L e).cut (S.packed L a) = S.packed L (S.twist L e a) :=
  ((h.rigid_turn e).cut_lim _).trans (S.cuts.lim_eq_of_error h
    (.of_forall fun i => (S.P i).stamp_twist_error ..))

private theorem turn_const_cut (e : ∀ i, Equiv.Perm (Ω i)) (a) :
    (S.turn L (fun i _ => e i)).cut a = (S.gate e).cut a := by
  obtain ⟨x,rfl⟩ := h.surj a
  rw [h.turn_packed]
  exact (S.cuts.lim.congr (.of_forall fun i => (S.P i).stamp_twist_const ..)).trans
    ((S.rigid_gate e).cut_lim _).symm

theorem gate_packed (e : ∀ i, Equiv.Perm (Ω i)) (a) :
    (S.gate e).cut (S.packed L a) = S.packed L (S.twist L (fun i _ => e i) a) := by
  rw [← h.turn_const_cut, h.turn_packed]

theorem constant_turn (e : ∀ i, Equiv.Perm (Ω i)) (z) :
    S.turn L (fun i _ => e i) z = S.gate e z := by
  ext; rw [(h.rigid_turn _).ge, (S.rigid_gate _).ge, h.turn_const_cut]

theorem one_turn (z) : S.turn L 1 z = z := by
  ext t
  rw [(h.rigid_turn _).ge]
  generalize z.ge t = a
  obtain ⟨x,rfl⟩ := h.surj a
  rw [h.turn_packed]
  exact congrArg _ (funext fun i => (S.P i).twist_one ..)

theorem mul_turn (e d z) : S.turn L (e*d) z = S.turn L d (S.turn L e z) := by
  ext t
  rw [(h.rigid_turn _).ge, (h.rigid_turn _).ge, (h.rigid_turn _).ge]
  generalize z.ge t = a
  obtain ⟨x,rfl⟩ := h.surj a
  rw [h.turn_packed, h.turn_packed, h.turn_packed]
  exact congrArg _ (funext fun i => (S.P i).twist_mul ..)

theorem turn_split (e) {z} (hz : S.SplitScore L z) :
    S.SplitScore L (S.turn L e z) := by
  intro t
  rw [(h.rigid_turn e).ge]
  refine splitCuts_induction (p := fun a => (S.turn L e).cut a ∈ S.splitCuts L)
    (isClosed_splitCuts.preimage (h.rigid_turn e).continuous_cut) ?_ (hz t)
  intro a ha
  rw [h.turn_packed]
  exact steady.mem fun i => (S.P i).steady_twist _ _ (ha i)

variable [API] [BookAPI] [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

theorem edges {x} (hx : S.Calm x) :
    (S.eval L x).Edges (fun t => S.packed L (S.mark L x t)) := by
  apply (S.spec.rep_eval h hx).edges
  intro t
  rw [S.spec.cut_eval h hx]
  simp only [mixLaw_cut]
  rfl

theorem turn_mark {x} (hx : S.Calm x) (e) :
    S.turn L e (S.eval L x) = S.eval L (fun i j => (x i j).comap (e i j)) := by
  symm
  apply (h.edges (hx.comap e)).unique
  refine (h.rigid_turn e).edges (h.edges hx) fun t => ?_
  exact (h.turn_packed ..).trans (congrArg _ (funext fun i => (S.P i).mixedCut_splitGate ..))

end Clean
end OAI.NumberTheory.Langlands.Panel.Session
