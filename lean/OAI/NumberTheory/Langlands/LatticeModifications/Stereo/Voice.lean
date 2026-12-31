module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Table
public import OAI.NumberTheory.Langlands.Mask.Basic
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# The partition-limit voice criterion
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo

open Filter Topology
open scoped Ac

variable {M : Type*} [GeneralizedBooleanAlgebra M]
variable {X Y Z : Type*} [Lattice X] [OrderTop X] [MetricSpace X]
    [Lattice Y] [OrderTop Y] [MetricSpace Y] [Lattice Z] [OrderTop Z] [MetricSpace Z]

structure Mic (f : X → Y) : Prop where
  iso : Isometry f
  top : f ⊤ = ⊤
  inf (x y : X) : f (x ⊓ y) = f x ⊓ f y

lemma Mic.id : Mic (fun x : X => x) := ⟨isometry_id, rfl, fun _ _ => rfl⟩

lemma Mic.comp {f : X → Y} {g : Y → Z} (k : Mic g) (h : Mic f) : Mic (fun x => g (f x)) where
  iso := k.iso.comp h.iso
  top := by rw [h.top, k.top]
  inf _ _ := by rw [h.inf, k.inf]

omit [GeneralizedBooleanAlgebra M] in
lemma Mic.infs {f : X → Y} (h : Mic f) (s : Finset M) (w : M → X) :
    f (s.inf w) = s.inf (fun x => f (w x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, Finset.inf_empty, h.top]
  | insert _ _ _ ih => rw [Finset.inf_insert, Finset.inf_insert, h.inf, ih]

def Heard (w : M → X) (Ω : M) (x : X) : Prop :=
  Tendsto (fun p : Finpartition Ω => p.parts.inf w) atBot (𝓝 x)

def voice (w : M → X) (Ω : M) : X :=
  limUnder atBot (fun p : Finpartition Ω => p.parts.inf w)

def Sounds (w : M → X) : Prop :=
  ∀ Ω, Heard w Ω (voice w Ω)

lemma Heard.voice_eq {w : M → X} {Ω : M} {x} (h : Heard w Ω x) : voice w Ω = x :=
  Tendsto.limUnder_eq h

lemma Mic.heard {f : X → Y} (h : Mic f) (w : M → X) (Ω : M) (x : X) :
    Heard w Ω x ↔ Heard (fun b => f (w b)) Ω (f x) := by
  unfold Heard
  rw [h.iso.isEmbedding.tendsto_nhds_iff]
  simp only [Function.comp_def, h.infs]

lemma hears [CompleteSpace X] {f : X → Y} (h : Mic f) (w : M → X) (Ω : M)
    (y : Y) (k : Heard (fun b => f (w b)) Ω y) :
    Heard w Ω (voice w Ω) ∧ f (voice w Ω) = y := by
  have c : IsClosed (Set.range f) := h.iso.isClosedEmbedding.isClosed_range
  have e : y ∈ Set.range f :=
    c.mem_of_tendsto k (Eventually.of_forall fun p => ⟨_, h.infs _ _⟩)
  obtain ⟨x, rfl⟩ := e
  have t := (h.heard w Ω x).mpr k
  rw [t.voice_eq]
  exact ⟨t, rfl⟩

lemma tunes [CompleteSpace X] {f : X → Z} {g : Y → Z} (h : Mic f) (k : Mic g)
    {w : M → X} {v : M → Y} {Ω : M} (e : ∀ m, f (w m) = g (v m))
    {y : Y} (a : Heard v Ω y) :
    Heard w Ω (voice w Ω) ∧ f (voice w Ω) = g y := by
  apply hears h
  rw [show (fun m => f (w m)) = (fun m => g (v m)) from funext e]
  exact (k.heard v Ω y).mp a

namespace Mic

variable {A B : Ac} [Abel A] [Abel B] [Measured A] [Measured B]

lemma sub {F : AF A B} (h : F.Scales 1) (X : A) : Mic (F.sub (X := X)) where
  iso := by
    apply Isometry.of_dist_eq
    intro a b
    rw [Sb.dist_eq, Sb.dist_eq]
    exact h.sbDist_eq ..
  top := by simp
  inf := h.exact.sub_inf

lemma push {X Y : A} (i : IsoA X Y) : Mic i.hom.push where
  iso := by
    apply Isometry.of_dist_eq
    intro a b
    refine le_antisymm (i.hom.dist_push_le ..) ?_
    simpa only [i.hom_monic.pull_push] using i.hom.dist_pull_le (i.hom.push a) (i.hom.push b)
  top := by rw [Mor.push_top, i.hom_epic.range]
  inf := i.hom_monic.push_inf

end Mic

namespace Table

variable [Serre.Available.{0}] {I : Type} (t : Table I)

def choir (p : M → t.Domain) := voice (fun m => t.vote (p m))

lemma hears_charge (h : t.Ok) (p : M → t.Domain) (Ω : M) (k : t.Domain)
    (a : ∀ ε > 0, ∀ᶠ s : Finpartition Ω in atBot, Charge t.U.f k (s.parts.inf p) ε) :
    Heard (fun m => t.vote (p m)) Ω (t.vote k) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  filter_upwards [a (ε / 2) (by linarith)] with s b
  rw [← t.infs h, dist_comm]
  exact lt_of_le_of_lt ((t.charge h ..).mp b) (by linarith)

lemma travels [t.U.CI] (p : M → t.Domain) (v : M → Y)
    {f : t.Result → Z} {g : Y → Z} (h : Mic f) (k : Mic g)
    (e : ∀ m, f (t.vote (p m)) = g (v m)) {Ω y} (a : Heard v Ω y) :
    Heard (fun m => t.vote (p m)) Ω (t.choir p Ω) ∧ f (t.choir p Ω) = g y :=
  tunes h k e a

end Table

end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
