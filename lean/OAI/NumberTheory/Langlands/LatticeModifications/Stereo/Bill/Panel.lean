module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Voice
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Tariff
public import OAI.NumberTheory.Langlands.Revenue

/-!
# Pull-back recovery from voice

Say kernels are counted with `Table` at one positive sticker.
We intend to compare subobjects *after* their pull-backs along epics.
The sources aren't assumed limited. But in **dual** orientation,
all the pulled kernels belong to a space of finite-rank cuts.

Suppose the invoice exhausted its budget in colengths, while an upper
split system pays the same budget in this source space. It suffices to
identify the pulled invoice as the upper system if invoice generation
("Heard") used some coarser obligations from the same system.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo
open Almanac Filter Topology OrderDual
open scoped Ac

/-- An annual quotient. -/
structure Bill (I : Type) extends Table I where
  src : ∀ i, (H i).C
  pole : ∀ i, Mor (src i) (X i)

namespace Bill

section

variable {C : Ac.{0}} [Abel C] [Measured C] {X Y : C}

theorem price (x : Sb X) : rk (toDual x) = gap ⊤ x := by
  rw [rk_flip, gap, top_inf_eq, Sb.rk_top, Sb.rk_eq, ← (len C).sb_add_quot x]
  simp

theorem gap_pull {f : Mor X Y} (e : f.Epic) (x y : Sb Y) :
    gap (f.pull x) (f.pull y) = gap x y :=
  le_antisymm (f.gap_pull ..) (by simpa only [e.push_pull] using f.gap_push (f.pull x) (f.pull y))

theorem rdist_pull {f : Mor X Y} (e : f.Epic) (x y : Sb Y) :
    rdist (f.pull x) (f.pull y) = rdist x y :=
  congrArg₂ (· + ·) (gap_pull e ..) (gap_pull e ..)

end

variable {I : Type} (b : Bill I)

abbrev ledger : Tariff b.U (fun i => (Sb (b.src i))ᵒᵈ) where
  fee _ := 1
  nonneg := .of_forall fun _ => zero_le_one
  base _ := (price ⊤).trans (gap_self _)

variable [Serre.Available.{0}]

abbrev track (x : b.Domain) (i : I) := toDual ((b.pole i).pull (x i))

structure Clear : Prop where
  ok : b.Ok
  epi : ∀ᶠ i in b.U.f, (b.pole i).Epic

namespace Clear

variable {b} (h : b.Clear)
include h

/-- The endorsed kernel, in the dual ledger. -/
def entry (x : b.Result) : b.ledger.Space :=
  b.ledger.val (b.track ((b.surjective h.ok) x).choose)

lemma comes (x : b.Domain) :
    Tendsto (fun i => rk (b.track x i) / b.ledger.fee i) b.U.f (𝓝 (rk (toDual (b.vote x)))) := by
  rw [price]
  refine (b.toTable.price h.ok x).congr' ?_
  filter_upwards [h.epi] with i e
  rw [track, price, ← (b.pole i).pull_top, gap_pull e, div_one]

lemma paid (x : b.Domain) : b.ledger.Paid (b.track x) :=
  ⟨_,(h.comes x).eventually (ge_mem_nhds (lt_add_one _))⟩

lemma merit (x y : b.Domain) :
    gap (b.ledger.val (b.track x)) (b.ledger.val (b.track y)) = gap (b.vote y) (b.vote x) := by
  refine tendsto_nhds_unique ((h.paid x).tracks.tendsto_gap (h.paid y).tracks)
    ((b.merit h.ok y x).congr' ?_)
  filter_upwards [h.epi] with i e
  rw [track,track,gap_toDual,gap_pull e, div_one]

lemma tracks (x : b.Domain) : b.ledger.Tracks (b.track x) (h.entry (b.vote x)) := by
  refine ⟨h.paid x,le_antisymm (gap_eq_zero.mp ?_) (gap_eq_zero.mp ?_)⟩ <;>
    rw [entry,h.merit, ((b.surjective h.ok) _).choose_spec, gap_self]

lemma costs (x : b.Result) : rk (h.entry x) = rk (toDual x) := by
  obtain ⟨p,rfl⟩ := b.surjective h.ok x
  exact tendsto_nhds_unique (h.tracks p).tendsto_rk (h.comes p)

lemma gap_entry (x y : b.Result) : gap (h.entry x) (h.entry y) = gap y x := by
  rw [entry,entry,h.merit, ((b.surjective h.ok) x).choose_spec,
    ((b.surjective h.ok) y).choose_spec]

lemma anti : Antitone h.entry := by
  intro x y xy
  rw [← gap_eq_zero,h.gap_entry]
  exact gap_eq_zero.mpr xy

lemma iso : Isometry h.entry :=
  Isometry.of_dist_eq fun x y => by
    rw [dist_eq_rdist,dist_eq_rdist,rdist,rdist,h.gap_entry,h.gap_entry, add_comm]

lemma top : h.entry ⊤ = ⊥ := by
  have e : b.track ⊤ = ⊥ := funext fun i => congrArg toDual (Mor.pull_top _)
  rw [← b.top h.ok, ← (h.tracks _).2, e, b.ledger.tracks_bot.2]

lemma inf (x y : b.Result) : h.entry (x ⊓ y) = h.entry x ⊔ h.entry y := by
  obtain ⟨p,rfl⟩ := b.surjective h.ok x
  obtain ⟨q,rfl⟩ := b.surjective h.ok y
  have e : b.track (p ⊓ q) = b.track p ⊔ b.track q :=
    funext fun i => congrArg toDual (Mor.pull_inf ..)
  rw [← b.inf h.ok, ← (h.tracks _).2, e, ((h.tracks p).sup (h.tracks q)).2]

variable {M : Type*}

lemma infs (x : M → b.Result) (p : Finset M) :
    h.entry (p.inf x) = p.sup (h.entry ∘ x) := by
  classical
  induction p using Finset.induction <;> simp_all only [Finset.inf_empty, Finset.sup_empty,
    Finset.inf_insert, Finset.sup_insert,h.top,h.inf,Function.comp_apply]

variable [GeneralizedBooleanAlgebra M]

attribute [local instance] RankMetric.orderClosedTopology

theorem recovers (k x : M → b.Result) (y : M → b.ledger.Space) (μ)
    (r : Revenue k μ) (v : ∀ m, Heard x m (k m))
    (s : Mask.Split y μ) (e : ∀ m, h.entry (x m) ≤ y m) :
    h.entry ∘ k = y := by
  have rich : Mask.Rich (h.entry ∘ k) μ := by
    intro a ε e
    obtain ⟨p,hp⟩ := ((revenue_iff r.mass).mp r).2 a ε e
    exact ⟨p,by simpa only [Mask.deficit, Function.comp_apply, h.costs] using hp⟩
  refine rich.recovery (h.anti.comp r.anti) ?_ s
  intro m
  apply le_of_tendsto (((h.iso.continuous.tendsto _).comp (v m)))
  refine .of_forall fun p => ?_
  rw [Function.comp_apply,h.infs,← s.split _ p]
  exact Finset.sup_mono_fun fun i _ => e i

end Clear
end Bill
end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
