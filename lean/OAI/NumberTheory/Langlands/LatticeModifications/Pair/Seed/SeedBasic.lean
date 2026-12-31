module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed
public import OAI.NumberTheory.Langlands.Length.Detects.NExactBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Grid.GridBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.CategoryTheory.Langlands.ExactChainBasic

/-!
# Calculus of positive masks
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed

open scoped Ac

variable {S : Ac.{0}} [Tensor S] {s : GridShape} {C : TriCat.{0}} {E : Ac.{0}}
variable {L : Layout S s} {G : Grid s C E} {a : Seed L G}
variable {b c : S} {T Z : C.ac}

lemma run_natural (a : Seed L G) (i : s.Label) (f : Mor b c) :
    a.real.map (L.wire i ◁ₐ f) ≫ₐ (a.run i c).hom =
      (a.run i b).hom ≫ₐ (G.eval i).map (a.w.map f) :=
  (a.compare i).natural f

lemma output_seq (a : Seed L G) (q : Mor (a.w b) T) (g : Mor T Z) (i : s.Label) :
    a.output (q ≫ₐ g) i = a.output q i ≫ₐ (G.eval i).map g := by
  simp [output]

lemma map_output (a : Seed L G) (f : Mor b c) (q : Mor (a.w c) T) (i : s.Label) :
    a.real.map (L.wire i ◁ₐ f) ≫ₐ a.output q i =
      a.output (a.w.map f ≫ₐ q) i := by
  rw [output, ← Mor.seq_assoc, run_natural, output, AF.map_seq, Mor.seq_assoc]

variable [Abel E]

lemma output_range (a : Seed L G) (q : Mor (a.w b) T) (i : s.Label) :
    (a.output q i).range = ((G.eval i).map q).range := by
  rw [output, Mor.range_seq, (a.run _ _).hom_epic.range, Mor.push_top]

variable [Abel S]
variable {U : L.Mask b} {q : Mor (a.w b) T}

lemma Presents.epic (hq : a.Presents U q) (i : s.Label) : (a.output q i).Epic :=
  (a.run _ _).hom_epic.seq (hq.epi.epic i)

lemma Presents.positive (hq : a.Presents U q) : a.Positive U := ⟨_, _, hq⟩

lemma Presents.iso (h : G.Good) (hq : a.Presents U q)
    {q' : Mor (a.w b) Z} (hq' : a.Presents U q') :
    ∃ e : IsoA T Z, q ≫ₐ e.hom = q' := by
  refine h.epi_iso hq.epi hq'.epi fun i ↦ ?_
  apply (a.run i b).hom_epic.pull_injective
  rw [← Mor.ker_seq, ← Mor.ker_seq]
  exact (hq.ker i).trans (hq'.ker i).symm

namespace Good

open CategoryTheory.Langlands

variable {R : Type*} [AddCommMonoid R] [PartialOrder R] {σ : Scale S R}
variable (h : a.Good σ)
include h

lemma detector : σ.ℓ.Detects a.real := ⟨h.exact, h.detects⟩

lemma positive_amp {B : S} (hb : σ.bat B) (hu : a.Positive U) :
    a.Positive (fun i => amp B (U i)) := by
  obtain ⟨T, _, hq⟩ := hu
  exact ⟨T, h.amplify hb hq⟩

lemma output_edge (q : Mor (a.w b) T) (t : s.Test) (n : ℕ) :
    a.real.map (L.edge t n ▷ₐ b) ≫ₐ a.output q _ =
      a.output q _ ≫ₐ G.edge T t n := by
  rw [output, output, ← Mor.seq_assoc, ← h.edge, Mor.seq_assoc, Mor.seq_assoc, G.edge_natural]

lemma change (e : IsoA c b) (hq : a.Presents U q) :
    a.Presents (fun i => (L.wire i ◁ₐ e.hom).pull (U i)) (a.w.map e.hom ≫ₐ q) := by
  refine ⟨⟨h.pos _, hq.epi.target, fun i ↦ ?_⟩, fun i ↦ ?_⟩
  · rw [AF.map_seq]
    exact ((G.eval i).iso (a.w.iso e)).hom_epic.seq (hq.epi.epic i)
  · rw [← map_output, Mor.ker_seq, hq.ker, h.exact.sub_pull]

lemma descend (f : Mor b c) (hq : a.Presents U q)
    {V : L.Mask c} {r : Mor (a.w c) Z} (hr : a.Presents V r)
    (hle : ∀ i, a.real.sub (U i) ≤
      (a.real.map (L.wire i ◁ₐ f)).pull (a.real.sub (V i))) :
    ∃ g : Mor T Z, q ≫ₐ g = a.w.map f ≫ₐ r := by
  refine h.grid.descend hq.epi hr.epi.target _ fun i ↦ ?_
  rw [← (a.run i b).hom_epic.pull_le_pull, ← Mor.ker_seq, ← Mor.ker_seq]
  change (a.output _ _).ker ≤ (a.output _ _).ker
  rw [hq.ker, ← map_output, Mor.ker_seq, hr.ker]
  exact hle i

variable [IsCancelAdd R]

lemma of_sameSb (hq : a.Presents U q) {V : L.Mask b}
    (he : ∀ i, σ.ℓ.SameSb (U i) (V i)) :
    a.Presents V q :=
  ⟨hq.epi, fun i ↦ (hq.ker i).trans ((h.detector.sub_inj _ _).mpr (he i))⟩

lemma test_pull {q : Mor (a.w b) T} (eq : G.Epi q)
    (U : L.Mask b) (V : ∀ i, Sb (G.eval i T))
    (hp : ∀ i, (a.output q i).pull (V i) = a.real.sub (U i)) (t : s.Test) :
    σ.ℓ.NExactMod (fun n => L.edge t n ▷ₐ b) (fun n => U (s.atTerm t n)) ↔
      ExactMod (G.edge T t) (fun n => V (s.atTerm t n)) := by
  rw [← h.detector.exactMod_iff]
  exact ExactMod.epi_iff (fun n => a.output q (s.atTerm t n))
    (fun _ ↦ (a.run _ _).hom_epic.seq (eq.epic _)) (fun _ ↦ hp _) (h.output_edge q t)

lemma tests (hu : a.Positive U) (t : s.Test) :
    σ.ℓ.NExactMod (fun n => L.edge t n ▷ₐ b) (fun n => U (s.atTerm t n)) := by
  obtain ⟨_, _, hq⟩ := hu
  rw [h.test_pull hq.epi U (fun _ ↦ ⊥) (fun i ↦ by rw [Mor.pull_bot, hq.ker]), ExactMod.bot_iff]
  exact h.grid.tests hq.epi.target t

lemma further (eq : G.Epi q) {f : Mor Z T} (hz : G.Pos Z)
    (hp : ∀ i, (a.output q i).pull ((G.eval i).map f).range = a.real.sub (U i))
    (test : ∀ t : s.Test,
      σ.ℓ.NExactMod (fun n => L.edge t n ▷ₐ b) (fun n => U (s.atTerm t n))) :
    ∃ W, ∃ g : Mor T W, G.Coker f g ∧ a.Presents U (q ≫ₐ g) := by
  have htest : G.Accepts f := fun t ↦
    (h.test_pull eq U _ hp t).mp (test t)
  obtain ⟨_, g, hc, -⟩ := h.grid.realize hz eq.target htest
  exact ⟨_, g, hc, eq.seq hc.toEpi, fun i ↦ by
    rw [output_seq, Mor.ker_seq, ← (hc.exact i).range, hp]⟩

lemma adjoin (f : Mor c b) (hq : a.Presents U q)
    (V : L.Mask b) (hv : ∀ i, V i = U i ⊔ (L.wire i ◁ₐ f).range)
    (test : ∀ t : s.Test,
      σ.ℓ.NExactMod (fun n => L.edge t n ▷ₐ b) (fun n => V (s.atTerm t n))) :
    ∃ W, ∃ g : Mor T W, G.Coker (a.w.map f ≫ₐ q) g ∧ a.Presents V (q ≫ₐ g) := by
  refine h.further hq.epi (h.pos _) (fun i ↦ ?_) test
  rw [← output_range, ← map_output, Mor.range_seq, Mor.pull_push, hq.ker,
    hv, h.exact.sub_sup, h.exact.sub_range, sup_comm]

lemma chain {b : ℕ → S} {T : ℕ → C.ac} {q : ∀ n, Mor (a.w (b n)) (T n)}
    (U : ∀ n, L.Mask (b n)) (d : ∀ n, Mor (b n) (b (n + 1)))
    (hq : ∀ n, a.Presents (U n) (q n)) :
    (∀ i, σ.ℓ.NExactMod (fun n => L.wire i ◁ₐ d n) (fun n => U n i)) ↔
      ∃ g : ∀ n, Mor (T n) (T (n + 1)), G.Pointwise g ∧
        ∀ n, q n ≫ₐ g n = a.w.map (d n) ≫ₐ q (n + 1) := by
  simp only [← h.detector.exactMod_iff]
  have lift (g : ∀ n, Mor (T n) (T (n + 1)))
      (eg : ∀ n, q n ≫ₐ g n = a.w.map (d n) ≫ₐ q (n + 1)) (i : s.Label) :
      ExactMod (fun n => a.real.map (L.wire i ◁ₐ d n)) (fun n => a.real.sub (U n i)) ↔
        ExactChain (fun n => (G.eval i).map (g n)) :=
    ExactMod.quotient_iff (fun n => a.output (q n) i)
      (fun n ↦ (hq n).epic i) (fun n ↦ (hq n).ker i)
      (fun n ↦ by rw [map_output, ← eg, output_seq])
  constructor
  · intro hd
    choose g eg using fun n ↦ h.descend (d n) (hq n) (hq (n + 1))
      (fun i ↦ (hd i).le_pull n)
    exact ⟨g, fun i ↦ (lift g eg i).mp (hd i), eg⟩
  · rintro ⟨g, hex, eg⟩ i
    exact (lift g eg i).mpr (hex i)

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Seed
