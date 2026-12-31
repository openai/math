module

public import OAI.NumberTheory.Langlands.LatticeModifications.Widen.Mate
import OAI.NumberTheory.Langlands.TriCat.CuffCut
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display.DisplayReflect

/-!
# The widening square: agreement on generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bedplate

open CategoryTheory DG TriCat Graph Widen

variable {ι : Type} {L : Lab ι} {G : Graph} {S T : Bedplate L G}
    {r s : ℝ} {θ θ' : S.C ⟶ T.C}

lemma Narrow.jointly (h : T.Narrow) : Jointly T.gen := by
  intro i j
  obtain ⟨_, _, _, hi, hj⟩ := h i j
  exact ⟨_, _, hi, hj, trivial⟩

namespace Widening

lemma source_narrow (h : S.Widening T r θ) : S.Narrow := by
  intro i j
  obtain ⟨z, hz, a, hi, hj⟩ := h.narrow i j
  obtain ⟨_, k⟩ := h.banded
  refine ⟨z, hz, a, ?_, ?_⟩
  · exact ⟨(h.shows hz).high_iff.mp ((k i).high hi.1),
      (h.shows hz).low_iff.mp ((k i).low hi.2)⟩
  · exact ⟨(h.shows hz).high_iff.mp ((k j).high hj.1),
      (h.shows hz).low_iff.mp ((k j).low hj.2)⟩

/-- A loop certified as a period by one widening already acts as zero on the
narrow generator. Hence any competing banding must kill it too. -/
lemma kill (h : S.Widening T r θ) {q : T.gen ⟶ S.gen.post θ.h} {i} {e : G.edge i i}
    (k : Cuff (C := T.C.triCat) (T.gen.map e) (q.app i)) : S.gen.map e = 0 := by
  obtain ⟨z, hz, a, hi, _⟩ := h.narrow i i
  have hy := k.chain.ioc hi
  have d := (h.shows hz).display'
  apply d.short_zero ((h.shows hz).high_iff.mp hy.1) ((h.shows hz).low_iff.mp hy.2)
  apply k.chain.cancel hi.1 hy.2
  change q.app i ≫ (S.gen.post θ.h).map e = _
  rw [← q.naturality]
  exact k.pq.trans (by simp)

variable {q : T.gen ⟶ S.gen.post θ.h}

lemma knob (h : S.Widening T r θ) (k : Pinned q) (θ' : S.C ⟶ T.C) :
    Knob q (S.gen.post θ'.h) := by
  intro i
  obtain ⟨e, l⟩ := k i
  refine ⟨e, l, ?_⟩
  change θ'.h.map (S.gen.map e) = 0
  rw [h.kill l]
  exact θ'.exact.map_zero

lemma iso (h : S.Widening T r θ) (k : S.Widening T s θ') :
    Nonempty (S.gen.post θ.h ≅ S.gen.post θ'.h) := by
  obtain ⟨_, u⟩ := h.pinned
  obtain ⟨_, v⟩ := k.pinned
  obtain ⟨i, _⟩ := (h.knob u θ').cross (k.knob v θ) h.narrow.jointly
  exact ⟨i⟩

variable {D : DGCat.{0}} [Stable D] {f : T.C ⟶ D} {g : S.C ⟶ D}

lemma knob_post (h : S.Widening T r θ) (k : Pinned q) (f : T.C ⟶ D) (g : S.C ⟶ D) :
    Knob ((Rep.postF f.h).map q) (S.gen.post g.h) := by
  intro i
  obtain ⟨e, l⟩ := k i
  refine ⟨e, l.map f.exact, ?_⟩
  change g.h.map (S.gen.map e) = 0
  rw [h.kill l]
  exact g.exact.map_zero

variable {q' : T.gen.post f.h ⟶ S.gen.post g.h}

lemma match_of_jointly (h : S.Widening T r θ) (k : Pinned q) (k' : Banding q')
    (m : Jointly (T.gen.post f.h) fun P => ∀ i, P.Z (f.obj (θ.obj (S.gen.obj i))) =
      P.Z (g.obj (S.gen.obj i))) :
    ∃ i : (S.gen.post θ.h).post f.h ≅ S.gen.post g.h,
      (Rep.postF f.h).map q ≫ i.hom = q' :=
  (h.knob_post k f g).iso k' m

/-- Closes the square in the common-price situation. -/
lemma square {p : (ι → ℂ) → Price D.triCat} (h : S.Widening T r θ)
    (hf : ∀ ⦃z⦄, z ∈ L.tube → f.Shows (T.price z) (p z) s)
    (hg : ∀ ⦃z⦄, z ∈ L.tube → g.Shows (S.price z) (p z) (r * s))
    (k : Banded (T.gen.post f.h) (S.gen.post g.h)) :
    Nonempty (S.gen.post (θ ≫ f).h ≅ S.gen.post g.h) := by
  obtain ⟨_, k⟩ := k
  obtain ⟨_, m⟩ := h.pinned
  suffices m' : Jointly (T.gen.post f.h) fun P => ∀ i, P.Z (f.obj (θ.obj (S.gen.obj i))) =
      P.Z (g.obj (S.gen.obj i)) by
    obtain ⟨e, _⟩ := h.match_of_jointly m k m'
    exact ⟨(S.gen.postIso (DMap.hComp θ f)) ≪≫ e⟩
  intro i j
  obtain ⟨z, hz, a, hi, hj⟩ := h.narrow i j
  refine ⟨p z, a, ⟨(hf hz).high hi.1, (hf hz).low hi.2⟩,
    ⟨(hf hz).high hj.1, (hf hz).low hj.2⟩, fun v => ?_⟩
  rw [(hg hz).charge, (hf hz).charge, (h.shows hz).charge, Complex.ofReal_mul,
    mul_comm (r : ℂ) s, mul_assoc]

end Widening

end OAI.NumberTheory.Langlands.LatticeModifications.Bedplate
