module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Trellis
public import OAI.NumberTheory.Langlands.Price.SeqDefs
import OAI.NumberTheory.Langlands.DG.SeqPointwise
import OAI.NumberTheory.Langlands.Price.SeqMap
import OAI.NumberTheory.Langlands.DMapSummit

/-!
# Pointwise capture of sequence colimits
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord

set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG

variable {K : Shape} {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
  {P : Price C.triCat}
  {Q : K.Obj → Price D.triCat}
  {R : K.Obj → Price E.triCat}
  {F : Enh C (K ⤇ E)} {p : D ⟶ E} {r : ℝ}

lemma clutch_up
    (b : ∀ t, (Q t).DirectComplete) (c : ∀ t, (R t).DirectComplete)
    (u : ∀ t, P.MapBounded (R t) (((vert E t).post C.bar).obj F).h)
    (v : ∀ t, p.Shows (Q t) (R t) r)
    {X} (a : P.SeqSummit X) {x}
    (e : Nonempty ((p.rep.post K).comp x ≅ F.comp X)) :
    Seal.SeesUp (p.rep.post K) x := by
  have h t : (Q t).SeqSummit (((vert D t).post seq).obj x) := by
    refine (v t).seq_iff.mp ((a.comp (u t)).iso ?_)
    rw [← layer_post, ← Strict.post_comp]
    exact ((vert E t).post seq).h.mapIso e.some.symm
  obtain ⟨y, f, i⟩ := seq.exists_colim_pointwise (X := x) (fun t => by
    obtain ⟨_, _, m⟩ := (b t).seqConv (h t)
    exact ⟨_, _, ((h t).conv_iff (b t)).mp m⟩)
  obtain ⟨z, g, s⟩ := (seq ⤇ _).triCat.cone f
  refine ⟨_, _, _, _, s, seq.isConst_pointwise (fun t => (i t).isConst),
    seq.isNull_pointwise (fun t => ?_)⟩
  have d := ((h t).conv_iff (b t)).mpr (i t)
  have dz := ((Price.seqConv_iff (((vert D t).post seq).exact s)).mp d).2
  rw [layer_post]
  exact (c t).isNull (dz.map_bounded (v t).bounded)

lemma clutch_down
    (b : ∀ t, (Q t).InverseComplete) (c : ∀ t, (R t).InverseComplete)
    (u : ∀ t, P.MapBounded (R t) (((vert E t).post C.bar).obj F).h)
    (v : ∀ t, p.Shows (Q t) (R t) r)
    {X} (a : P.TwrSummit X) {x}
    (e : Nonempty ((p.rep.post K).comp x ≅ F.comp X)) :
    Seal.SeesDown (p.rep.post K) x := by
  have h t : (Q t).TwrSummit (((vert D t).post twr).obj x) := by
    refine (v t).twr_iff.mp ((a.comp (u t)).iso ?_)
    rw [← layer_post, ← Strict.post_comp]
    exact ((vert E t).post twr).h.mapIso e.some.symm
  obtain ⟨y, f, i⟩ := twr.exists_lim_pointwise (X := x) (fun t => by
    obtain ⟨_, _, m⟩ := (b t).twrConv (h t)
    exact ⟨_, _, ((h t).conv_iff (b t)).mp m⟩)
  obtain ⟨z, g, s⟩ := (twr ⤇ _).triCat.cone f
  refine ⟨_, _, _, _, s, twr.isConst_pointwise (fun t => (i t).isConst),
    twr.isNull_pointwise (fun t => ?_)⟩
  have d := ((h t).conv_iff (b t)).mpr (i t)
  have dz := ((Price.twrConv_cone (((vert D t).post twr).exact s)).mp d).2
  rw [layer_post]
  exact (c t).isNull (dz.map_bounded (v t).bounded)

omit [Stable D] [Stable E] in
lemma reflect_post (p : Enh D E) (h : p.h.ReflectsIsomorphisms) :
    (p.post K).h.ReflectsIsomorphisms := by
  refine ⟨fun {_ _} f hf => isIso_of_atV f (fun t => ?_)⟩
  have : IsIso (p.h.map (atV f t)) := by
    rw [← atV_post_enh]
    exact inferInstanceAs (IsIso ((vert E t).h.map ((p.post K).h.map f)))
  exact isIso_of_reflects_iso _ p.h

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
