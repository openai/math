module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Acoustics
public import OAI.NumberTheory.Langlands.LatticeModifications.Instance
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ordinary
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Dest
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallPlumb
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.CompatibleRoot
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck.Chart.Arc.Through.Unfurl

/-! # Plain acoustics -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open AG Space Wall Shape

variable {R : Roster} {S : Shape R} {O : Layer S}
  {Y : Deck O Empty} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {ct : Y.Activation r C} {P : Y.Spar}
  {s : Y.special.gd.Pixel} {L : EPicR s.gd} {Z : Set (Y.space F.ring)}
  {d : D.Stone} {b : EReal} {u : C.Strings → EReal}

private lemma selected
    {p : RootPt Y.special R.home} (hp : point p.pt ⊥ ∈ s.set) (a h) :
    point (p.act a h).pt ⊥ ∈ s.set := by
  let w : Y.special.gd.arr R.home := ⟨p.pt,Actor.lower le_top a,by rw [Y.special.input_zero]; exact h.lower _⟩
  exact (s.stable (point w ⊥)).mp hp

lemma Potential.flatWS (hu : Potential ct s Z L d b u)
    (h : (World.plain C).Compatible ct P)
    {x c} (hx : (World.plain C).Safe ct s d x c) (m : ℝ) :
    C.FlatWS (clip m ∘ u) (C.ball x c) := by
  intro A _ _ _ _ _ _ hA z hz
  obtain ⟨p,hp,safe⟩ := hx
  cases isEmpty_or_nonempty (A →ₐ[F.K] F.K)
  · exact hu.flat hA z p hp isEmptyElim m
  rename_i ha
  obtain ⟨r⟩ := ha
  have read t : ∃ a h, p.act a h = ct.root d (z.eval t) 0 := by
    obtain ⟨f,v,hf,e⟩ := safe _ (hz t)
    rw [← e]
    exact h.common World.plain_valid d hf rfl
  obtain ⟨a,ha,ea⟩ := read r
  refine hu.flat hA z _ (selected hp a ha) (fun t => ?_) m
  obtain ⟨b,hb,eb⟩ := read t
  have e : (p.act a ha).badge = (p.act b hb).badge := by
    rw [ea,eb]; exact z.stable_badge ..
  have : a = b := p.badge.freely (h := ha) (h' := hb) e
  subst b
  exact eb.symm

open Scene Tune in
private lemma rotate_flat {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
    [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
    (a : C.FlatArc A) (i : R.JAll) :
    ∃ w : C.FlatArc A, ∀ z, w.eval z = i • a.eval z := by
  obtain ⟨c,hc,f,h⟩ := a.flat
  let b : C.FlatArc A := .const (i • f)
  obtain ⟨w,hw,e⟩ := (b.lift hc (u := a.tune.data) h.data.symm).exists
  refine ⟨w,fun z => ?_⟩
  have hw' := hw.map (F.eval z)
  have h' := h.map (F.eval z)
  change Tune.Near _ ((const _ _).map _) _ at hw'
  rw [map_const,const_osc] at hw' h'
  have hz : Tune.Near (.const c) (ofFramed (i • a.eval z)) (ofFramed (i • f)) :=
    ⟨h'.data,fun j => Gauge.Congr.mul (.refl ..) (h'.close j)⟩
  refine congrArg Tune.toFramed ((hw'.symm.trans hz.symm).ext (.const hc) ?_)
  rw [data_map,e]
  rfl

lemma Potential.tape (hu : Potential ct s Z L d b u)
    {crest : Y.Crest ct} (total : Total crest) (m : ℝ) (hm : ↑m < b) :
    (World.plain C).Tape crest s Z (price L) d m (clip m ∘ u) where
  loc := by
    obtain ⟨c,hc⟩ := hu.below
    have bot x : u x ≠ ⊥ := ((EReal.bot_lt_coe _).trans_le (hc x)).ne'
    refine ⟨by rw [← Set.image_univ]; exact bddBelow_clip hc _, fun x => clip_le (bot x), ?_, ?_⟩
    · intro x _
      choose f hf using fun i => Tags.Framed.string_surjective (x i)
      exact ⟨f, 0, (funext hf).symm⟩
    · rintro _ f v rfl h
      rw [Subsingleton.elim v 0]
      apply hu.location
      exact (((clip_lt (bot _)).mp h).resolve_left (lt_irrefl m)).trans hm
  flat := by
    intro A _ _ _ _ _ _ a v g i h
    obtain ⟨p,hp,e⟩ := h.fixed
    obtain ⟨w,hw⟩ := rotate_flat a i
    have eq z : i • g z = w.strings z :=
      (congrArg (i • ·) (h.has z)).trans (by
        rw [Scene.FlatArc.strings,hw,Scene.Framed.strings_smul])
    simp only [eq]
    refine hu.flat h.curve w (i • p) hp (fun z => ?_) m
    rw [hw,ct.root_smul, Subsingleton.elim (0 : F.Vec Empty) (v.atPt z),e]
  sweep := by
    intro K T g hg mv j
    refine ((hu.sweep g hg mv j m hm).and (total j)).mono ?_
    rintro U _ a ⟨h,t⟩ i he z x ⟨f,v,hf,e⟩
    refine ⟨a.path.strings,fun y => ?_,e.strings.trans (Eq.symm hf),h i he⟩
    obtain ⟨f,hf,e⟩ := t he y
    exact ⟨f, 0, e.symm, hf⟩

lemma heard (box : Scene.BoxChordAPI)
    (h : (World.plain C).Compatible ct P)
    {crest : Y.Crest ct} (total : Total crest)
    (r : ℕ) (wt : PlaqueRoot D.plaques → ℝ) (I : ℝ) :
    (acoustic ct s Z L r wt I).Compatible ((World.plain C).outlet crest s Z (price L)) where
  ball := rfl
  ne x c := ⟨x, C.mem_ball x c⟩
  anti x := C.antitone_ball x
  safe := rfl
  tape hu := Potential.tape hu total
  ray hu _ _ hc hx m := by
    refine Scene.ray box hc ?_ (Potential.flatWS hu h hx m)
    obtain ⟨_,hc⟩ := hu.below
    rw [← Set.image_univ]
    exact bddBelow_clip hc _

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
