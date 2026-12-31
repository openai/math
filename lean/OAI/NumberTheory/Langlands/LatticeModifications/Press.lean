module
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Relief.Imprint
import OAI.NumberTheory.Langlands.DG.TwNatural
import OAI.NumberTheory.Langlands.DG.TwHull
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Relief.Picket
import OAI.NumberTheory.Langlands.LatticeModifications.Test.Positive
import OAI.NumberTheory.Langlands.DG.Fibration

/-!
# Transfer of packet relief law to enhanced tester representations
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark
open _root_.CategoryTheory DG

variable {A B : DGCat.{0}} {m r : Mark A} {n s : Mark B}
    {F : A.Obj ⥤ B.Obj}

/-- Natural compatibility of marks across an ordinary functor. -/
structure Seal (m : Mark A) (n : Mark B) (F : A.Obj ⥤ B.Obj) where
  iso (x) : F.obj (m.obj x) ≅ n.obj (F.obj x)
  marks (x) : F.map (m.arrow x) ≫ (iso x).hom = n.arrow (F.obj x)
  natural {x y} (f : x ⟶ y) :
    F.map (m.h.map f) ≫ (iso y).hom = (iso x).hom ≫ n.h.map (F.map f)

namespace Seal
variable (u : Seal m n F) (v : Seal r s F)

/-- Two-step comparison. -/
def step (x) : F.obj (r.obj (m.obj x)) ≅ s.obj (n.obj (F.obj x)) :=
  v.iso (m.obj x) ≪≫ s.h.mapIso (u.iso x)

lemma letter (x) :
    F.map (r.arrow (m.obj x)) ≫ (u.step v x).hom =
    (u.iso x).hom ≫ s.arrow (n.obj (F.obj x)) := by
  rw [step, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, v.marks]
  exact (s.naturality _).symm

lemma word (x) :
    F.map (r.h.map (m.arrow x)) ≫ (u.step v x).hom =
    (v.iso x).hom ≫ s.h.map (n.arrow (F.obj x)) := by
  rw [step, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, v.natural, Category.assoc,
    ← s.h.map_comp, u.marks]

variable [F.Full] [F.Faithful]

private lemma reflect {x y z : A.Obj} {q r : B.Obj} (f : x ⟶ y) (g : x ⟶ z)
    (i : F.obj y ≅ q) (j : F.obj z ≅ r) (k : q ≅ r)
    (p : F.map f ≫ i.hom ≫ k.hom = F.map g ≫ j.hom) :
    ∃ h : y ≅ z, f ≫ h.hom = g := by
  refine ⟨F.preimageIso (i ≪≫ k ≪≫ j.symm), F.map_injective ?_⟩
  rw [← cancel_mono j.hom]
  simpa using p

include u v in
lemma commute (h : n.Backs n s.h) : m.Backs m r.h := by
  intro x
  obtain ⟨k, p⟩ := h (F.obj x)
  apply reflect _ _ (u.step v x) (v.step u x) k
  rw [← Category.assoc, u.word, Category.assoc, p, v.letter]

omit [F.Full] in
include u in
lemma echo (h : n.Self) : m.Self := fun x => by
  apply F.map_injective
  rw [← cancel_mono (u.step u x).hom, u.letter, u.word, h]

end Seal

/-- The (pointwise) law of marked endomorphisms is reflected along fully
faithful functors equipped with natural compatibility of the marks. -/
theorem Law.reflect {D : Type} [AddCommMonoid D] {M : D → Mark A} {N : D → Mark B}
    (h : Law N) [F.Full] [F.Faithful] (ζ : ∀ d, Seal (M d) (N d) F) :
    Law M where
  zero x := by
    suffices IsIso (F.map ((M 0).arrow x)) from isIso_of_reflects_iso _ F
    suffices IsIso (F.map ((M 0).arrow x) ≫ ((ζ 0).iso x).hom) from
      IsIso.of_isIso_comp_right _ ((ζ 0).iso x).hom
    rw [(ζ 0).marks]
    exact h.zero _
  add d e x := by
    obtain ⟨k, p⟩ := h.add d e (F.obj x)
    apply Seal.reflect _ _ ((ζ _).iso x) ((ζ d).step (ζ e) x) k
    rw [← Category.assoc, (ζ _).marks, p, F.map_comp, Category.assoc, Seal.letter,
      ← Category.assoc, (ζ d).marks]
  comm d e := (ζ d).commute (ζ e) (h.comm d e)
  self d := (ζ d).echo (h.self d)

end OAI.NumberTheory.Langlands.LatticeModifications.Collapse.Mark

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test
open _root_.CategoryTheory DG Collapse

variable {ι κ : Type} {S : Test ι} {T : Test κ} {C : DGCat.{0}}

-- Avoid unnecessary reductions through enhancements.
set_option backward.isDefEq.lazyProjDelta false

namespace Relief

private lemma front {A B C : Ch} {f : Chain A B} {g : Chain B C}
    (u : g.QuasiIso) (w : (g.comp f).QuasiIso) : f.QuasiIso := by
  intro n
  have h := w n
  rw [Chain.comp_homology] at h
  constructor
  · intro x y e
    exact h.injective (congrArg (g.homology n) e)
  · intro y
    obtain ⟨x, s⟩ := h.surjective (g.homology n y)
    exact ⟨x, (u n).injective s⟩

private lemma front_qff {A B C : DGCat.{0}} {f : Strict A B} {g : Strict B C}
    (u : g.QFF) (w : (g.comp f).QFF) : f.QFF :=
  fun x y => front (u _ _) (w x y)

/-- Restriction is fully faithful even for unstable targets:
embed the target in its pre-triangulated envelope. -/
lemma qff [MoritaLaw] (S : Test ι) (C : DGCat.{0}) : (S.embed.pre C).QFF := by
  change (S.embed.barMap.pull C).QFF
  apply front_qff ((tw.ι_qff C).post _)
  rw [Strict.post_pull]
  exact (S.pre_embed _).comp ((tw.ι_qff C).post _)

lemma reply (S : Test ι) (C : DGCat.{0}) : Reply.Good S C (S.answer C) := by
  unfold answer
  apply Classical.epsilon_spec
  refine ⟨⟨pre2 C⟩, ⟨?_, ?_⟩⟩
  · simp only
    exact pre2_comp C
  · simp only
    exact atV_pre2

variable [RoofLaw]

lemma avatar (f : S.Up T) : Nonempty (f.Avatar f.lift) := by
  refine Classical.epsilon_spec (p := fun g => Nonempty (f.Avatar g)) ?_
  obtain ⟨g, h⟩ := S.desc (T.q.comp (cpx.map f.f).enh)
    (fun X r => (T.null_iff.mp (f.preserves X r)))
  refine ⟨g, ⟨eqToIso ?_⟩⟩
  rw [embed, ← DGCat.Obj.comp_assoc, h, embed, DGCat.Obj.comp_assoc, DGCat.Obj.comp_assoc]
  unfold Up.lin
  rw [← Strict.comp_enh, ← Strict.comp_enh]
  rw [← tw.ι_tw]
  rfl

lemma pre_surj {F G : Enh S.T S.T} :
    Function.Surjective (fun f : F ⟶ G => preMap S.embed f) :=
  (qff S S.T).bijective F G |>.surjective

lemma core (m : S.Push) : m.At m.core.s := by
  refine Classical.epsilon_spec (p := m.At) ?_
  obtain ⟨i⟩ := avatar m.move
  let s : (lin S.Packet).eta ⟶ m.move.lin :=
    eqToHom (by rw [lin.map_id, Strict.id_enh]) ≫ lin.map2 m.s
  let g : S.T.eta.comp S.embed ⟶ S.embed.comp m.move.lin :=
    eqToHom (by rw [DGCat.Obj.comp_eta, DGCat.Obj.eta_comp]) ≫ postMap S.embed s
  obtain ⟨f, e⟩ := pre_surj (g ≫ i.inv)
  refine ⟨f, i, s, ?_, ?_⟩
  · intro a
    rw [← lin.atV_map2]
    have d : Aligned s (lin.map2 m.s) := by unfold s; exact chopped ..
    exact (d.vertex a).eq
  · dsimp only at e
    rw [e, Category.assoc, i.inv_hom_id, Category.comp_id]

omit [RoofLaw] in
lemma shadow (m : S.Push) (X : Enh S.T C) :
    Aligned ((m.mark C).arrow X) (postMap X m.core.s) := by
  simp only [Mark.arrow, Push.mark]
  apply Aligned.trans (toe ..)
  exact Aligned.of_eq ((reply S C).onV m.core.s X)

omit [RoofLaw] in
private lemma undress {A : Type} [Category A] {x y a b : A} (e : x = a) (d : y = b)
    (f : a ⟶ b) [IsIso f] :
    ∃ i : x ≅ y, Aligned i.hom f := by
  subst x y
  exact ⟨asIso f, Aligned.refl⟩

abbrev look (S : Test ι) (C : DGCat.{0}) : (S.Rep C).Obj ⥤ (Rep S C).Obj :=
  (S.embed.pre C).h

/-- Whisker the core comparison with each representation to get the
comparison of marks across restriction of representations. -/
lemma seal_of (m : S.Push) (C : DGCat.{0}) :
    Nonempty (Mark.Seal (m.mark C) (raw C m) (look S C)) := by
  obtain ⟨i, h⟩ := symbol_of (core m)
  have w (X : Enh S.T C) :
      ∃ j : (look S C).obj ((m.mark C).obj X) ≅ (raw C m).obj ((look S C).obj X),
        Aligned j.hom (postMap X i.hom) :=
    undress (DGCat.Obj.comp_assoc X m.core.T S.embed)
      (DGCat.Obj.comp_assoc X S.embed m.move.lin) _
  choose j e using w
  refine ⟨⟨j, fun X => ?_, fun {X Y} f => ?_⟩⟩
  · have a : Aligned ((look S C).map ((m.mark C).arrow X))
        (postMap X (preMap S.embed m.core.s)) :=
      (preMap_aligned ..).symm.trans <| ((shadow m X).pre S.embed).trans (preMap_postMap ..)
    apply Aligned.eq
    apply Aligned.trans (a.comp (e X))
    rw [← postMap_comp]
    apply Aligned.trans (h.post X)
    apply Aligned.trans (postMap_postMap ..).symm
    exact (lifts_arrow m (X.comp S.embed)).symm
  · have a : Aligned ((look S C).map ((m.mark C).h.map f))
        (preMap (m.core.T.comp S.embed) f) :=
      (preMap_aligned ..).symm.trans <| ((as_pre m.core.T f).pre S.embed).trans
        (preMap_preMap ..).symm
    have b : Aligned ((raw C m).h.map ((look S C).map f))
        (preMap (S.embed.comp m.move.lin) f) :=
      (as_pre m.move.lin _).trans <| ((preMap_aligned S.embed f).symm.pre m.move.lin).trans
        (preMap_preMap ..).symm
    apply Aligned.eq
    apply Aligned.trans (a.comp (e Y))
    rw [← post_pre_comm]
    exact ((e X).comp b).symm

omit [RoofLaw] in
private lemma finish {A B : DGCat.{0}} {M : Mark A} {N : Mark B}
    {F : A.Obj ⥤ B.Obj} [F.Faithful] [F.Full] [F.PreservesZeroMorphisms]
    (s : M.Seal N F) {p : Prop} (x : A.Obj)
    (h : Nonempty (N.obj (F.obj x) ≅ F.obj x) ∧ (p → N.arrow (F.obj x) = 0)) :
    Nonempty (M.obj x ≅ x) ∧ (p → M.arrow x = 0) := by
  refine ⟨⟨F.preimageIso (s.iso x ≪≫ h.1.some)⟩, fun hp => ?_⟩
  apply F.map_injective
  rw [F.map_zero, ← cancel_mono (s.iso x).hom, s.marks, h.2 hp, Limits.zero_comp]

omit [RoofLaw] in
private lemma image_iso {A B : Type} [Category A] [Category B] (F : A ⥤ B)
    {x y} {f : x ⟶ y} (_ : IsIso f) : IsIso (F.map f) :=
  inferInstance

/-- Relief laws on tester representations. -/
theorem law : PushLaw where
  avatar := avatar
  core := core
  reply := reply
  mark {ι S D _ M} h C := by
    have := (qff S C).full
    have := (qff S C).faithful
    exact (raw_law h C).reflect (F := look S C) (fun d => (seal_of (M d) C).some)
  undo {ι S} m η u C X := by
    have := (qff S C).full
    have := (qff S C).faithful
    refine finish (seal_of m C).some X (undo m η _ ?_)
    intro t
    change IsIso ((X.comp S.embed).h.map _)
    rw [DGCat.Obj.comp_h_map, embed_map]
    exact image_iso X.h (u t)

end Relief
end OAI.NumberTheory.Langlands.LatticeModifications.Test
