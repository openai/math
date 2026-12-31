module

public import OAI.NumberTheory.Langlands.Performance
public import OAI.NumberTheory.Langlands.VerdierDef

/-!
# Comparing performed actions

`Join`: an `AF.Link` whose comparison isomorphism is enhanced.
`Meeting`: a bridge whose links are enhanced; used internally to
assemble actions. Client conclusions generally need only an ordinary
`ActionA.ModData` or `ActionA.Move`.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
open _root_.CategoryTheory
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

namespace OverAF

variable {C D : DGCat.{0}} [Stable C] [Stable D]
variable {f f' : AF C.triCat.ac D.triCat.ac}
variable {F : OverAF f} {F' : OverAF f'}
lemma seq_pre (F : OverAF f) {E : DGCat.{0}} [Stable E] {g : AF D.triCat.ac E.triCat.ac}
    (G : OverAF g) : (F.seq G).enh = (F.enh.pre E).h.obj G.enh :=
  (seq_enh ..).trans (show G.enh.comp F.enh = (F.enh.pre E).h.obj G.enh from rfl)

lemma promoted.pull {E : DGCat.{0}} [Stable E] {g g' : AF D.triCat.ac E.triCat.ac}
    {G : OverAF g} {G' : OverAF g'}
    (surj : Function.Surjective ((F.enh.pre E).h.map (X := G.enh) (Y := G'.enh)))
    {t} (h : (F.seq G).promoted (F.seq G') t) :
    ∃ u, G.promoted G' u ∧ u.pre f = t := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨x,e⟩ := surj (Aligned.adjust a (seq_pre ..) (seq_pre ..))
  have ax := (Aligned.of_eq e).trans (Aligned.adj ..)
  refine ⟨_, G.promoted_under _ x, AT.ext fun X => ?_⟩
  change (G.under G' x).app (f X) = _
  -- Show transformed vertex equations aligned, then adjust vertex endpoints cheaply.
  have v := (Aligned.of_eq (atV_pre F.enh x X).symm).trans (ax.vertex X)
  exact @Aligned.eq E.Obj _ (g (f X)) (g' (f X)) _ _ v

end OverAF

variable {C C' D D' : DGCat.{0}} [Stable C] [Stable C'] [Stable D] [Stable D']
variable {i : AF C.triCat.ac D.triCat.ac} {j : AF C'.triCat.ac D'.triCat.ac}
  {f f' : AF C.triCat.ac C'.triCat.ac} {g g' : AF D.triCat.ac D'.triCat.ac}

structure Join (I : OverAF i) (J : OverAF j) (F : OverAF f) (G : OverAF g) where
  link : i.Link j f g
  prom : (I.seq G).promoted (F.seq J) link.cmp.hom

namespace Join

variable {I : OverAF i} {J : OverAF j} {F : OverAF f} {F' : OverAF f'}
  {G : OverAF g} {G' : OverAF g'}

open OverAF

lemma nonempty (e : Nonempty (G.enh.comp I.enh ≅ J.enh.comp F.enh)) :
    Nonempty (Join I J F G) := by
  obtain ⟨a⟩ : Nonempty ((I.seq G).enh ≅ (F.seq J).enh) := by rw [seq_enh,seq_enh]; exact e
  exact ⟨⟨⟨(I.seq G).underIso _ a⟩,(I.seq G).promoted_underIso _ a⟩⟩

def id (I : OverAF i) : Join I I (.id _) (.id _) :=
  ⟨.id _, by rw [id_seq,seq_id]; exact I.promoted_id⟩

def seq {X Y : DGCat.{0}} [Stable X] [Stable Y]
    {u : AF C'.triCat.ac X.triCat.ac} {v : AF D'.triCat.ac Y.triCat.ac} {k : AF X.triCat.ac Y.triCat.ac}
    {x : OverAF u} {y : OverAF v} {K : OverAF k}
    (p : Join I J F G) (q : Join J K x y) : Join I K (F.seq x) (G.seq y) :=
  ⟨p.link.seq q.link, by
    have h := p.prom.post y
    rw [OverAF.seq_assoc, OverAF.seq_assoc] at h
    rw [OverAF.seq_assoc]
    exact h.seq (q.prom.pre F)⟩

variable (p : Join I J F G) (q : Join I J F' G')

def draw (a : AT f f') : AT (i.seq g) (i.seq g') :=
  p.link.cmp.hom.seq ((a.post j).seq q.link.cmp.inv)

def give (b : AT g g') : AT (f.seq j) (f'.seq j) :=
  p.link.cmp.inv.seq ((b.pre i).seq q.link.cmp.hom)

lemma draw_promoted {a} (ha : F.promoted F' a) :
    (I.seq G).promoted (I.seq G') (p.draw q a) :=
  p.prom.seq ((ha.post J).seq q.prom.inv)

lemma give_promoted {b} (hb : G.promoted G' b) :
    (F.seq J).promoted (F'.seq J) (p.give q b) :=
  p.prom.inv.seq ((hb.pre I).seq q.prom)

lemma rel_draw {a b} (h : b.pre i = p.draw q a) :
    p.link.Rel q.link a b := by
  intro X
  simp [← AT.pre_app i b X, h, draw]

lemma rel_give {a b} (h : a.post j = p.give q b) :
    p.link.Rel q.link a b := by
  intro X
  simp [← AT.post_app a j X, h, give]

end Join

variable {A : Ac.{0}} [Tensor A]

/-- A promoted bridge between performances. -/
structure Meeting (s : Performance C A) (t : Performance D A) (I : OverAF i)
    extends Orch.Bridge s.data t.data i where
  prom (a) : (I.seq (t.perform.obj a)).promoted ((s.perform.obj a).seq I)
    (square a).cmp.hom

def Meeting.modData {s : Performance C A} {t : Performance D A}
    {I : OverAF i} (m : Meeting s t I) :
    s.action.ModData t.action i := m.toBridge.modData s.sound t.sound

def Meeting.join {s : Performance C A} {t : Performance D A}
    {I : OverAF i} (m : Meeting s t I) (a) :
    Join I I (s.perform.obj a) (t.perform.obj a) :=
  ⟨m.square a,m.prom a⟩

end OAI.NumberTheory.Langlands.DG

namespace OAI.NumberTheory.Langlands

open scoped Ac

lemma AF.Link.Rel.isIso_cmp {C C' D D' : Ac}
    {i : AF C D} {j : AF C' D'} {f f' : AF C C'} {g g' : AF D D'}
    {p : i.Link j f g} {q : i.Link j f' g'}
    {a b} (h : p.Rel q a b) (X) :
    (b.app (i X)).IsIso ↔ (j.map (a.app X)).IsIso := by
  have hp := (p.cmp.app X).hom_isIso
  have hq := (q.cmp.app X).hom_isIso
  constructor
  · intro h'
    exact Mor.IsIso.of_seq_right (by rw [← h]; exact h'.seq hq) hp
  · intro h'
    exact Mor.IsIso.of_seq_left (by rw [h]; exact hp.seq h') hq

lemma AT.iso_at_of_iso {C D : Ac} {f g : AF C D} (a : AT f g) {X Y} (e : IsoA X Y)
    (h : (a.app X).IsIso) : (a.app Y).IsIso := by
  refine Mor.IsIso.of_seq_right ?_ (f.map_isIso e.hom_isIso)
  rw [a.natural]
  exact h.seq (g.map_isIso e.hom_isIso)

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.DG.IsVerdier

open _root_.CategoryTheory
open scoped Ac
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {C D : DGCat.{0}} [Stable C] [Stable D]
  {neg : C.Obj → Prop}
  {i : AF C.triCat.ac D.triCat.ac} {I : OverAF i}
  (v : IsVerdier neg I.enh)
include v

theorem onto (Y : D.triCat.ac) : ∃ X, Nonempty (IsoA (i X) Y) := by
  let := v.essSurj
  let e := I.enh.h.objObjPreimageIso Y
  exact ⟨_, ⟨acIso e⟩⟩

section

variable {f f' : AF C.triCat.ac C.triCat.ac} {g g' : AF D.triCat.ac D.triCat.ac}
  {F : OverAF f} {F' : OverAF f'} {G : OverAF g} {G' : OverAF g'}
  (p : Join I I F G) (q : Join I I F' G')

theorem lift_at {a} (ha : F.promoted F' a) :
    ∃ b, G.promoted G' b ∧ p.link.Rel q.link a b := by
  let := v.full D
  obtain ⟨b,h,e⟩ := (p.draw_promoted q ha).pull (Functor.map_surjective _)
  exact ⟨_, h, p.rel_draw q e⟩

theorem lift_ai {a : AI f f'} (ha : F.promoted F' a.hom) :
    ∃ b : AI g g', G.promoted G' b.hom ∧ p.link.Rel q.link a.hom b.hom := by
  obtain ⟨b,h,r⟩ := v.lift_at p q ha
  refine ⟨b.iso ?_, h, r⟩
  intro Y
  obtain ⟨X,⟨e⟩⟩ := v.onto Y
  exact b.iso_at_of_iso e ((r.isIso_cmp X).mpr (i.map_isIso (a.app X).hom_isIso))

end

variable {A : Ac.{0}} [Tensor A]

theorem descend (s : Performance C A)
    (h : ∀ a (X : C.triCat.ac), neg X → neg (s.data.obj a X)) :
    ∃ t, Nonempty (Meeting s t I) := by
  have step (a) : ∃ (g : AF D.triCat.ac D.triCat.ac) (G : OverAF g),
      Nonempty (Join I I (s.perform.obj a) G) := by
    obtain ⟨F,p⟩ := v.desc (I.enh.comp (s.perform.obj a).enh)
      (fun X hX => v.isZero_iff.mpr (h a _ hX))
    exact ⟨_, .basic F, Join.nonempty (by rw [OverAF.basic_enh]; exact p)⟩
  choose g G n using step
  let p := fun a => (n a).some
  choose map prom rel using fun a b u => v.lift_at (p a) (p b) (s.perform.arrow u)
  choose assoc promA relA using
    fun a b => v.lift_ai ((p a).seq (p b)) (p _) (s.perform.assoc a b)
  obtain ⟨unit,promU,relU⟩ := v.lift_ai (p _) (.id _) s.perform.unit
  let T : Orch D.triCat.ac A := ⟨g, fun {_ _} => map _ _, assoc, unit⟩
  let t : Perform T := ⟨G, fun {_ _} => prom _ _, promA, promU⟩
  let b : Orch.Bridge s.data T i :=
    ⟨⟨fun a => (p a).link, fun {_ _} => rel _ _⟩, relA, relU⟩
  have sound : T.Sound := by
    intro Y
    obtain ⟨X,⟨e⟩⟩ := v.onto Y
    exact (b.carry (s.sound X)).iso e
  exact ⟨⟨T,t,sound⟩,⟨⟨b, fun a => (p a).prom⟩⟩⟩

end OAI.NumberTheory.Langlands.DG.IsVerdier
