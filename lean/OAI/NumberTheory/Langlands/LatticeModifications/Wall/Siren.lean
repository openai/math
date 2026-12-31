module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Spell

public import OAI.NumberTheory.Langlands.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge.Seal
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FogLamp

/-!
# Detection on the single-slot branch
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q q' q'' : Eon}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

variable {A B : R.Alg} [PerfectRing A R.p] [PerfectRing B R.p]

structure Named (h : q.Valid S a) (i : R.I) (b : Badge S A) (d : h.piece i A) : Prop where
  low : b.low q.l = d.1.2
  slot : (b.slip q.t q.m).1 i = d.1.1.1.1

namespace Named
variable {h i} {b : Badge S A} {d : h.piece i A}
lemma pole (hd : h.Named i b d) : b.pole.1 i = (d.1.1.1.2).1 := by
  rw [← b.result_slip (t := q.t) (m := q.m)]
  exact (congrArg (uBranch.result ..).app hd.slot).trans d.1.1.2

lemma unique (hd : h.Named i b d) {d' : h.piece i A} (hd' : h.Named i b d') : d = d' :=
  Subtype.ext (Prod.ext (Subtype.ext (Prod.ext (hd.slot.symm.trans hd'.slot)
    (Subtype.ext (hd.pole.symm.trans hd'.pole)))) (hd.low.symm.trans hd'.low))

lemma lower {d : h'.piece i A} (hd : h'.Named i b d) :
    h.Named i b ((h.lower h' e i).app d) where
  low := by
    convert congrArg (S.forget (l_le e)).app hd.low using 1
    exact (Shape.forget_forget _ _ _).symm
    rfl
  slot := by
    rw [← b.lower_slip (t_le e) (m_le e)]
    exact congrArg (uBranch.lower _ _ _ _ (t_le e) (m_le e)).app hd.slot

lemma map (hd : h.Named i b d) (φ : A ⟶ B) :
    h.Named i (b.map φ) ((h.piece i).map φ d) where
  low := by
    convert congrArg ((S.atlas _).map φ) hd.low using 1
    simp [Badge.low]
    rfl
  slot := by
    rw [b.map_slip]
    exact congrArg ((uBranch _ _ _ _ _ _).map φ) hd.slot

end Named

end Eon.Valid

namespace Shape
variable {R : Roster}

class SirenLaw (S : Shape R) : Prop where
  named [Subsingleton R.I] {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I) :
    ∃ D : Detect (h.ppAct i) (R.keystone q.t),
      ∀ {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) d, D.rel b d ↔ h.Named i b d

end Shape

def Eon.Valid.detector {R : Roster} {S : Shape R} [S.SirenLaw] [Subsingleton R.I]
    {a : ℕ} {q : Eon} (h : q.Valid S a) (i : R.I) :
    Detect (h.ppAct i) (R.keystone q.t) where
  rel := h.Named i
  over _ _ hd := hd.low
  act b d hd g e :=
    let w := Shape.SirenLaw.named h i
    (w.choose_spec ..).mp (w.choose.act b d ((w.choose_spec ..).mpr hd) g e)
  map φ _ _ hd := hd.map φ

  lift x d hd := by
    obtain ⟨D,k⟩ := Shape.SirenLaw.named h i
    obtain ⟨B,hB,φ,p,s,b,kb,eb⟩ := D.lift x d hd
    exact ⟨B,hB,φ,p,s,b,(k ..).mp kb,eb⟩
  change t b d d' j w w' := by
    obtain ⟨D,k⟩ := Shape.SirenLaw.named h i
    exact D.change t b d d' j ((k ..).mpr w) ((k ..).mpr w')


namespace Eon.Valid
variable {R : Roster} {S : Shape R} {a : ℕ} {q q' q'' : Eon}
variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

variable [Subsingleton R.I]

lemma named_spell {A : R.Alg} [PerfectRing A R.p] (b : Badge S A) (d : h.sign A) :
    h.Named i b ((h.spell i).app d) ↔ b.Seals d := by
  refine ⟨fun w => ⟨w.low, Prod.ext (funext fun j => ?_) ?_⟩, fun w =>
    ⟨w.low, congrFun (congrArg Prod.fst w.slip) i⟩⟩
  · obtain rfl := Subsingleton.elim i j; exact w.slot
  · have e := b.front_slip (t := q.t) h.fits
    rw [w.low] at e
    exact (congrArg Prod.snd (e.trans d.property.symm) :)

variable {h i} in
lemma Named.keystone [S.EchoLaw] {A : R.Alg} [PerfectRing A R.p] [Nontrivial A]
    {b : Badge S A} {d : h.piece i A} (hd : h.Named i b d) {j : R.JAll}
    (hj : j ∈ R.keystone q.t) :
    h.Named i (j • b) d := by
  obtain ⟨d,rfl⟩ := h.spell_surj i d
  rw [named_spell] at hd ⊢
  exact (S.exchange h.fits h.sign_safe b d hd j).mpr hj

variable [S.EchoLaw] [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E]

private def mkDetect : Detect (h.ppAct i) (R.keystone q.t) where
  rel := h.Named i
  over _ _ hd := hd.low
  map φ _ _ hd := hd.map φ
  act b d hd g k := by
    obtain ⟨d,rfl⟩ := h.spell_surj i d
    have r := (h.named_spell i b d).mp hd
    exact (h.named_spell i _ _).mpr (r.act h.sign_safe g k)
  lift x d e := by
    obtain ⟨d,rfl⟩ := h.spell_surj i d
    obtain ⟨B,hB,φ,hp,hs,b,k,t⟩ := S.cover_lease h.fits h.sign_safe x d e
    exact ⟨B,hB,φ,hp,hs,b,(h.named_spell i _ _).mpr k,t⟩

  change k b d d' j hd hd' := by
    obtain ⟨d,rfl⟩ := h.spell_surj i d
    obtain ⟨d',rfl⟩ := h.spell_surj i d'
    exact (h.spell_inj i).eq_iff.trans ((S.fogLamp h.fits h.sign_safe).change k b d d' j
      ((h.named_spell i _ _).mp hd) ((h.named_spell i _ _).mp hd'))

end Eon.Valid

lemma Shape.sirenLaw {R : Roster} (S : Shape R)
    [S.EchoLaw] [MarkerAPI R.p R.k R.n R.E] [LocalMarkerAPI R.p R.k R.n R.E] :
    S.SirenLaw where
  named h i := ⟨Eon.Valid.mkDetect h i, fun _ _ => Iff.rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
