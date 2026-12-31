module

public import OAI.NumberTheory.Langlands.MulFrame
public import OAI.NumberTheory.Langlands.MonoidalStructure
public import OAI.NumberTheory.Langlands.AF.AbelCarries
import OAI.NumberTheory.Langlands.AF.TensorCarries
import Mathlib.Tactic.Choose

/-!
# Lifting through a faithful functor using frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C : Ac} {D : Ac} {E : Ac}

/-- A family of proposed lifts of g along s. Provides some lift of each
object; arrows lift between any two of these lifts. -/
structure LiftFrames (g : AF C E) (s : AF D E) where
  has : ∀ X Y, IsoA (s Y) (g X) → Prop
  exists_has : ∀ X, ∃ Y i, has X Y i
  carries : ∀ ⦃X Y i X' Y' j⦄, has X Y i → has X' Y' j →
    ∀ (f : Mor X X'), ∃ f', s.Carries i j f' (g.map f)

namespace LiftFrames

section

variable {g : AF C E} {s : AF D E} (l : LiftFrames g s) (hs : s.Faithful)

/-- Lift along s. -/
theorem additive (hs : s.Faithful) :
    ∃ h : AF C D, ∃ e : AI (h.seq s) g, ∀ X, l.has X (h X) (e.app X) := by
  choose h i hi using l.exists_has
  choose map hm using fun X Y => l.carries (hi X) (hi Y)
  exact ⟨{
      obj := h
      map := map _ _
      map_aid := fun X =>
        ((hm ..).eq_iff (s.carries_aid _) hs).mp (g.map_aid X)
      map_seq := fun f k =>
        ((hm ..).eq_iff ((hm ..).seq (hm ..)) hs).mp (g.map_seq f k)
      map_add := fun f k =>
        ((hm ..).eq_iff ((hm ..).add (hm ..)) hs).mp (g.map_add f k)
    }, ⟨i, fun f => hm _ _ f⟩, hi⟩


include hs in
/-- For any two proposed lifts, identity lifts to an iso. -/
theorem compare {X Y Y' i j} (hi : l.has X Y i) (hj : l.has X Y' j) :
    ∃ c : IsoA Y Y', s.map c.hom ≫ₐ j.hom = i.hom := by
  obtain ⟨f,hf⟩ := l.carries hi hj (aid X)
  obtain ⟨k,hk⟩ := l.carries hj hi (aid X)
  rw [g.map_aid] at hf hk
  refine ⟨⟨f,k, ?_, ?_⟩, ?_⟩
  · exact ((hf.seq hk).eq_iff (s.carries_aid i) hs).mp (Mor.aid_seq _)
  · exact ((hk.seq hf).eq_iff (s.carries_aid j) hs).mp (Mor.aid_seq _)
  · simpa using hf.comm

end

variable [Tensor C] [Tensor D] [Tensor E]
variable {g : TFun C E} {s : TFun D E} (l : LiftFrames g.toAF s.toAF)

/-- Product compatibility. -/
structure IsMonoidal : Prop where
  unit : l.has _ _ (s.unit.symm.trans g.unit)
  mul : ∀ ⦃X Y i X' Y' j⦄, l.has X Y i → l.has X' Y' j →
    l.has _ _ ((s.mulFrame i j).trans (g.mul X X'))

/-- Lift monoidally along s. -/
theorem tensor (hs : s.toAF.Faithful) (hm : IsMonoidal (g := g) (s := s) l) :
    ∃ h : TFun C D, ∃ e : TI (h.seq s) g, ∀ X, l.has X (h X) (e.app X) := by
  obtain ⟨h,e,he⟩ := l.additive hs
  choose mul hmul using fun X Y => l.compare hs (hm.mul (he X) (he Y)) (he _)

  obtain ⟨unit,hunit⟩ := l.compare hs hm.unit (he _)
  let a := s.semMonoidal
  have cm (X Y) : s.Carries (a.cmul (e.app X) (e.app Y)) (e.app _)
      (mul X Y).hom (g.mul X Y).hom := hmul X Y
  have cu : s.Carries s.unit.symm (e.app _) unit.hom g.unit.hom := hunit
  have cn {X Y} (f : Mor X Y) :
      s.Carries (e.app X) (e.app Y) (h.map f) (g.map f) := e.natural f
  have ci (X) : s.Carries (e.app X) (e.app X) (aid _) (aid _) := s.carries_aid _
  let m : h.Monoidal := {
    mul := mul
    unit := unit
    mul_nat := fun f k => ((((cn f).tensor a (cn k)).seq (cm ..)).eq_iff
      ((cm ..).seq (cn _)) hs).mp (g.mul_nat f k)
    assoc := fun X Y Z =>
      ((((cm X Y).tensor a (ci Z)).seq ((cm ..).seq (cn _))).eq_iff
        ((a.carries_assoc ..).seq (((ci X).tensor a (cm Y Z)).seq (cm ..))) hs).mp
          (g.assoc X Y Z)
    braid := fun X Y => (((cm X Y).seq (cn _)).eq_iff
      ((a.carries_braid ..).seq (cm ..)) hs).mp (g.braid X Y)
    lunit := fun X => (((cu.tensor a (ci X)).seq ((cm ..).seq (cn _))).eq_iff
      (s.monoidal.carries_lunit _) hs).mp (g.lunit X)
    runit := fun X => ((((ci X).tensor a cu).seq ((cm ..).seq (cn _))).eq_iff
      (s.monoidal.carries_runit _) hs).mp (g.runit X)
  }
  refine ⟨m.promote, { toAI := e, mul := ?_, unit := ?_ }, he⟩
  · intro X Y
    change ((s.mul ..).hom ≫ₐ s.map (mul X Y).hom) ≫ₐ _ = _
    rw [Mor.seq_assoc, hmul, IsoA.trans_hom, STFun.mulFrame_hom,
      Mor.seq_assoc, IsoA.hom_inv_seq]
  · change (s.unit.hom ≫ₐ s.map unit.hom) ≫ₐ _ = _
    rw [Mor.seq_assoc, hunit, IsoA.trans_hom, IsoA.symm_hom, IsoA.hom_inv_seq]

end LiftFrames
end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.TI

open scoped Ac

variable {B : Ac} {C : Ac} {D : Ac} {E : Ac}
  [Tensor B] [Tensor C] [Tensor D] [Tensor E] {s : TFun D E}

/-- Lift an isomorphism through a faithful functor. -/
theorem lift_faithful {f g : TFun C D} (e : TI (f.seq s) (g.seq s))
    (hs : s.toAF.Faithful)
    (he : ∀ X, ∃ p : IsoA (f X) (g X), s.map p.hom = (e.app X).hom) :
    ∃ t : TI f g, t.post s = e := by
  choose p hp using he
  refine ⟨{ app := p, natural := ?_, mul := ?_, unit := ?_ }, ext hp⟩
  · intro X Y k
    apply hs
    rw [s.map_seq, s.map_seq, hp, hp]
    exact e.natural k
  · intro X Y
    apply hs
    rw [s.map_seq, s.map_seq, hp]
    suffices (s.mul _ _).hom ≫ₐ s.map (f.mul X Y).hom ≫ₐ (e.app _).hom =
      (s.mul _ _).hom ≫ₐ s.map ((p X).hom ⊗ₐ (p Y).hom) ≫ₐ s.map (g.mul X Y).hom
      from (s.mul ..).hom_isIso.cancel_left.mp this
    rw [← Mor.seq_assoc, ← Mor.seq_assoc _ (s.map (_ ⊗ₐ _)), ← s.mul_nat, hp, hp,
      Mor.seq_assoc (_ ⊗ₐ _)]
    exact e.mul _ _
  · apply hs
    rw [s.map_seq, hp]
    apply s.unit.hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc]
    exact e.unit


variable {k : TFun B D} {i : TFun B C} {g : TFun C E} (q : TI (k.seq s) (i.seq g))

private def preLeft {h : TFun C D} (i : TFun B C) (e : TI (h.seq s) g) :
    TI ((i.seq h).seq s) (i.seq g) where
  toAI := (e.pre i).toAI
  mul X Y := by
    simpa only [TFun.seq_toSTFun, STFun.seq_mul, IsoA.trans_hom,
      AF.iso_hom, AF.map_seq, Mor.seq_assoc] using! (e.pre i).mul X Y
  unit := by
    simpa only [TFun.seq_unit, IsoA.trans_hom, AF.iso_hom, AF.map_seq,
      Mor.seq_assoc] using! (e.pre i).unit

private theorem via {W X Y Z} {a : IsoA (k W) Y} {b : IsoA (s Y) Z}
    {c : IsoA (i W) X} {d : IsoA (g X) Z} (h : q.Frames a b c d) :
    q.Frames a (b.trans d.symm) c (.refl _) := by
  apply IsoA.ext
  simpa only [AF.seqFrame, IsoA.trans_hom, Mor.seq_assoc, IsoA.symm_hom, IsoA.hom_inv,
    IsoA.refl_hom, Mor.seq_aid]
    using! congrArg (fun e => e.hom ≫ₐ d.inv) h


/-- Lift in a square (i essentially surjective, s faithful), provided
all arrows between i-images lift under s. -/
theorem lift_square (hi : i.toAF.EssSurj) (hs : s.toAF.Faithful)
    (hf : ∀ {W W'} (f : Mor (i W) (i W')), ∃ p,
      s.Carries (q.app W) (q.app W') p (g.map f)) :
    ∃ h : TFun C D, ∃ e : TI (h.seq s) g, ∃ t : TI k (i.seq h),
      ∀ W, s.map (t.app W).hom ≫ₐ (e.app (i W)).hom = (q.app W).hom := by
  let l : g.LiftFrames s.toAF := {
    has := fun X Y b => ∃ (W : B) (a : IsoA (k W) Y) (c : IsoA (i W) X), q.Frames a b c (.refl _)
    exists_has := by
      intro X
      obtain ⟨W,⟨c⟩⟩ := hi X
      refine ⟨_, (q.app W).trans (g.iso c), W, .refl _, c, IsoA.ext ?_⟩
      simp [AF.seqFrame]
    carries := by
      rintro X Y b X' Y' b' ⟨W,a,c,h⟩ ⟨W',a',c',h'⟩ f
      have h1 : s.Carries (q.app W) b a.hom (g.map c.hom) := by
        simpa [AF.Carries, AF.seqFrame] using! (congrArg IsoA.hom h)
      have h2 : s.Carries (q.app W') b' a'.hom (g.map c'.hom) := by
        simpa [AF.Carries, AF.seqFrame] using! (congrArg IsoA.hom h')
      have h3 : s.Carries b (q.app W) a.inv (g.map c.inv) :=
        AF.Carries.inv (e' := g.iso c) h1
      obtain ⟨p,hp⟩ := hf (c.hom ≫ₐ f ≫ₐ c'.inv)
      have h4 := h3.seq (hp.seq h2)
      simp only [← g.map_seq, Mor.seq_assoc, IsoA.inv_hom, IsoA.inv_hom_seq, Mor.seq_aid] at h4
      exact ⟨_,h4⟩
  }
  have hm : l.IsMonoidal := by
    constructor
    · exact ⟨_,_,_,via q (frames_unit q)⟩
    · rintro _ _ _ _ _ _ ⟨_,_,_,h⟩ ⟨_,_,_,h'⟩
      have h := h.tensor h'
      rw [g.mulFrame_refl] at h
      exact ⟨_,_,_,via q h⟩
  obtain ⟨h,e,he⟩ := l.tensor hs hm
  let r := q.trans (preLeft i e).symm
  have hr (W) : ∃ p : IsoA (k W) (h (i W)), s.map p.hom = (r.app W).hom := by
    have hq : l.has (i W) _ (q.app W) :=
      ⟨W,.refl _,.refl _,IsoA.ext (by simp [AF.seqFrame])⟩
    obtain ⟨p,hp⟩ := l.compare hs hq (he (i W))
    exact ⟨p,(e.app _).seq_hom_eq_iff.mp hp⟩
  obtain ⟨t,ht⟩ := r.lift_faithful hs hr
  exact ⟨h,e,t,fun W => (e.app _).seq_hom_eq_iff.mpr (congrArg (fun u => (u.app W).hom) ht)⟩

end OAI.NumberTheory.Langlands.TI
