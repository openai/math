module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.DiamondSq
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Glint

/-! Ratio track in smaller category. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open Rees
variable {V : Type} {E : V → V → Type} {C D : Ac.{0}}

variable [Abel C] [Abel D]

structure Display (F : AF C D) (X : Track E D) where
  ratio : Track E C
  q (v : V) : Sq (X.obj v) (F (ratio.obj v))
  natural {v w} (e : E v w) :
    (q v).Square (q w) (X.map e) (F.map (ratio.map e))

variable {F : AF C D} {X Y : Track E D}

namespace Display

abbrev hi (x : Display F X) (v) := (x.q v).hi
abbrev lo (x : Display F X) (v) := (x.q v).lo

def Frames (x : Display F X) (y : Display F Y) (u : X.Hom Y) (f : x.ratio.Hom y.ratio) :=
  ∀ v, (x.q v).Square (y.q v) (u.app v) (F.map (f.app v))

variable (full : F.Full) (faith : F.Faithful)
include full

omit [Abel C] in
lemma lift_sq {A B : D} {a b : C} {p : Sq A (F a)} {q : Sq B (F b)}
    {u} (h : p.Carries q u) : ∃ f, p.Square q u (F.map f) := by
  obtain ⟨f,hf⟩ := full h.map
  exact ⟨f,hf.symm ▸ h.square⟩

include faith

variable {x : Display F X} {y : Display F Y}

omit [Abel C] in
lemma exists_hom {u : X.Hom Y}
    (high : ∀ v, (u.app v).push (x.hi v) ≤ y.hi v)
    (low : ∀ v, (u.app v).push (x.lo v) ≤ y.lo v) :
    ∃ f, x.Frames y u f := by
  have h (v : V) : (x.q v).Carries (y.q v) (u.app v) := ⟨low v,high v⟩
  choose f s using fun v => lift_sq full (h v)
  refine ⟨⟨f,fun e => faith ?_⟩,s⟩
  rw [AF.map_seq, AF.map_seq]
  refine ((x.natural e).seq (s _)).unique ?_
  rw [u.natural]
  exact (s _).seq (y.natural e)

omit [Abel C] in
lemma exists_inc {y : Display F X}
    (high : ∀ v, x.hi v ≤ y.hi v)
    (low : ∀ v, x.lo v ≤ y.lo v) :
    ∃ f, x.Frames y (identity X) f :=
  exists_hom full faith (by simpa [identity]) (by simpa [identity])

lemma exists_iso {u : X.Hom Y}
    (high : ∀ v, (u.app v).push (x.hi v) ⊔ y.lo v = y.hi v)
    (low : ∀ v, (u.app v).pull (y.lo v) ⊓ x.hi v = x.lo v) :
    ∃ f : x.ratio.Iso y.ratio, x.Frames y u f.hom := by
  have h v := le_sup_left.trans (high v).le
  have l v := Mor.push_le_iff.mpr ((low v).ge.trans inf_le_left)
  obtain ⟨f,s⟩ := exists_hom full faith h l
  refine ⟨TrackIsoOf f (fun v => faith.of_map_isIso ?_),s⟩
  rw [Mor.isIso_iff, (s v).monic_iff, (s v).epic_iff]
  exact ⟨low v, high v⟩

lemma congr {y : Display F X}
    (high : ∀ v, x.hi v = y.hi v)
    (low : ∀ v, x.lo v = y.lo v) : Nonempty (x.ratio.Iso y.ratio) := by
  have h v : ((identity X).app v).push (x.hi v) ⊔ y.lo v = y.hi v := by
    simpa [identity, high v] using (sup_eq_left.mpr (y.q v).lo_le_hi)
  have l v : ((identity X).app v).pull (y.lo v) ⊓ x.hi v = x.lo v := by
    simpa [identity, ← low v] using (inf_eq_left.mpr (x.q v).lo_le_hi)
  exact ⟨(exists_iso full faith h l).choose⟩

lemma glint {r s t : Display F X}
    (hh : ∀ v, x.hi v = r.hi v ⊓ s.hi v)
    (hl : ∀ v, x.lo v = r.lo v ⊓ s.lo v)
    (gh : ∀ v, t.hi v = r.hi v ⊔ s.hi v)
    (gl : ∀ v, t.lo v = r.lo v ⊔ s.lo v) :
    Glint r.ratio x.ratio s.ratio t.ratio := by
  obtain ⟨a,ha⟩ := exists_inc full faith
    (fun v => (hh v).le.trans inf_le_left) (fun v => (hl v).le.trans inf_le_left)
  obtain ⟨b,hb⟩ := exists_inc full faith
    (fun v => (hh v).le.trans inf_le_right) (fun v => (hl v).le.trans inf_le_right)
  obtain ⟨c,hc⟩ := exists_inc full faith
    (fun v => le_sup_left.trans (gh v).ge) (fun v => le_sup_left.trans (gl v).ge)
  obtain ⟨d,hd⟩ := exists_inc full faith
    (fun v => le_sup_right.trans (gh v).ge) (fun v => le_sup_right.trans (gl v).ge)
  refine ⟨a,b,c,d,fun v => Diamond.of_map faith ?_⟩
  exact diamond_sq (ha v) (hb v) (hc v) (hd v) (hh v) (hl v) (gh v) (gl v)

omit faith [Abel C] in
lemma mk_of (H L : ∀ v, Sb (X.obj v))
    (h : ∀ v, ∃ (a : C) (q : Sq (X.obj v) (F a)), q.hi = H v ∧ q.lo = L v)
    (high : ∀ {v w} (e : E v w), (X.map e).push (H v) ≤ H w)
    (low : ∀ {v w} (e : E v w), (X.map e).push (L v) ≤ L w) :
    ∃ x : Display F X, x.hi = H ∧ x.lo = L := by
  choose a q hi lo using h
  have p {v w} (e : E v w) : (q v).Carries (q w) (X.map e) := by
    constructor
    · rw [lo,lo]
      exact low e
    · rw [hi,hi]
      exact high e
  exact ⟨⟨⟨a,fun e => (lift_sq full (p e)).choose⟩,q,fun e => (lift_sq full (p e)).choose_spec⟩,
    funext hi, funext lo⟩

end Display
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
