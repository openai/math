module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Renovate
import OAI.NumberTheory.Langlands.Ctx.Coherence

/-!
# Shape-coherent shifts
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {X : C}
open Ctx.Iso

namespace Home

variable {s : Sheet S X} {u v r t : Shape}
variable (a : Home s u) (b : Home s v) (c : Home s r)

lemma Shift.refl : a.Shift a (.refl _) (Equiv.refl _) :=
  ⟨.refl _, Renovate.refl _, fun _ => rfl⟩

lemma Shift.assoc :
    ((a.pair b).pair c).Shift (a.pair (b.pair c)) (tAssoc ..) (Equiv.sumAssoc ..) :=
  ⟨_,Renovate.assoc .., by rintro ((i|i)|i) <;> rfl⟩

lemma Shift.braid :
    (a.pair b).Shift (b.pair a) (tBraid ..) (Equiv.sumComm ..) :=
  ⟨_, Renovate.braid .., by rintro (i|i) <;> rfl⟩

lemma Shift.left :
    ((nil s).pair a).Shift a (tLUnit _) (Equiv.emptySum Empty _) :=
  ⟨_, Renovate.leftUnit _, by rintro (i|i); exact Empty.elim i; rfl⟩

lemma Shift.right :
    (a.pair (nil s)).Shift a (tRUnit _) (Equiv.sumEmpty _ Empty) :=
  ⟨_, Renovate.rightUnit _, by rintro (i|i); rfl; exact Empty.elim i⟩

lemma key_left (i) :
    (a.pair b).key (Sum.inl i) = (Sum.inl (a.key i).1, (a.key i).2) := rfl
lemma key_right (i) :
    (a.pair b).key (Sum.inr i) = (Sum.inr (b.key i).1, (b.key i).2) := rfl

variable {a b c} {x : IsoA (u.pow X) (v.pow X)} {p : u.pos ≃ v.pos}

lemma Shift.trans (h : a.Shift b x p) {y q} (k : b.Shift c y q) :
    a.Shift c (x.trans y) (p.trans q) := by
  obtain ⟨e,he,s⟩ := h
  obtain ⟨f,hf,u⟩ := k
  refine ⟨_, he.trans hf, fun i => ?_⟩
  change c.key (f (e i)) = _
  rw [u,s]; rfl

lemma Shift.symm (h : a.Shift b x p) :
    b.Shift a x.symm p.symm := by
  obtain ⟨e,he,k⟩ := h
  refine ⟨_, he.symm, ?_⟩
  intro j
  obtain ⟨i,rfl⟩ := e.equiv.surjective j
  change a.key (e.equiv.symm _) = _
  rw [k, Equiv.symm_apply_apply,p.symm_apply_apply]

lemma Shift.pair (h : a.Shift b x p) {d : Home s t} {y q} (k : c.Shift d y q) :
    (a.pair c).Shift (b.pair d) (x.tensor y) (Equiv.sumCongr p q) := by
  obtain ⟨e,he,l⟩ := h
  obtain ⟨f,hf,m⟩ := k
  refine ⟨_, he.pair hf, ?_⟩
  rintro (i|i)
  · change (b.pair d).key (Sum.inl (e i)) = _
    rw [key_left,key_left,l]; rfl
  · change (b.pair d).key (Sum.inr (f i)) = _
    rw [key_right,key_right,m]; rfl

lemma stdShift (s : Sheet S X) {i j : Ctx Unit} (e : i.Iso j) :
    (standard s i.shape).Shift (standard s j.shape) (e.coh (fun _ => X)) e.equiv := by
  induction e using Ctx.Iso.induction with
  | refl => rw [coh_refl]; exact Shift.refl _
  | trans _ _ a b => rw [coh_trans]; exact a.trans b
  | symm _ a => rw [coh_symm]; exact a.symm
  | pair _ _ a b => rw [coh_pair]; exact a.pair b
  | assoc i j k =>
    rw [coh_assoc]
    exact Shift.assoc (standard s i.shape) (standard s j.shape) (standard s k.shape)
  | braid i j =>
    rw [coh_braid]
    exact Shift.braid (standard s i.shape) (standard s j.shape)
  | lunit i =>
    rw [coh_lunit]
    exact Shift.left (standard s i.shape)
  | runit i =>
    rw [coh_runit]
    exact Shift.right (standard s i.shape)

end Home

variable (s : Sheet S X) {w v : Tree} (p : w.pos ≃ v.pos)

def keysRoute : (s.word w).slot ≃ (s.word v).slot :=
  (keys s w).trans ((Equiv.prodCongr p (Equiv.refl _)).trans (keys s v).symm)

lemma route_keys (i) :
    keys s v (keysRoute s p i) = (p (keys s w i).1,(keys s w i).2) :=
  (keys s v).apply_symm_apply _

lemma word_renovate :
    ∃ e, Renovate (s.word w) (s.word v) (Tree.reindex p X) e ∧ e.equiv = keysRoute s p := by
  have h : (Home.standard s w.shape).Shift (Home.standard s v.shape) (Tree.reindex p X) p :=
    Home.stdShift s (Tree.ctxIso p)
  rw [home_word,home_word] at h
  obtain ⟨e,he,k⟩ := h
  exact ⟨e,he,Equiv.ext fun i =>
    (keys s v).injective ((k i).trans (route_keys s p i).symm)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
