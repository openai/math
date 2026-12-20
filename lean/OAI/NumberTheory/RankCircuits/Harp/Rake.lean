/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Bid

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Archive

open Square NSA Growth Igneous Arena Harp Harp.Pattern Harp.Arc ScaleSeq
set_option synthInstance.maxSize 4096
variable (z : Archive) [z.Ukulele]
variable {A : NSA.Obj.{0}}
  {X Y : z.Z.Pt}

open IPred
open scoped Classical

@[internal] def queue {E : EC.Env} (a : Book E A) (t : A ⟶ᵢ ℕˢ) (s : IPred A) :
    Book E (Listeners A) :=
  UnionObj.elim (oneBook 1) (opack fun i => if i ∈ s then frac (a i) (t i) else 1)

omit [z.Ukulele] in
lemma queue_right (a : Book z.E A) (t) (s) (i) :
    queue a t s (UnionObj.right i) = if i ∈ s then frac (a i) (t i) else 1 := by
  rw [queue,UnionObj.elim_right]; standardize; rfl

omit [z.Ukulele] in
lemma queue_left (a : Book z.E A) (t) (s) (i) :
    queue a t s (UnionObj.left i) = 1 := by
  rw [queue,UnionObj.elim_left,oneBook_apply]

variable [topS.Small A] {a : Book z.E A} {t : A ⟶ᵢ ℕˢ}

def rake (X : z.Z.Pt) (a : Book z.E A) (t : A ⟶ᵢ ℕˢ) (s : IPred A) :=
  z.burst X (queue a t s)

@[legal] lemma legal_rake : Legal (z.rake (A:=A)) := by unfold rake; legal

lemma le_rake (s) : X ≤ z.rake X a t s := z.le_burst

lemma rake_full :
    z.rake X a t fullP = z.burst X (rolled a t) := by
  unfold rake; congr 1; apply arr_ext; intro j
  rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [z.queue_left,Arc.first]
  · simp [z.queue_right]

lemma rake_le (s) :
    z.rake X a t s ≤ Y ↔ X ≤ Y ∧ ∀ i ∈ s, z.spit X (frac (a i) (t i)) ≤ Y := by
  rw [rake,burst_le]
  have one : z.spit X 1 = X := by rw [z.spit_vivid .one]; simp
  refine ⟨fun h => ⟨z.le_spit.trans (h (Classical.ofNonempty)), fun i hi => ?_⟩, ?_⟩
  · simpa [z.queue_right,hi] using h (UnionObj.right i)
  · rintro ⟨l,r⟩ j
    rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
    · rwa [z.queue_left, one]
    rw [z.queue_right]; split
    · exact r i ‹_›
    · rwa [one]

lemma rake_empty : z.rake X a t emptyP = X := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le]; simp

lemma rake_plus (s i) :
    z.rake X a t (plus i s) = z.rake X a t s ⊔ z.spit X (frac (a i) (t i)) := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le,sup_le_iff,rake_le]
  simp only [mem_plus, or_imp, forall_and, forall_eq]; tauto

lemma rake_congr {t' : A ⟶ᵢ ℕˢ} {s} (h : ∀ i ∈ s, t i = t' i) :
    z.rake X a t s = z.rake X a t' s := by
  apply eq_of_forall_ge_iff; intro Y; rw [rake_le,rake_le]
  apply and_congr_right; intro
  exact forall_congr' (fun i => imp_congr_right (fun hi => by rw [h i hi]))

lemma rake_mono (s) : z.rake X a t s ≤ z.rake X a t fullP :=
  (z.rake_le s).mpr ⟨z.le_rake _,fun i _ =>
    ((z.rake_le fullP).mp le_rfl).2 i (mem_fullP i)⟩

lemma rake_expand (mild : z.Gentle X) (v : ∀ i, Vivid (frac (a i) (t i))) (s) :
    Loss.Expand z.sounds X (z.rake X a t s) := by
  apply z.expand_burst mild
  intro j
  rcases UnionObj.cases j with ⟨i,rfl⟩|⟨i,rfl⟩
  · rw [z.queue_left]; exact soft_one
  rw [z.queue_right]; split
  · exact (v i).soft
  · exact soft_one

end OAI.NumberTheory.RankCircuits.Archive
