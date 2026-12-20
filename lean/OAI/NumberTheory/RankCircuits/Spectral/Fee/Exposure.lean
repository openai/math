/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Spectral.Fee.Scaling
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Arena.Loss

open NSA Growth Dynamo Tally

set_option synthInstance.maxSize 4096

variable {g G : Scale} {A : Arena G} {V : A.Obj}
  {S : Set V.Aut} {L M N : Loss V} {X Y : V.Pt}

/-- Positive, moderate and non-tiny. -/
@[trop_unfold] def Fat (g : Scale) (a : G.R) : Prop :=
  0 < a ∧ g.Mod a.val ∧ g.Mod (a⁻¹).val

variable {a b : G.R}

theorem Fat.pos (h : Fat g a) : 0 < a := h.1

theorem Fat.mod (h : Fat g a) : g.Mod a.val := h.2.1

/-- A cost exposed at scale g in a total cost. -/
def Exposed (g : Scale) (S : Set V.Aut) (L M : Loss V) : Prop :=
  ∃ a : G.R, Fat g a ∧ Part S (a • L) M

theorem Part.exposed (h : Part S L M) : Exposed g S L M :=
  ⟨1, by rtrop, by rw [scale_id]; exact h⟩

theorem Mute.drop_smul (h : Mute S (a • L)) (p : 0 < a) : Mute S L := by
  have e := h.smul a⁻¹
  rwa [scale_collapse _ _ p.le,inv_mul_cancel₀ p.ne',scale_id] at e

theorem Mute.into_scale (h : Mute S L) (p : Fat g a) : Exposed g S L (a • L) :=
  ⟨a,p,(h.smul _).refl⟩

theorem Mute.from_scale (h : Mute S L) (m : g.Mod a.val) :
    Exposed g S (a • L) L := by
  refine ⟨(max a 1)⁻¹, by rtrop, ?_⟩
  refine ((h.refl.smul_le (le_max_left a 1)).smul _).trans ?_
  rw [scale_collapse _ _ (by cash), inv_mul_cancel₀ (by cash), scale_id]
  exact h.refl

namespace Exposed

theorem small (h : Exposed g S L M) : Mute S L := by
  obtain ⟨_,p,q⟩ := h; exact q.small.drop_smul p.pos

theorem big (h : Exposed g S L M) : Mute S M := by
  obtain ⟨_,_,q⟩ := h; exact q.big

theorem trans (h : Exposed g S L M) (k : Exposed g S M N) :
    Exposed g S L N := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,p',q'⟩ := k
  exact ⟨b*a,by rtrop,q.combine q' p.pos.le le_rfl⟩

theorem scale_left (h : Exposed g S L M) (m : g.Mod a.val) :
    Exposed g S (a • L) M :=
  (h.small.from_scale m).trans h

theorem scale_right (h : Exposed g S L M) (p : Fat g a) :
    Exposed g S L (a • M) :=
  h.trans (h.big.into_scale p)

theorem plus {N'} (h : Exposed g S L N) (k : Exposed g S M N') :
    Exposed g S (L+M) (N+N') := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,p',q'⟩ := k
  refine ⟨min a b,by rtrop,?_⟩
  rw [scale_add_loss]
  exact (q.cut (min_le_left ..)).add (q'.cut (min_le_right ..))

theorem add (h : Exposed g S L N) (k : Exposed g S M N) :
    Exposed g S (L+M) N := by
  refine (h.plus k).trans ?_
  rw [show N+N = (2:G.R) • N by ext; rw [add_apply, smul_apply]; cash]
  exact h.big.from_scale (by rtrop)

theorem mod (h : Exposed g S L M) (m : g.Mod (M X).val) :
    g.Mod (L X).val := by
  obtain ⟨_,p,q⟩ := h
  have := q.le X
  rw [smul_apply] at this
  rtrop [L.nonneg X]

end Exposed

variable {I : NSA.Obj.{0}}

theorem fat_bound [Testable I] (f : I → G.R) (m : ∀ i, g.Mod (f i).val) (lf : Legal f := by legal) :
    ∃ b, Fat g b ∧ ∀ i, f i ≤ b := by
  by_cases h : Nonempty I
  · obtain ⟨i, hi⟩ := lf.exists_max
    exact ⟨max (f i) 1,by rtrop only [m i],fun j => (hi j).trans (le_max_left ..)⟩
  exact ⟨1,by rtrop,fun i => (h ⟨i⟩).elim⟩

theorem exposed_weights [G.Small I] {f : I → Loss V}
    (mute : ∀ i, Mute S (f i)) (c : I → G.R) (m : ∀ i, g.Mod (c i).val)
    (lf : Legal f := by legal) (lc : Legal c := by legal) :
    Exposed g S (rsum (fun i => c i • f i)) (rsum f) := by
  obtain ⟨b,p,d⟩ := fat_bound c m
  refine Exposed.trans ?_ ((Mute.rsum mute).from_scale p.mod)
  rw [← rsum_smul lf]
  refine Part.exposed ⟨Mute.rsum fun i => (mute i).smul _,_,
    Mute.rsum fun i => (mute i).smul (b - max (c i) 0), ?_⟩
  rw [← rsum_add (by legal) (by legal)]
  congr 1
  funext i
  ext X
  rw [add_apply,smul_apply,smul_apply,smul_apply]
  cash [d i]

end OAI.NumberTheory.RankCircuits.Arena.Loss
