module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Bulge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Invertible

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace
open scoped CompactlySupported

variable {X : Type} [TopologicalSpace X]
variable {s t : Compacts X} {f g : C_c(X, ℝ)}

variable {k : Type} [CommRing k] {D : Display k}
variable {a b : Pattern X}

namespace Marks

variable (M : Marks X D)

/-- The ordinary order considered as fractions. -/
abbrev pos (s : Compacts X) (a : Pattern X) : Frac (M.patch s) :=
  (M.ord a).frac _

/-- Height zero as fractions. -/
abbrev m0 (s : Compacts X) : Frac (M.patch s) :=
  M.pos s (.baseOn s)

theorem m0_eq (s) : M.m0 s = (M.m s).frac _ := rfl

/-- The laws allowing signed orders: continuous orders are invertible
relative to height zero. -/
structure Fracs : Prop extends M.Law where
  inv {s : Compacts X} {a : Pattern X} : Pattern.Profile s a → IsInvertible (M.m0 s) (M.pos s a)

/-- Certifying a signed order using positive orders. -/
structure Signed (s : Compacts X) (f : C_c(X, ℝ)) (I : Frac (M.patch s)) : Prop where
  clip : M.m0 s * I = I
  diff : ∃ a b : Pattern X, a.Profile s ∧ b.Profile s ∧ (∀ x, f x = a x - b x) ∧
    I * M.pos s b = M.pos s a

open Classical in
/-- The fractional ideal of a signed order (totalized by 1). -/
def frac (s : Compacts X) (f : C_c(X, ℝ)) : Frac (M.patch s) :=
  if h : ∃ I, M.Signed s f I then h.choose else 1

variable {M}

namespace Law

variable (h : M.Law)
include h


theorem pos_anti (s) : Antitone (M.pos s) := fun _ _ e => Eqn.frac_mono (h.anti e)

theorem pos_add (s a b) : M.pos s (a+b) = M.pos s a * M.pos s b := by
  rw [pos, h.add, Eqn.frac_mul]

theorem clip_pos (ha : s ≤ a.foot) : M.m0 s * M.pos s a = M.pos s a := by
  rw [m0_eq, pos, ← Eqn.frac_mul, h.m_mul a ha]

theorem m0_idem (s) : M.m0 s * M.m0 s = M.m0 s :=
  h.clip_pos le_rfl

theorem signed_pos (ha : a.foot = s) (e : ∀ x, a x = f x) :
    M.Signed s f (M.pos s a) := by
  have ca : Continuous a := (funext e).symm ▸ f.continuous
  have hclip := h.clip_pos ha.ge
  exact ⟨hclip, a, .baseOn s, ⟨ha,ca⟩, Pattern.profile_baseOn _, fun x =>
    (e x).symm.trans (sub_zero _).symm, (mul_comm ..).trans hclip⟩

end Law

variable {I J : Frac (M.patch s)}

theorem Signed.add (i : M.Signed s f I) (j : M.Signed s g J) (h : M.Law) :
    M.Signed s (f + g) (I * J) where
  clip := by rw [← mul_assoc, i.clip]
  diff := by
    obtain ⟨_,_, ha,hb,e,p⟩ := i.diff
    obtain ⟨_,_, hc,hd,e',q⟩ := j.diff
    refine ⟨_,_,ha.add hc,hb.add hd,fun x => ?_, ?_⟩
    · simp [e,e', add_sub_add_comm]
    · rw [h.pos_add, h.pos_add, mul_mul_mul_comm, p,q]

namespace Fracs

variable (h : M.Fracs)
include h

theorem cancel_pos (ha : a.Profile s) (i : M.m0 s * I = I) (j : M.m0 s * J = J)
    (e : I * M.pos s a ≤ J * M.pos s a) : I ≤ J := by
  obtain ⟨K, k⟩ := (h.inv ha).exists_pair
  have q := mul_le_mul' e (le_refl K)
  rw [mul_assoc, mul_assoc, k.mul_eq, mul_comm I, mul_comm J, i, j] at q
  exact q

theorem signed_le (i : M.Signed s f I) (j : M.Signed s g J) (hfg : g ≤ f) : I ≤ J := by
  obtain ⟨a,b, ha,hb,e,p⟩ := i.diff
  obtain ⟨c,d, hc,hd,e',q⟩ := j.diff
  apply h.cancel_pos (hb.add hd) i.clip j.clip
  rw [h.pos_add, ← mul_assoc, p, mul_left_comm J, q, ← h.pos_add, ← h.pos_add]
  apply h.pos_anti
  refine ⟨?_, fun x => ?_⟩
  · rw [(hb.add hc).carrier, (ha.add hd).carrier]
  · have hx : g x ≤ f x := hfg x
    rw [e, e', le_sub_iff_add_le, sub_add_eq_add_sub, sub_le_iff_le_add] at hx
    rw [Pattern.add_apply, Pattern.add_apply, add_comm]
    exact hx

theorem frac_unique (i : M.Signed s f I) : M.frac s f = I := by
  have w : ∃ I, M.Signed s f I := ⟨_, i⟩
  rw [frac, dite_eq_left w]
  exact le_antisymm (h.signed_le w.choose_spec i le_rfl) (h.signed_le i w.choose_spec le_rfl)

theorem signed_of_diff (ha : a.Profile s) (hb : b.Profile s) (e : ∀ x, f x = a x - b x) :
    M.Signed s f (M.frac s f) ∧ M.frac s f * M.pos s b = M.pos s a := by
  obtain ⟨K,k⟩ := (h.inv hb).exists_pair
  have q : (K * M.pos s a) * M.pos s b = M.pos s a := by
    rw [mul_right_comm, k.symm.mul_eq, h.clip_pos ha.foot.ge]
  have i : M.Signed s f (K * M.pos s a) :=
    ⟨by rw [← mul_assoc, k.snd], a, b, ha, hb, e, q⟩
  rw [h.frac_unique i]
  exact ⟨i, q⟩

theorem signed (hf : tsupport f ⊆ (s : Set X)) :
    M.Signed s f (M.frac s f) := by
  obtain ⟨_, _, ha, hb, e⟩ := Pattern.exists_diff hf
  exact (h.signed_of_diff ha hb e).1

theorem clip (hf : tsupport f ⊆ (s : Set X)) : M.m0 s * M.frac s f = M.frac s f :=
  (h.signed hf).clip

theorem frac_of_repr (ha : a.foot = s) (e : ∀ x, a x = f x) :
    M.frac s f = M.pos s a :=
  h.frac_unique (h.signed_pos ha e)

theorem frac_zero (s) : M.frac s 0 = M.m0 s :=
  h.frac_of_repr rfl (fun _ => rfl)

theorem frac_nonneg (hf : tsupport f ⊆ (s : Set X)) (h₀ : 0 ≤ f) :
    M.frac s f = M.pos s (.bulge s f) :=
  h.frac_of_repr (Pattern.foot_bulge hf) (Pattern.bulge_of_nonneg s h₀)

theorem frac_anti (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X))
    (hfg : f ≤ g) : M.frac s g ≤ M.frac s f :=
  h.signed_le (h.signed hg) (h.signed hf) hfg

theorem frac_add (hf : tsupport f ⊆ (s : Set X)) (hg : tsupport g ⊆ (s : Set X)) :
    M.frac s (f+g) = M.frac s f * M.frac s g :=
  h.frac_unique ((h.signed hf).add (h.signed hg) h.toLaw)

theorem pair (hf : tsupport f ⊆ (s : Set X)) :
    InversePair (M.m0 s) (M.frac s f) (M.frac s (-f)) := by
  have hg : tsupport ⇑(-f) ⊆ (s : Set X) := by
    change tsupport (-⇑f) ⊆ _
    simpa using hf
  exact ⟨h.clip hf,h.clip hg, by rw [← h.frac_add hf hg, add_neg_cancel, h.frac_zero]⟩

end Fracs

theorem Signed.enlarge (i : M.Signed s f I) (h : M.Law) (st : s ≤ t) :
    M.Signed t f (I.image (h.patch_anti st) * M.m0 t) where
  clip := by rw [mul_left_comm, h.m0_idem]
  diff := by
    obtain ⟨a,b,ha,hb,e,q⟩ := i.diff
    have ha' := ha.add' (Pattern.profile_baseOn t)
    have hb' := hb.add' (Pattern.profile_baseOn t)
    rw [sup_eq_right.mpr st] at ha' hb'
    refine ⟨_,_,ha',hb',fun x => by simp [e],?_⟩
    have p := congrArg (·.image (h.patch_anti st)) q
    rw [Frac.image_mul, Frac.image_frac, Frac.image_frac] at p
    rw [h.pos_add, h.pos_add, mul_mul_mul_comm, p, h.m0_idem]

theorem Fracs.frac_monoSet (h : M.Fracs) (hf : tsupport f ⊆ (s : Set X)) (st : s ≤ t) :
    M.frac t f = (M.frac s f).image (h.patch_anti st) * M.m0 t :=
  h.frac_unique ((h.signed hf).enlarge h.toLaw st)

end Marks
end OAI.NumberTheory.Langlands.FundamentalCurve
