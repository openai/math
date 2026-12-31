module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.UL.Chord
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Readout
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.MaxConvex

/-!
# Convex comparison

A general proof by chords across windows. *Adding* a suitably signed
reading preserves being read by a triple of points subaffine across the
three windows. A common clipped operator acting by translation subtracts
a reading. For marked readings, i.e. where the mean varies affinely, the
image action exactly intertwines chord formation and so does its inverse.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open UL
variable {I : Type} {u : Ultrafilter I} {L : I → Type}
  [∀ i, Lattice (L i)] [∀ i, Ranked (L i)] [∀ i, Window (L i)]
  {l m r : ∀ i, L i} {t : Fraction}
  {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {p : Mean X} {q : Mean Y} {w : Mean Z}

structure Trip (u : Ultrafilter I) (t : Fraction) (l m r : ∀ i, L i)
    (p : Mean X) (q : Mean Y) (w : Mean Z) where
  chord : Chord u t l m r
  left : Chart (base u l) p
  mid : Chart (base u m) q
  right : Chart (base u r) w

namespace Trip

variable (T : Trip u t l m r p q w)

/-- Readable across a (possibly sub-)chord. -/
def Conv (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) : Prop :=
  ∃ x y z, T.left.reads x f ∧ T.mid.reads y g ∧ T.right.reads z h ∧ y ≤ T.chord.cross x z

/-- Translation preserves convexity. -/
def Adds (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) : Prop :=

  ∀ ⦃f' g' h'⦄, T.Conv f' g' h' → T.Conv (f'+f) (g'+g) (h'+h)

def Mark (f : X → ℝ) (g : Y → ℝ) (h : Z → ℝ) : Prop :=
  ∀ c : ℝ, T.Adds (c • f) (c • g) (c • h)

theorem adds_aff (a b : ℝ) :
    T.Adds (fun _ => a) (fun _ => (1-t.val)*a+t.val*b) (fun _ => b) := by
  rintro f g h ⟨x,y,z,hx,hy,hz,h⟩
  refine ⟨_,_,_, T.left.shift hx _, T.mid.shift hy _, T.right.shift hz _, ?_⟩
  rw [T.chord.rolls]
  exact (roll _).monotone h

variable {T} {f f' : X → ℝ} {g g' : Y → ℝ} {h h' : Z → ℝ}

theorem Adds.add (a : T.Adds f g h) (b : T.Adds f' g' h') : T.Adds (f+f') (g+g') (h+h') := by
  intro _ _ _ k
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact b (a k)

theorem Adds.conv (a : T.Adds f g h) : T.Conv f g h := by
  simpa using a ⟨_,_,_,T.left.base,T.mid.base,T.right.base, T.chord.base_cross.ge⟩

theorem Conv.mean (hc : T.Conv f g h) :
    q.expect g ≤ (1-t.val) * p.expect f + t.val * w.expect h := by
  obtain ⟨x,y,z,hx,hy,hz,k⟩ := hc
  rw [← T.mid.rk_eq hy, ← T.left.rk_eq hx, ← T.right.rk_eq hz]
  simpa [T.chord.rank] using rk_mono k


theorem Mark.exact (a : T.Mark f g h) (c : ℝ) :
    ∃ x z, T.left.reads x (c • f) ∧ T.mid.reads (T.chord.cross x z) (c • g) ∧
      T.right.reads z (c • h) := by
  obtain ⟨x,y,z,hx,hy,hz,k⟩ := (a c).conv
  have e : y = T.chord.cross x z := by
    apply eq_of_le_of_rk_ge k
    have i := (a (-c)).conv.mean
    rw [neg_smul, neg_smul, neg_smul] at i
    change q.expect (fun u => -((c • g) u)) ≤
      (1-t.val)*p.expect (fun u => -((c • f) u)) + t.val*w.expect (fun u => -((c • h) u)) at i
    rw [Mean.expect_neg, Mean.expect_neg, Mean.expect_neg,
      ← T.mid.rk_eq hy, ← T.left.rk_eq hx, ← T.right.rk_eq hz] at i
    simp only [rk_base, sub_zero] at i
    rw [T.chord.rank]
    linarith only [i]
  exact ⟨_,_,hx,e ▸ hy,hz⟩

theorem Conv.sup (a : T.Conv f g h) (b : T.Conv f' g' h') : T.Conv (f⊔f') (g⊔g') (h⊔h') := by
  obtain ⟨x,y,z,hx,hy,hz,k⟩ := a
  obtain ⟨x',y',z',hx',hy',hz',k'⟩ := b
  exact ⟨_,_,_, T.left.sup hx hx', T.mid.sup hy hy', T.right.sup hz hz',
    sup_le (k.trans (T.chord.mono le_sup_left le_sup_left))
      (k'.trans (T.chord.mono le_sup_right le_sup_right))⟩


theorem conv_sup {K} (f : K → X → ℝ) (g : K → Y → ℝ) (h : K → Z → ℝ)
    (a : ∀ i, T.Conv (f i) (g i) (h i)) {s : Finset K} (hs : s.Nonempty) :
    T.Conv (s.sup' hs f) (s.sup' hs g) (s.sup' hs h) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton => simpa using a _
  | cons i _ _ hs ih =>
    simp only [Finset.sup'_cons hs]
    exact (a i).sup ih

variable (T)
variable {obs : (X → ℝ) → (Y → ℝ) → (Z → ℝ) → Prop}

theorem adds_of_cone {S : ℝ → Prop} (sm : ∀ a b, S a → 0 ≤ b → S (a*b))
    (basic : ∀ f g h, obs f g h → ∀ c, S c → T.Adds (c • f) (c • g) (c • h))
    (a : ObsCone t.val obs f g h) :
    ∀ c, S c → T.Adds (c • f) (c • g) (c • h) := by
  induction a with
  | basic h => exact basic _ _ _ h
  | aff a b =>
    intro c hc
    have e : c*((1-t.val)*a+t.val*b) = (1-t.val)*(c*a)+t.val*(c*b) := by ring
    exact show T.Adds (fun _ => c*a) (fun _ => c*_) (fun _ => c*b) from
      e ▸ T.adds_aff (c*a) (c*b)
  | add _ _ ih ij =>
    intro c hc
    simp only [smul_add]
    exact (ih _ hc).add (ij _ hc)
  | smul hb _ ih =>
    intro c hc
    have k := ih _ (sm _ _ hc hb)
    simp only [mul_smul] at k
    exact k


theorem mark_of_cone
    (basic : ∀ f g h, obs f g h → T.Mark f g h)
    (a : ObsCone t.val obs f g h) : T.Mark f g h :=
  fun c => T.adds_of_cone (S := fun _ => True) (by simp)
    (fun _ _ _ o d _ => basic _ _ _ o d) a c trivial

theorem comparison
    (basic : ∀ f g h, obs f g h → ∀ c : ℝ, 0 ≤ c → T.Adds (c • f) (c • g) (c • h)) :
    MaxConvex p.expect q.expect w.expect t.val obs := by
  intro _ _ _ f g h a
  apply (conv_sup (T := T) _ _ _ _ _).mean
  intro i
  simpa using (T.adds_of_cone (fun _ _ => mul_nonneg) basic (a i) 1 zero_le_one).conv

variable {F : ∀ i, Clip (L i)}

theorem adds_neg (hf : ∀ i, (F i).Stationary)
    (hl : Reads T.left (clip u l F) f)
    (hm : Reads T.mid (clip u m F) g)
    (hr : Reads T.right (clip u r F) h) :
    T.Adds (-f) (-g) (-h) := by
  rintro _ _ _ ⟨x,y,z,hx,hy,hz,k⟩
  refine ⟨_,_,_,hl.moves.forward hx,hm.moves.forward hy,hr.moves.forward hz,?_⟩
  exact ((clip u m F).action.monotone k).trans
    (T.chord.action hf hl.tight hm.tight hr.tight _ _)


theorem adds_pos (hf : ∀ i, (F i).Stationary)
    (hl : Reads T.left (clip u l F) f)
    (hm : Reads T.mid (clip u m F) g)
    (hr : Reads T.right (clip u r F) h)
    (e : q.expect g ≤ (1-t.val) * p.expect f + t.val * w.expect h) :
    T.Adds f g h := by
  have exactMove x z : (clip u m F).action (T.chord.cross x z) =
      T.chord.cross ((clip u l F).action x) ((clip u r F).action z) := by
    refine eq_of_le_of_rk_ge (T.chord.action hf hl.tight hm.tight hr.tight _ _) ?_
    rw [T.chord.rank,hl.rank,hr.rank,hm.rank,T.chord.rank]
    linarith only [e]
  rintro _ _ _ ⟨x,y,z,hx,hy,hz,k⟩
  refine ⟨_,_,_,hl.backward hx,hm.backward hy,hr.backward hz,?_⟩
  rw [← (clip u m F).action.le_iff_le, exactMove]
  simpa only [RelIso.apply_inv_self]

/-- Supply nonnegative multiples, use a signed one. -/
theorem adds_scaled
    (gen : ∀ c : ℝ, 0 ≤ c → ∃ F : ∀ i, Clip (L i), (∀ i, (F i).Stationary) ∧
      Reads T.left (clip u l F) (c • f) ∧
      Reads T.mid (clip u m F) (c • g) ∧
      Reads T.right (clip u r F) (c • h))
    (s : ℝ) (e : s ≤ 0 ∨ q.expect g ≤ (1-t.val) * p.expect f + t.val * w.expect h) :
    T.Adds (s • f) (s • g) (s • h) := by
  rcases le_or_gt s 0 with hs|hs
  · obtain ⟨F,hf,a,b,c⟩ := gen _ (neg_nonneg.mpr hs)
    simpa only [neg_smul, neg_neg] using T.adds_neg hf a b c
  · obtain ⟨F,hf,a,b,c⟩ := gen s hs.le
    apply T.adds_pos hf a b c
    change q.expect (fun x => s * g x) ≤
      (1-t.val)*p.expect (fun x => s * f x) + t.val*w.expect (fun x => s * h x)
    simp only [Mean.expect_const_mul]
    linarith only [mul_le_mul_of_nonneg_left (e.resolve_left hs.not_ge) hs.le]

end Trip

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
