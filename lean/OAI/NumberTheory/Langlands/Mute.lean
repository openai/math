module

public import OAI.NumberTheory.Langlands.BlochKato.Shape
import OAI.NumberTheory.Langlands.BlochKato.Tone.ToneBasic
import OAI.NumberTheory.Langlands.BlochKato.CurveBasic

/-!
# Single-ray hits

Criterion for the exception tilt in both endpoint and tightness experiments
(SR §§26,34). The participating beams are jointly independent additive
readings (including potential readings at temperature zero), one block
each. There can be extra slots. Move a subset to common heat and mute the
rest, at one Dirichlet cost per slot.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.BlochKato.SR.Show

open Lab Tilt Function

variable {I : Type} [Fintype I]

omit [Fintype I] in
lemma splitReads (A B : ALab finiteKit) (read : I → A → B)
    (add : ∀ i x y, read i (x+y) = read i x + read i y)
    (onto : Surjective fun x i => read i x) :
    ∃ (K : Lab finiteKit)
      (p : Parts A.lab (Sum.elim (fun _ : I => B.lab) (fun _ : Unit => K))),
      ∀ i, p.get (.inl i) = read i := by
  let f := AddMonoidHom.mk' (fun x i => read i x)
    (fun x y => funext fun i => add i x y)
  choose g hg using (show Surjective f from onto)
  let r (x : A) : f.ker := ⟨x - g (f x), by simp [hg]⟩
  refine ⟨.ofFinite f.ker, ⟨?_, fun _ => trivial, ?_⟩, ?_⟩
  · rintro (i|_)
    · exact read i
    · exact r
  · constructor
    · intro x y e
      have a : f x = f y := funext fun i => congrFun e (.inl i)
      have b : r x = r y := congrFun e (.inr ())
      simpa [r, a] using congrArg Subtype.val b
    · intro z
      let u : I → B := fun i => z (.inl i)
      let v : f.ker := z (.inr ())
      refine ⟨v.val + g u, ?_⟩
      have e : f (v.val + g u) = u := by rw [map_add, hg, show f _ = 0 from v.prop, zero_add]
      funext l
      rcases l with i|_
      · exact congrFun e i
      · change r _ = v
        exact Subtype.ext (by simp [r,e])
  · intro; rfl

open scoped Classical

/-- Common nonnegative heat on selected parts is a single tone. -/
lemma partsTone {A : Lab finiteKit} {L : I → Lab finiteKit} (p : Parts A L)
    (u : I → ℝ) (keep : I → Bool) {s : ℝ} (hs : 0 ≤ s)
    (hu : ∀ i, u i = if keep i then s else 0) {X : Type} {g : A → X}
    (hg : ∀ x y, g x = g y ↔ ∀ i, keep i → p.get i x = p.get i y) :
    Tone.ofParts p u = Tone.single g s := by
  funext x y
  by_cases h : x = y
  · simp [h, Tone.single]
  obtain ⟨i, hi, e⟩ := Tone.ofParts_eq p u h
  rw [Tone.single]
  split
  · rename_i gxy
    have : ¬ keep i := fun a => hi ((hg _ _).mp gxy i a)
    rw [e, hu, ite_eq_right this]
  rename_i gxy
  rw [hg] at gxy
  obtain ⟨k, bad⟩ := not_forall.mp gxy
  obtain ⟨hk, kn⟩ := Classical.not_imp.mp bad
  apply le_antisymm
  · rw [e, hu]
    split
    · exact le_rfl
    · exact hs
  · simpa only [hu k, ite_eq_left hk] using Tone.le_ofParts p u kn

variable {M : Mesh}

/-- Single-ray tent carrying displacement d. -/
@[expose] def pluck (j : M.Index) (d : ℝ) : Curve M :=
  (d / j.val) • Curve.tent j

lemma pluck_eval (j : M.Index) (d : ℝ) : (pluck j d).eval j.val = d := by
  rw [pluck, Curve.eval_smul, Curve.eval_tent, min_self,
    div_mul_cancel₀ _ j.pos.ne']

lemma pluck_sq (j : M.Index) (d : ℝ) :
    (pluck j d).pair (pluck j d) = d ^ 2 / j.val := by
  rw [Curve.pair_eq_inner]
  nth_rw 1 [pluck]
  rw [real_inner_smul_left, Curve.inner_tent_left, pluck_eval, sq, mul_div_right_comm]

/-- Transfer any group of lanes to a joint heat and mute the others.
Each beam `b` must either have zero pattern (`base` and all coefficients zero)
or be displayed as a single nonnegative heating matching a single coefficient.
`d` lists the required changes at the ray. Assumes block unit rate. -/
lemma canMute (A B : ALab finiteKit) (j : M.Index) (one : ∀ k, k = j)
    {rate : Lab finiteKit → ℝ} (unit : rate B.lab = 1)
    (read : I → A → B) (o : I → Origin) (d : I → ℝ) (keep : I → Bool)
    {t : ℝ} {X : Type} {g : A → X}
    {base : Beam → Tone A.lab} {m : Factors M} {twice : ℝ}
    (add : ∀ i x y, read i (x+y) = read i x + read i y)
    (onto : Surjective fun x i => read i x)
    (front : ∀ b,
      (base b = 0 ∧ ∀ i, (o i).coeff b = 0) ∨
      ∃ i₀ s, 0 ≤ s ∧ base b = Tone.single (read i₀) s ∧
        (o i₀).coeff b = s ∧ ∀ i, i ≠ i₀ → (o i).coeff b = 0)
    (ht : 0 ≤ t)
    (after : ∀ i, (o i).depth m j + d i = if keep i then t else 0)
    (hg : ∀ x y, g x = g y ↔ ∀ i, keep i → read i x = read i y)
    (pay : (∑ i, d i ^ 2) / j.val ≤ twice) :
    CanTilt rate base m (fun _ => Tone.single (A := A.lab) g t) twice := by
  obtain ⟨K,p,get⟩ := splitReads A B read add onto
  let q : Plan A.lab M :=
    { I := I ⊕ Unit
      L := Sum.elim (fun _ => B.lab) (fun _ => K)
      p := p
      origin := Sum.elim o (fun _ => ⟨none, 0⟩)
      diag := Sum.elim (fun i => pluck j (d i)) (fun _ => 0) }
  refine ⟨q, ?_, .inl ⟨?_, ?_⟩⟩
  · funext b
    unfold Plan.base
    rcases front b with ⟨hb,hb'⟩ | ⟨i,s,hs,hb,start,off⟩
    · rw [hb]
      exact (Tone.ofParts_congr p (t := 0)
        (by rintro (i|_) _; exact hb' i; rfl)).trans (Tone.ofParts_zero p)
    rw [hb]
    refine partsTone p _ (fun k => decide (k = Sum.inl i)) hs ?_ ?_
    · rintro (k|_)
      · simp only [decide_eq_true_eq, Sum.inl.injEq]
        split
        · subst k; exact start
        · exact off _ ‹_›
      · simp; rfl
    · simp [get]
  · funext k
    rw [one k, Plan.tone]
    symm
    refine partsTone p _ (Sum.elim keep (fun _ => false)) ht ?_ ?_
    · rintro (i|_)
      · simpa [Plan.post, q, pluck_eval] using! after i
      · simp [Plan.post, q, Origin.depth]
    · simp [hg, get, Sum.forall]
  · refine le_of_eq_of_le ?_ pay
    simp [Plan.normSq, q, Fintype.sum_sum_type, unit, pluck_sq,
      show (0 : Curve M).pair 0 = 0 by simp [Curve.pair], Finset.sum_div]

attribute [local simp] Option.forall

/-- The specialization used on stage: two axes h, v, one leg l, plus
extras. Heat everything to common temperature except optionally erase v.
`g` observes exactly the readings to be heated. -/
lemma bandMute (A B : ALab finiteKit) (j : M.Index) (one : ∀ k, k = j)
    {rate : Lab finiteKit → ℝ} (unit : rate B.lab = 1)
    (leg : ℤ) (h v l : A → B) (extra : I → A → B) (vertical : Bool)
    {a b c t : ℝ} {X : Type} {g : A → X}
    {base : Beam → Tone A.lab} {m : Factors M} {twice : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 ≤ t)
    (hadd : ∀ x y, h (x+y) = h x + h y)
    (vadd : ∀ x y, v (x+y) = v x + v y)
    (ladd : ∀ x y, l (x+y) = l x + l y)
    (extraAdd : ∀ i x y, extra i (x+y) = extra i x + extra i y)
    (onto : ∀ p q r (s : I → B), ∃ x, h x = p ∧ v x = q ∧ l x = r ∧ ∀ i, extra i x = s i)
    (hor : base .h = Tone.single (A := A.lab) h a)
    (ver : base .v = Tone.single (A := A.lab) v b)
    (legOnly : base (.leg leg) = Tone.single (A := A.lab) l c)
    (quiet : ∀ k, k ≠ leg → base (.leg k) = 0)
    (observes : ∀ x y, g x = g y ↔ h x = h y ∧ (vertical → v x = v y) ∧
      l x = l y ∧ ∀ i, extra i x = extra i y)
    (bill :
      ((t - m .h j * a)^2 + ((if vertical then t else 0) - m .v j * b)^2 +
       (t - m (.leg leg) j * c)^2 + Fintype.card I * t^2) / j.val ≤ twice) :
    CanTilt rate base m (fun _ => Tone.single (A := A.lab) g t) twice := by
  let read : Option (Option (Option I)) → A → B
    | none => h
    | some none => v
    | some (some none) => l
    | some (some (some i)) => extra i
  let o : Option (Option (Option I)) → Origin
    | none => ⟨some .h, a⟩
    | some none => ⟨some .v, b⟩
    | some (some none) => ⟨some (.leg leg), c⟩
    | some (some (some _)) => ⟨none, 0⟩
  let keep : Option (Option (Option I)) → Bool
    | some none => vertical
    | _ => true
  let d := fun i => (if keep i then t else 0) - (o i).depth m j
  refine canMute A B j one unit read o d keep ?_ ?_ ?_ ht (by intro i; simp [d]) ?_ ?_
  · rintro (_|(_|(_|i)))
    · exact hadd
    · exact vadd
    · exact ladd
    · exact extraAdd i
  · intro f
    obtain ⟨x,hx,vx,lx,s⟩ := onto (f none) (f (some none)) (f (some (some none)))
      (fun i => f (some (some (some i))))
    refine ⟨x, funext ?_⟩
    rintro (_|(_|(_|i)))
    · exact hx
    · exact vx
    · exact lx
    · exact s i
  · rintro (_|_|k)
    · exact .inr ⟨none, _, ha, hor, by simp [o, Origin.coeff], by simp [o, Origin.coeff]⟩
    · exact .inr ⟨some none, _, hb, ver, by simp [o, Origin.coeff],
        by simp [o, Origin.coeff]⟩
    · by_cases he : leg = k
      · subst k
        exact .inr ⟨some (some none), _, hc, legOnly, by simp [o, Origin.coeff],
          by simp [o, Origin.coeff]⟩
      exact .inl ⟨quiet k (Ne.symm he), by simp [o, Origin.coeff, he]⟩
  · simp [observes, read, keep]
  · simpa [Fintype.sum_option, d, keep, o, Origin.depth, add_assoc] using bill

end OAI.NumberTheory.Langlands.BlochKato.SR.Show
