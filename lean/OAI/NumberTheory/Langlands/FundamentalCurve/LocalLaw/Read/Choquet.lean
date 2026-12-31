module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
import Mathlib.Tactic.Linarith

/-!
# From a max comparison to a coupling

Compact-space martingale assertion, with conditional inequality
expressed against continuous tests on the first space.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read

open Set

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable (m : Mean X) (n : Mean Y)
variable (R : (X → ℝ) → (Y → ℝ) → Prop)

/-- A linear order comparison by maxima (with real scalings). -/
structure MaxOrder : Prop where
  cont {f g} : R f g → Continuous f ∧ Continuous g
  const (a : ℝ) : R (fun _ => a) (fun _ => a)
  add {f g f' g'} : R f g → R f' g' → R (f + f') (g + g')
  smul {f g} (a : ℝ) : R f g → R (a • f) (a • g)
  le {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → X → ℝ) (g : ι → Y → ℝ) :
    (∀ i, R (f i) (g i)) →
    m.expect (Finset.univ.sup' Finset.univ_nonempty f) ≤
      n.expect (Finset.univ.sup' Finset.univ_nonempty g)

/-- Coupling of the first and second settings with exact
martingale comparison against all continuous tests. -/
def HasCoupling : Prop :=
  ∃ l : Mean (X × Y),
    (∀ f, Continuous f → l.expect (fun p => f p.1) = m.expect f) ∧
    (∀ g, Continuous g → l.expect (fun p => g p.2) = n.expect g) ∧
    ∀ f g, R f g → ∀ c, Continuous c →
      l.expect (fun p => c p.1 * (g p.2 - f p.1)) = 0

namespace MaxOrder

variable [CompactSpace X] [CompactSpace Y]

private def dual (h : X × Y → ℝ) : Prop :=
  ∃ u v, Continuous u ∧ Continuous v ∧ m.expect u + n.expect v = 0 ∧
    ∀ x, ∃ f g, R f g ∧ ∀ y, h (x,y) = u x + v y + (g y - f x)

variable {m n R} (o : MaxOrder m n R)
include o

private lemma test {h} (hh : dual m n R h) : ∃ p, 0 ≤ h p := by
  by_contra! H
  have := m.nonempty
  have := n.nonempty
  obtain ⟨u,v,cu,cv,e,k⟩ := hh
  have aux (x) : ∃ f g, R f g ∧ u x < f x ∧ ∀ y, g y ≤ -v y := by
    obtain ⟨f,g,r,p⟩ := k x
    obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      ((o.cont r).2.add cv).continuousOn
    refine ⟨_,_,o.add r (o.const (-(g z + v z))),?_,fun y => ?_⟩
    · simp only [Pi.add_apply]; linarith only [p z, H (x,z)]
    · have : g y + v y ≤ g z + v z := hz (mem_univ y)
      simp only [Pi.add_apply]
      linarith only [this]
  choose f g r e₁ e₂ using aux
  obtain ⟨s,_,hs⟩ := isCompact_univ.elim_nhds_subcover (fun x => {x' | u x' < f x x'})
    (fun x _ => (isOpen_lt cu (o.cont (r x)).1).mem_nhds (e₁ x))
  have lt (x) : ∃ i : s, u x < f i x := by
    obtain ⟨j,hj,l⟩ := mem_iUnion₂.mp (hs (mem_univ x))
    exact ⟨⟨j,hj⟩,l⟩
  have : Nonempty ↥s := let ⟨i,_⟩ := lt (Classical.ofNonempty); ⟨i⟩
  let F := Finset.univ.sup' Finset.univ_nonempty (fun i : s => f i)
  let G := Finset.univ.sup' Finset.univ_nonempty (fun i : s => g i)
  have cf : Continuous F := Continuous.finset_sup' _ (fun i _ => (o.cont (r i)).1)
  have cg : Continuous G := Continuous.finset_sup' _ (fun i _ => (o.cont (r i)).2)
  have cmp : m.expect F ≤ n.expect G := o.le _ _ (fun i : s => r i)
  have ge : n.expect G ≤ -n.expect v := by
    rw [← n.expect_neg]
    exact n.mono cg cv.neg (show G ≤ -v from Finset.sup'_le _ _ (fun i _ => e₂ i))
  obtain ⟨x,_,min⟩ := isCompact_univ.exists_isMinOn univ_nonempty (cf.sub cu).continuousOn
  have b : F x - u x ≤ m.expect F - m.expect u := by
    rw [← m.expect_sub]; exact m.ge (cf.sub cu) (fun _ => min (mem_univ _))
  obtain ⟨i,hi⟩ := lt x
  have a : f i x ≤ F x := Finset.le_sup' (fun i : s => f i) (Finset.mem_univ i) x
  linarith only [a,hi,b,e,ge,cmp]

omit [CompactSpace X] [CompactSpace Y] in
private lemma mul (a : ℝ) {h} (hh : dual m n R h) : dual m n R (a • h) := by
  obtain ⟨u,v,cu,cv,e,k⟩ := hh
  refine ⟨_,_,cu.const_mul a,cv.const_mul a,?_,fun x => ?_⟩
  · rw [Mean.expect_const_mul,Mean.expect_const_mul,← mul_add,e,mul_zero]
  obtain ⟨f,g,r,p⟩ := k x
  exact ⟨_,_,o.smul a r,fun y => by simp only [Pi.smul_apply,smul_eq_mul,p]; ring⟩

theorem hasCoupling : HasCoupling m n R := by
  obtain ⟨l,hl⟩ := Mean.feasible (dual m n R)
    ⟨fun _ => 0,fun _ => 0,continuous_const,continuous_const,by simp,
      fun _ => ⟨_,_,o.const 0,by simp⟩⟩
    (by
      rintro _ _ ⟨u,v,cu,cv,e,k⟩ ⟨u',v',cu',cv',e',k'⟩
      refine ⟨fun x => u x + u' x,fun y => v y + v' y,cu.add cu',cv.add cv',?_,fun x => ?_⟩
      · rw [Mean.expect_add,Mean.expect_add,add_add_add_comm,e,e',add_zero]
      obtain ⟨f,g,r,p⟩ := k x
      obtain ⟨f',g',r',p'⟩ := k' x
      exact ⟨_,_,o.add r r',fun y => by simp only [Pi.add_apply,p,p']; ring⟩)
    (fun a _ _ => o.mul a) (fun _ => o.test)
  have eq h (c : Continuous h) (d : dual m n R h) : l.expect h = 0 := by
    refine le_antisymm ?_ (hl h c d)
    simpa [Mean.expect_neg] using hl (fun p => -1 * h p) (c.const_mul _) (o.mul _ d)
  refine ⟨l,fun f c => ?_,fun g c => ?_,fun f g r a c =>
    eq _ ((c.comp continuous_fst).mul (((o.cont r).2.comp continuous_snd).sub
      ((o.cont r).1.comp continuous_fst))) ?_⟩
  · rw [← sub_eq_zero,← l.expect_const (m.expect f),← l.expect_sub]
    exact eq _ ((c.comp continuous_fst).sub continuous_const)
      ⟨f,fun _ => -m.expect f,c,continuous_const,by simp,fun _ =>
        ⟨_,_,o.const 0,fun _ => by ring⟩⟩
  · rw [← sub_eq_zero,← l.expect_const (n.expect g),← l.expect_sub]
    exact eq _ ((c.comp continuous_snd).sub continuous_const)
      ⟨fun _ => -n.expect g,g,continuous_const,c,by simp,fun _ =>
        ⟨_,_,o.const 0,fun _ => by ring⟩⟩
  · exact ⟨fun _ => 0,fun _ => 0,continuous_const,continuous_const,by simp,fun x =>
      ⟨_,_,o.smul (a x) r,fun _ => by simp [mul_sub]⟩⟩

end MaxOrder

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Read
