module

public import OAI.NumberTheory.RankCircuits.Virtual.Implement

/-!
# Coupled implementations for interpolation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

abbrev blend (x a b : ℝ) := (1-x)*a + x*b

lemma mix_final {x a b c d : ℝ} :
    Mix x (finalTape (retarget t a b) z) (finalTape (retarget t c d) z)
      (finalTape (retarget t (blend x a c) (blend x b d)) z) := by
  unfold finalTape target
  simp only
  rw [show t.center + blend x b d = (1-x)*(t.center+b) + x*(t.center+d) by unfold blend; ring]
  exact .tap

variable [Finite α] [Nonempty α] {x : ℝ} {ws : Multiset (Test S L α)}

/-- Coordinated implementations (all with the same footprint). -/
lemma mix_impl (v : K →+* L) (h : ATest.Mix x ts us ws) {D} (d : Set.Finite D) :
    ∃ p q r, Impl v ts p ∧ Impl v us q ∧ Impl v ws r ∧ Mix x p q r ∧
      Disjoint D (used p) ∧ used p = used q ∧ used p = used r := by
  induction h generalizing D with
  | refl ts =>
    obtain ⟨p,i,g⟩ := implement_fresh v ts d
    exact ⟨p,p,p,i,i,i,.refl _,g,rfl,rfl⟩
  | add _ _ l r =>
    obtain ⟨p,q,s,i,j,k,m,g,a,b⟩ := l d
    obtain ⟨p',q',s',i',j',k',m',g',a',b'⟩ := r (d.union (used_fin p))
    obtain ⟨g',dd⟩ := disjoint_union_left.mp g'
    exact ⟨_,_,_,i.add i' dd,j.add j' (by rwa [Apart,← a,← a']),k.add k' (by rwa [Apart,← b,← b']),
      m.add m',by rw [used_add, disjoint_union_right]; exact ⟨g,g'⟩,
      by rw [used_add,used_add,a,a'],by rw [used_add,used_add,b,b']⟩
  | @test F U u c w h h' e e' =>
    let t : Test S L α := ⟨F,U,u,c,w,h,e⟩
    obtain ⟨p,z,P,g⟩ := prepare v t d
    have Q := P.retarget h' e'
    have R := P.retarget (blend x h h') (blend x e e')
    exact ⟨_,_,_,.single P,.single Q,.single R,
      .add (.refl _) (mix_final (t:=t) (a:=h) (b:=e)),by rwa [P.footprint],
      P.footprint.trans Q.footprint.symm,P.footprint.trans R.footprint.symm⟩

end OAI.NumberTheory.RankCircuits.Virtual
