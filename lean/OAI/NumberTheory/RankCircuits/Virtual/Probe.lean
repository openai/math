module

public import OAI.NumberTheory.RankCircuits.Virtual.Block
public import OAI.NumberTheory.RankCircuits.Virtual.InstallSensor

/-!
# Probe preparations and witnesses

Changed for OAI.NumberTheory.EllipticRank to accommodate seeded Job generalization.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]


open Chip

abbrev Test := ATest
variable {K α β : Type} [Field K] {v : K →+* L} {t : Test S L α}
  {z : Sig S L α} {f : β → α}

abbrev retarget (t : Test S L α) (h d : ℝ) := { t with h, d }

omit [NormedField L] in
lemma pull_pull {γ : Type} (t : Test S L α) (f : β → α) (g : γ → β) :
    (t.pull f).pull g = t.pull (f ∘ g) := by
  simp only [ATest.pull,Word.map_map]

omit [NormedField L] in
lemma pull_id (t : Test S L α) : t.pull id = t := by simp [ATest.pull]

namespace World
variable [Finite α] [Nonempty α] {W : World S v α}

/-- Semantics of a prepared signal. Stable when changing the
depths of the test. -/
def Output (W : World S v α) (t : Test S L α) (z : Sig S L α) :=
  (∀ x, W.Eval x z) ∧
  W.val t.center z = W.e t.center t.F t.U (W.value t.center t.word) ∧
  ∃ s, Path t.U s ∧ W.Keeps z t.center s ∧ Away s

lemma Output.sub (o : W.Output t z) {V : Set t.F.M} (h : IsCell V) (sub : V ⊆ t.U) :
    W.e t.center t.F V (W.val t.center z) = W.value t.center (t.word.cut t.F V h) := by
  rw [o.2.1,e_smaller h t.window.cell sub,value_cut]

end World

/-- Preparation certificate. Parametricity in the label type and in
the world is key. -/
structure Prep (v : K →+* L) (t : Test S L α) (p : Tape S L α)
    (z : Sig S L α) : Prop where
  physical : Physical p
  owns : Own p z
  spec {β : Type} [Finite β] [Nonempty β] {f : β → α} (hf : Function.Surjective f)
    (W : World S v β) (h : (t.pull f).Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + copy f p) = W.eng.cost W.c W.tape) ∧
    (copy f p ≤ W.tape → W.Output (t.pull f) (signalPull f z))

variable {p : Tape S L α}

lemma Prep.retarget (P : Prep v t p z) (h d) : Prep v (retarget t h d) p z :=
  ⟨P.physical,P.owns,fun hf W g => P.spec hf W g⟩

lemma Prep.copy (P : Prep v t p z) (hf : Function.Surjective f) :
    Prep v (t.pull f) (copy f p) (signalPull f z) := by
  refine ⟨P.physical.copy hf,P.owns.copy hf,?_⟩
  intro γ _ _ g hg W h
  rw [pull_pull] at h
  rw [pull_pull,sig_comp,copy_comp,Apart,used_copy hf]
  exact P.spec (hf.comp hg) W h

open Fence World

lemma prepare [Finite α] [Nonempty α] (v : K →+* L) (t : Test S L α)
    {D} (d : Set.Finite D) :
    ∃ p z, Prep v t p z ∧ Disjoint D (used p) := by
  obtain ⟨i,hi⟩ := t.window.bounded
  obtain ⟨s,a⟩ := path t.window.cell
  have b := a.append (east t.F i.b) (fun k hk => (east_side _ _).mpr (hi hk).2)
  have c := b.append (west t.F i.a) (fun k hk => (west_side _ _).mpr (hi hk).1)
  let J : Job S v α := ⟨t.word,t.center,D,d,0⟩
  obtain ⟨A,-,y,o,h,r⟩ := (Block.first J physical_zero (by simp [J,used_zero])).compile t.word Trial.held
  have ax := Finset.mem_singleton_self (axis t.F t.center h)
  obtain ⟨B,e,z,oz,R⟩ := Block.project o (fun x g =>
    tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax c
  refine ⟨_,_,⟨B.physical,oz,?_⟩,B.fresh⟩
  intro β _ _ f hf W held
  let x : Trial J := ⟨β,f,hf,W,held⟩
  refine ⟨fun d => ?_,fun g => ?_⟩
  · simpa only [show J.seed = 0 by rfl, copy_zero,add_zero] using
      B.free x (Disjoint.mono_left sdiff_subset d)
  have g : x.Has B := g
  have run := R x g
  refine ⟨?_,?_,_,c, run.keeps,_, Finset.mem_insert_self .., neg_lt_zero.mpr i.pos⟩
  · have ev := (run.tapped.on_axis ax).eval
    obtain ⟨w,k⟩ := keeps_insert.mp run.keeps
    intro u
    rcases lt_trichotomy u t.center with h|h|h
    · exact w.left ev h
    · exact h ▸ ev
    · exact (keeps_insert.mp k).1.right ev h
  · exact (run.val ax).trans (congrArg _ (r x (g.down e)).2)

abbrev target (t : Test S L α) := rod (S.core (t.center + t.d)) t.h
abbrev finalTape (t : Test S L α) (z : Sig S L α) : Tape S L α := {Extra.tap z (target t)}

abbrev depth (t : Test S L α) (a b : ℝ) := fun r => (t.h-a)+(t.d-b)*r

abbrev Pass (N : ℝ → Word S L α → ℝ) (t : Test S L α) :=
  Meets (N t.center) t.word t.F t.U (fun r => t.h+t.d*r)

abbrev Near (N : ℝ → Word S L α → ℝ) (t : Test S L α) (a b) :=
  Meets (N t.center) t.word t.F t.U (depth t a b)

abbrev Accept (t : Test S L α) (a b : ℝ) := ∀ k ∈ t.U, 0 ≤ a + b*k.fst

variable [Finite α] [Nonempty α] {W : World S v α}

lemma Prep.here (P : Prep v t p z) (h : t.Held W.c) :
    (Apart W.tape p → W.eng.cost W.c (W.tape + p) = W.eng.cost W.c W.tape) ∧
    (p ≤ W.tape → W.Output t z) := by
  simpa only [sig_id,copy_id,pull_id] using P.spec Function.surjective_id W (by rwa [pull_id])

namespace World

lemma Output.pass (o : W.Output t z) (mem : finalTape t z ≤ W.tape) :
    Pass W.profile t := by
  intro V sub h b hb
  have tap := tap_mem (Multiset.mem_of_le mem (Multiset.mem_singleton_self _))
  rw [target,← site_core t.F] at tap
  rw [profile, ← o.sub h sub]
  refine tap.lower_bound h (o.1 _) b (fun k hk => ?_)
  rw [real_inner_smul_left,t.F.inner_H]
  cash [hb k hk]

/-- Logic-to-price for one final tap. -/
lemma Output.buy (o : W.Output t z) (physical : vars z ⊆ rows S L)
    {a b} (g : Accept t a b) (near : Near W.profile t a b) :
    W.eng.cost W.c (W.tape + finalTape t z) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  obtain ⟨_,p,u,h⟩ := o.2.2
  have base : W.Weak z (S.core (t.center+t.d-b)) (t.h-a) := by
    apply (o.1 _).weak
    rw [← (e_fixed p.cell).mpr (u.band p (o.1 _))]
    refine recover (o.1 t.center) (o.1 _) t.window ?_
    intro V v sub l hl
    rw [o.sub v sub]
    exact near V sub v l fun k hk => by unfold depth; cash [hl k hk]
  obtain ⟨i,e⟩ := charge_info t.window a b
  rw [← site_core t.F] at base
  rw [← e]
  refine Can.install_tap (u.guard.improve (o.1 _) base base _ (.inl h) _ i (charge_nn g) ?_)
    physical
  rw [p.eq]
  intro k hk
  rw [charge,indicator_of_mem hk,real_inner_smul_left,t.F.inner_H,max_self]
  cash

end World
end OAI.NumberTheory.RankCircuits.Virtual
