module

public import OAI.NumberTheory.RankCircuits.Virtual.Value
public import OAI.NumberTheory.RankCircuits.Virtual.Pull

/-!
# Compile job and blocks

Changed for OAI.NumberTheory.EllipticRank: allow a seed tape.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β γ : Type} [Field K] {v : K →+* L} {z w : Sig S L α}
  {t u : Tape S L α} {f : β → α} {g : γ → β}

/-- Compilation job: target word at a center; avoid these slots. -/
structure Job (S : Scene) (v : K →+* L) (α : Type) where
  word : Word S L α
  center : ℝ
  avoid : Set (Row S L)
  fin : avoid.Finite
  seed : Tape S L α

/-- Where a block must work: any world holding the target Word. -/
structure Trial (J : Job S v α) where
  β : Type
  [fin : Finite β]
  [ne : Nonempty β]
  f : β → α
  surj : Function.Surjective f
  W : World S v β
  held : (J.word.map f).All (W.c.Holds (S.core J.center))

attribute [instance] Trial.fin Trial.ne

variable {J : Job S v α}

def Trial.after (x : Trial J) (p : Physical t) : Trial J :=
  { x with W := x.W.after (p.copy x.surj) }

/-- Preparation block. -/
structure Block (J : Job S v α) where
  tape : Tape S L α
  physical : Physical tape
  fresh : Disjoint J.avoid (used tape)
  free (x : Trial J) (d : Disjoint (used x.W.tape \ used J.seed) (used tape)) :
    x.W.eng.cost x.W.c (x.W.tape + copy x.f tape) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed)

instance : Preorder (Block J) := .lift Block.tape

def Block.first (J : Job S v α) (p : Physical J.seed)
    (a : Disjoint J.avoid (used J.seed)) : Block J :=
  ⟨J.seed,p,a,fun _ _ => rfl⟩


variable {B C : Block J} {x : Trial J}

def Trial.Has (x : Trial J) (B : Block J) := copy x.f B.tape ≤ x.W.tape

lemma Trial.Has.down (h : x.Has C) (g : B ≤ C) : x.Has B :=
  (copy_mono _ g).trans h

abbrev Block.Owns (B : Block J) := Own B.tape

lemma Block.Owns.up (o : B.Owns z) (g : B ≤ C) : C.Owns z := o.mono g

namespace Block
variable {F : Frame S} {T : Lines F}

/-- Physical recipe extension. -/
lemma extend [Nonempty α] (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (R : Recipe F T) :
    ∃ C, B ≤ C ∧ ∃ r, C.Owns (variableAt r) ∧
      ∀ x : Trial J, x.Has C → x.W.HasRecipe r (signalPull x.f z) R := by
  obtain ⟨r,pr,fr⟩ := (rows_infinite S L).exists_notMem_finite ((J.fin.union (used_fin B.tape)).union (used_fin J.seed))
  obtain ⟨fr,frSeed⟩ := not_or.mp fr
  let t := B.tape + {Extra.split r z (design F R.s)}
  have u : used t = insert r (used B.tape) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr o]
  have phys : Physical t := by rw [Physical,u]; exact insert_subset pr B.physical
  have fresh : Disjoint J.avoid (used t) := by
    rw [u, disjoint_insert_right]; exact ⟨fun h => fr (.inl h), B.fresh⟩
  have free (x : Trial J) (d : Disjoint (used x.W.tape \ used J.seed) (used t)) :
      x.W.eng.cost x.W.c (x.W.tape + copy x.f t) = x.W.eng.cost x.W.c (x.W.tape + copy x.f J.seed) := by
    rw [copy_add,copy_single,← add_assoc]
    rw [u,disjoint_insert_right] at d
    refine Eq.trans ?_ (B.free x d.2)
    let y := x.after B.physical
    have h : y.Has B := (le_add_self : copy x.f B.tape ≤ x.W.tape + _)
    apply ((tap y h).ready R).install ((o.copy y.surj).mono h) r pr
    change r ∉ used (x.W.tape + copy x.f B.tape)
    rw [used_add,used_copy x.surj]
    exact not_or.mpr ⟨fun h => d.1 ⟨h,frSeed⟩,fun m => fr (.inr m)⟩
  refine ⟨⟨t,phys,fresh,free⟩,(le_self_add : B.tape ≤ t),r,?_,fun x h => ?_⟩
  · change vars _ ⊆ used t
    rw [vars_var,u]; simp
  · apply World.exposes_mem
    refine Multiset.mem_of_le (h : copy x.f t ≤ x.W.tape) ?_
    rw [copy_add,copy_single]
    simp [Extra.pull]

open World

variable [Nonempty α] {c h : ℝ}

/-- Uniform physical branch, positive orientation. -/
lemma branch_pos (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {f : Fence F} (hf : 0 ≤ f.b) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : Trial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  obtain ⟨b,R,pr⟩ := promise_error ax (f.loc c)
  obtain ⟨A,ba,s,os,a⟩ := extend o tap R
  let m := spare f c b
  let w := z - variableAt s
  have ow : A.Owns w := (o.up ba).sub os
  have st (x : Trial J) (ha : x.Has A) :
      x.W.Substitute T m (signalPull x.f z) (signalPull x.f w) := by
    rw [map_sub,sig_var]
    exact (a x ha).substitute pr (tap x (ha.down ba))
  have ax' : axis F c h ∈ insert m T := Finset.mem_insert_of_mem ax
  obtain ⟨R',pr'⟩ := promise_exact ax' hf (.inl ⟨b,Finset.mem_insert_self ..⟩)
  obtain ⟨C,ac,r,orr,d⟩ := extend ow (fun x g => (st x g).tapped) R'
  refine ⟨C,ba.trans ac,w-variableAt r,_,(ow.up ac).sub orr,orr, fun x g => ?_⟩
  rw [map_sub,sig_var]
  have u := st x (g.down ac)
  exact u.branch ((d x g).branch pr' u.tapped)

lemma branch (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) (f : Fence F) :
    ∃ C, B ≤ C ∧ ∃ l r, C.Owns l ∧ C.Owns r ∧ ∀ x : Trial J, x.Has C →
      x.W.Branch T c h f (signalPull x.f z) (signalPull x.f l) (signalPull x.f r) := by
  rcases le_total 0 f.b with hn|hn
  · exact branch_pos o tap ax hn
  obtain ⟨C,d,l,r,ol,orr,b⟩ := branch_pos o tap ax (f:=f.flip) (neg_nonneg.mpr hn)
  exact ⟨C,d,r,l,orr,ol,fun x g => (b x g).flip⟩

lemma project (o : B.Owns z)
    (tap : ∀ x : Trial J, x.Has B → x.W.Tapped F (signalPull x.f z) T)
    (ax : axis F c h ∈ T) {U : Set F.M} {s} (p : Path U s) :
    ∃ C, B ≤ C ∧ ∃ w, C.Owns w ∧ ∀ x : Trial J, x.Has C →
      x.W.Run T c h (signalPull x.f z) U s (signalPull x.f w) := by
  induction p with
  | start => exact ⟨B,le_rfl,z,o,fun x g => start_run c h (tap x g)⟩
  | cut p f ok ih =>
    obtain ⟨A,d,v,ov,r⟩ := ih
    obtain ⟨C,e,w,_,ow,-,b⟩ :=
      branch ov (fun x g => (r x g).trail_ok) (trail_mem ax) f
    exact ⟨C,d.trans e,w,ow,fun x g => (r x (g.down e)).cut p ok (b x g)⟩

/-- Compile a subword. -/
lemma compile [Finite α] (B : Block J) (w : Word S L α)
    (held : ∀ x : Trial J, (w.map x.f).All (x.W.c.Holds (S.core c))) :
    ∃ C, B ≤ C ∧ ∃ z, C.Owns z ∧ ∃ h : ℝ, ∀ x : Trial J, x.Has C →
      x.W.Tap (signalPull x.f z) (rod (S.core c) h) ∧
      x.W.val c (signalPull x.f z) = x.W.value c (w.map x.f) := by
  induction w generalizing B with
  | leaf f =>
    obtain ⟨b,-,hb⟩ := leaf_bound f
    obtain ⟨h,hh⟩ := exp_bound b
    refine ⟨B,le_rfl,ofFun f,by simp [Owns,Own,vars_ofFun],h,fun x _ => ?_⟩
    rw [sig_leaf,Word.map]
    have a : x.W.c.Holds (S.core c) (f ∘ x.f) := by simpa [Word.map,Word.All] using held x
    exact ⟨x.W.tap_leaf a (fun i => (hb _).trans hh),(x.W.value_leaf a).symm⟩
  | add w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y+z,(o.up e).add p,min a b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_add,Word.map,value_add,t.eval.val_add t'.eval,v,v']
    exact ⟨(t.lower (min_le_left ..)).add (t'.lower (min_le_right ..)),rfl⟩
  | mul w w' i j =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B (fun x => (held x).1)
    obtain ⟨C,e,z,p,b,s⟩ := j A (fun x => (held x).2)
    refine ⟨C,d.trans e,y*z,(o.up e).mul p,a+b,fun x g => ?_⟩
    obtain ⟨t,v⟩ := r x (g.down e)
    obtain ⟨t',v'⟩ := s x g
    rw [map_mul,Word.map,value_mul,t.eval.val_mul t'.eval,v,v']
    exact ⟨t.mul_rod t',rfl⟩
  | cut F U h w i =>
    simp only [Word.map,Word.All] at held
    obtain ⟨A,d,y,o,a,r⟩ := i B held
    obtain ⟨s,p⟩ := path h
    have ax := Finset.mem_singleton_self (axis F c a)
    obtain ⟨C,e,z,oz,R⟩ := project o (fun x g =>
      tapped_singleton.mpr (by rw [plot_axis]; exact (r x g).1)) ax p
    refine ⟨C,d.trans e,z,oz,a,fun x g => ⟨(R x g).tapped.on_axis ax,?_⟩⟩
    rw [Word.map,value_cut,(R x g).val ax,(r x (g.down e)).2]

end Block
end OAI.NumberTheory.RankCircuits.Virtual
