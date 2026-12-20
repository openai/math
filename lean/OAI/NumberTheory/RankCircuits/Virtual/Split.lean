module

public import OAI.NumberTheory.RankCircuits.Virtual.SplitPoint

/-!
# The binary split lemma
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] [Finite α] [Nonempty α] {v : K →+* L} {W : World S v α}
  {z w : Sig S L α}

namespace World

variable {F : Frame S} {T V : Lines F} {p m : Line F.M} {x y h a : ℝ}

lemma Tapped.sub (hz : W.Tapped F z T) (hw : W.Tapped F w T) : W.Tapped F (z-w) T :=
  fun _ hp => (hz _ hp).sub (hw _ hp)

lemma tapped_insert :
    W.Tapped F z (insert p T) ↔ W.Tap z (plot F p) ∧ W.Tapped F z T := by simp [Tapped]

lemma tapped_union :
    W.Tapped F z (T ∪ V) ↔ W.Tapped F z T ∧ W.Tapped F z V := by simp [Tapped,or_imp,forall_and]

lemma tapped_singleton :
    W.Tapped F z {p} ↔ W.Tap z (plot F p) := by simp [Tapped]

lemma Tapped.on_axis (hz : W.Tapped F z T) (h : axis F x a ∈ T) :
    W.Tap z (rod (S.core x) a) := plot_axis F x a ▸ hz _ h

lemma Tapped.with_axis (hz : W.Tapped F z T) (h : W.Tap z (rod (S.core x) a)) :
    W.Tapped F z (Insert.insert (Virtual.axis F x a) T) :=
  hz.insert (by rwa [plot_axis])

variable {r : Row S L} {R : Recipe F T} {d : ℕ → ℝ}

abbrev HasRecipe (W : World S v α) (r z) (R : Recipe F T) :=
  W.Exposes r z (design F R.s)

lemma Tapped.recipe (hz : W.Tapped F z T) (R : Recipe F T) :
    ∃ r, W.HasRecipe r z R := (hz.ready R).get


lemma HasRecipe.tapped (hr : W.HasRecipe r z R)
    (pr : Promise V d m R) (hd : ∀ n, 0 ≤ d n) :
    W.Tapped F (variableAt r) V := by
  intro p hp
  exact hr.row_line ((pr.row p hp).mono fun n hu => hu.weaken ⟨rfl,le_add_of_nonneg_right (hd n)⟩)

/-- Removing an error: taps preserved, new line, and same values. -/
structure Substitute (W : World S v α) (T : Lines F) (p : Line F.M) (z w : Sig S L α) : Prop where
  tapped : W.Tapped F w (insert p T)
  val {y a : ℝ} : axis F y a ∈ T → W.val y w = W.val y z

lemma HasRecipe.substitute (hr : W.HasRecipe r z R) (pr : Promise T (fun n => n) m R)
    (hz : W.Tapped F z T) : W.Substitute T m z (z - variableAt r) := by
  have hv := hr.tapped pr (fun _ => Nat.cast_nonneg _)
  refine ⟨(hz.sub hv).insert (hr.lo_line pr.lo), fun {y a} ha => ?_⟩
  have he := (hv.on_axis ha).eval
  rw [(hz.on_axis ha).eval.val_sub he]
  apply sub_eq_self.mpr
  apply he.zero_iff.mpr
  intro b
  rw [← plot_axis F]
  apply hr.row_line
  filter_upwards [pr.row _ ha,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (b-a))]
    with n h hn
  exact h.weaken ⟨rfl,by change b ≤ a+n; cash⟩


/-- Splitting outcome; pieces sum up to error. -/
structure Branch (W : World S v α) (T : Lines F) (x h : ℝ) (f : Fence F)
    (z l r : Sig S L α) : Prop where
  left : W.Tapped F l T
  left_line : W.Tap l (plot F (f.line x (h-2)))
  right : W.Tapped F r T
  right_line : W.Tap r (plot F (f.flip.line x (h-2)))
  add {y a : ℝ} : axis F y a ∈ T → W.val y l + W.val y r = W.val y z

variable {f : Fence F}

lemma HasRecipe.branch (hr : W.HasRecipe r z R)
    (pr : Promise (insert (f.flip.line x (h-2)) T) (fun _ => 0) (f.line x (h-2)) R)
    (hz : W.Tapped F z T) : W.Branch T x h f z (z-variableAt r) (variableAt r) := by
  obtain ⟨ha,hb⟩ := tapped_insert.mp (hr.tapped pr (fun _ => le_rfl))
  exact ⟨hz.sub hb,hr.lo_line pr.lo,hb,ha,fun g => by
    rw [(hz.on_axis g).eval.val_sub (hb.on_axis g).eval, sub_add_cancel]⟩

lemma split_exact (hz : W.Tapped F z T) (hc : axis F x h ∈ T)
    (hf : 0 ≤ f.b) (ok : Allowed T x h f) :
    ∃ l r, W.Branch T x h f z l r ∧ z = l+r := by
  obtain ⟨R,pr⟩ := promise_exact hc hf ok
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨_,_,hr.branch pr hz,(sub_add_cancel ..).symm⟩

abbrev spare (f : Fence F) (x : ℝ) (b : ℕ → ℝ) : Line F.M := fun n => ⟨f.loc x n,b n⟩

lemma substitute (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ b w, W.Substitute T (spare f x b) z w := by
  obtain ⟨b,R,pr⟩ := promise_error hc (f.loc x)
  obtain ⟨r,hr⟩ := hz.recipe R
  exact ⟨b,_,hr.substitute pr hz⟩

section
variable {l r : Sig S L α}

lemma Substitute.branch (s : W.Substitute T m z w)
    (b : W.Branch (insert m T) x h f w l r) : W.Branch T x h f z l r :=
  ⟨(tapped_insert.mp b.left).2,b.left_line,(tapped_insert.mp b.right).2,b.right_line,
    fun g => (b.add (Finset.mem_insert_of_mem g)).trans (s.val g)⟩

lemma Branch.left_steep (b : W.Branch T x h f z l r) : W.Steep l x f := ⟨_,b.left_line⟩
lemma Branch.right_steep (b : W.Branch T x h f z l r) : W.Steep r x f.flip := ⟨_,b.right_line⟩

lemma Branch.flip (b : W.Branch T x h f.flip z l r) : W.Branch T x h f z r l :=
  ⟨b.right,by simpa using b.right_line,b.left,b.left_line,fun g => (add_comm ..).trans (b.add g)⟩
end
lemma split_pos (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (hf : 0 ≤ f.b) :
    ∃ l r, W.Branch T x h f z l r := by
  obtain ⟨a,w,s⟩ := substitute hz hc f
  obtain ⟨l,r,b,-⟩ := split_exact s.tapped (Finset.mem_insert_of_mem hc) hf
    (.inl ⟨a,Finset.mem_insert_self ..⟩)
  exact ⟨l,r,s.branch b⟩

/-- **Binary split** in a world. -/
lemma split (hz : W.Tapped F z T) (hc : axis F x h ∈ T) (f : Fence F) :
    ∃ l r, W.Branch T x h f z l r := by
  rcases le_total 0 f.b with hf|hf
  · exact split_pos hz hc hf
  obtain ⟨l,r,b⟩ := split_pos hz hc (show 0 ≤ f.flip.b from neg_nonneg.mpr hf)
  exact ⟨_,_,b.flip⟩

end World
end OAI.NumberTheory.RankCircuits.Virtual
