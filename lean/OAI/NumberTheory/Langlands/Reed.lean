module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PackKit
public import OAI.NumberTheory.Langlands.ScoreCAT
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.HalfOps

import OAI.NumberTheory.Langlands.RankLip.RankLipMetric

/-!
# The sensor pad as a four-leaf program
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage


set_option backward.isDefEq.respectTransparency.types false in
/-- W-only operands. -/
inductive Reed where
  | echo
  | cool
  | warm
deriving Fintype

/-- Operand or sum in the pad program. The program starts with
the code and adds the three reeds, in order. -/
inductive Node where
  | code
  | reed (r : Reed)
  | after (r : Reed)
deriving Fintype

def Reed.before : Reed → Node
  | .echo => .code
  | .cool => .after .echo
  | .warm => .after .cool

namespace Node

abbrev whole := Node.after .warm

@[elab_as_elim]
lemma steps {motive : Node → Prop} (code : motive .code)
    (reed : ∀ r, motive (.reed r))
    (after : ∀ r, motive r.before → motive (.reed r) → motive (.after r)) :
    ∀ n, motive n := by
  let m := after .echo code (reed _)
  let k := after .cool m (reed _)
  rintro (_|r|(_|_|_))
  · exact code
  · exact reed _
  · exact m
  · exact k
  · exact after .warm k (reed _)

end Node

lemma comm {R : Rack} {A : Alphabet} (x y : R.Flag A) : x + y = y + x :=
  Score2.toScore_injective (add_comm x.toScore y.toScore)

variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N]

/-- A choice of sensor pad, standard or coarse, and key. -/
structure Tone (D : L.Sensor N) where
  t : Bool
  key : D.key

namespace Tone

def treble (D : L.Sensor N) : Tone D := ⟨false,D.root⟩

def bass (D : L.Sensor N) : Tone D := ⟨true,D.root⟩

variable {D : L.Sensor N} (a : Tone D) (s : Side) (b : Band)

def reed : Reed → (L.slot s b).Flag D.W
  | .echo => (L.atBand s b).flag (D.echo a.t)
  | .cool => (L.slot s b).play D.cool
  | .warm => (L.slot s b).play D.warm

abbrev code := D.code a.t a.key s b

def q := D.q a.t a.key s b

def note (n : Node) : (L.slot s b).Flag D.carrier :=
  let x := a.q s b
  let w := fun r => (L.slot s b).run (.left _ _) (a.reed s b r)
  match n with
  | .code => x
  | .reed r => w r
  | .after .echo => w .echo + x
  | .after .cool => w .echo + x + w .cool
  | .after .warm => w .echo + x + w .cool + w .warm

lemma note_whole :
    a.note s b .whole = D.pad a.t a.key s b := rfl

lemma note_code : a.note s b .code = a.q s b := rfl

lemma note_reed (r : Reed) :
    a.note s b (.reed r) = (L.slot s b).run (.left _ _) (a.reed s b r) := rfl

lemma note_after (r : Reed) :
    a.note s b (.after r) = a.note s b r.before + a.note s b (.reed r) := by
  cases r
  · exact comm _ _
  · rfl
  · rfl

lemma proj_code (h : L.F.SlotLaw) (i : L.pane s b) :
    ((L.pix s b).proj L.F i).flag (a.q s b) = (L.F.slot _).play (a.code s b i) :=
  (L.pix s b).proj_paint h _ _

variable {b} {K n : ℕ} {F : ℝ} [NeZero n]

lemma centered (h : L.F.SlotLaw) (hd : D.Good K F n)
    (hb : FitsBand F b) (m : Node) :
    L.F.Centered (a.note s b m) := by
  induction m using Node.steps with
  | code =>
      rw [note_code, h.centered_iff_proj (L.pix s b).partition]
      intro i
      change L.F.Centered (((L.pix s b).proj L.F i).flag _)
      rw [a.proj_code s b h]
      exact L.F.centered_play _ _ (hd.localCode s hb a.t a.key i).1
  | reed r =>
      rw [note_reed]; apply Surface.Centered.run
      cases r
      · exact h.centered_reduce _ _ (hd.echoMean a.t)
      · exact L.F.centered_play _ _ hd.coolMean
      · exact L.F.centered_play _ _ hd.warmMean
  | after r x y =>
      rw [note_after]; exact x.add y h

end Tone

/-! ### Reduction of stacked echoes -/

variable {K : Sky} {S : Static} {F : Surface K S} {A B C : Alphabet}

lemma reduce_dist (h : F.SlotLaw) (X : Shape K) (x y : F.board.Flag A) :
    dist ((F.reduce X).flag x) ((F.reduce X).flag y) ≤ dist x y := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [← one_mul (dist x y ^ 2)]
  refine ((F.reduce X).lip A).sq_dist_mapScore2_le zero_le_one ?_ _ _
  intro a b hab
  rw [Beam.lip_apply, Beam.lip_apply, h.rk_reduce, h.rk_reduce, ← mul_sub]
  exact mul_le_mul_of_nonneg_right (Rack.rank_le_one _) (sub_nonneg.mpr (rk_mono hab))

private lemma reduce_inf (h : F.SlotLaw) (X : Shape K) {f : Port A C} {g : Port B C}
    (e : f.Apart g) (x : F.board.Cut A) (y : F.board.Cut B) :
    (F.reduce X).cut (F.board.push f x ⊓ F.board.push g y) =
      (F.reduce X).cut (F.board.push f x) ⊓ (F.reduce X).cut (F.board.push g y) := by
  apply h.eq_of_len
  · exact le_inf ((F.reduce X).monotone inf_le_left) ((F.reduce X).monotone inf_le_right)
  · rw [Beam.cut_push, Beam.cut_push, h.len_eq, h.len_eq]
    apply le_of_eq; apply Side.mass_congr
    filter_upwards [h.occ_indep_reduce e ((F.reduce X).cut x) y,
      h.occ_reduce X (F.board.push f x ⊓ F.board.push g y),
      h.occ_reduce X x] with _ a b c
    rw [a,c,b,h.board_indep e]; ring

private lemma reduce_sup (h : F.SlotLaw) (X : Shape K)
    (a b : F.board.Cut A)
    (e : (F.reduce X).cut (a ⊓ b) = (F.reduce X).cut a ⊓ (F.reduce X).cut b) :
    (F.reduce X).cut (a ⊔ b) = (F.reduce X).cut a ⊔ (F.reduce X).cut b := by
  symm; apply h.eq_of_len
  · exact sup_le ((F.reduce X).monotone le_sup_left) ((F.reduce X).monotone le_sup_right)
  · apply le_of_eq
    apply add_right_cancel (b := F.len ((F.reduce X).cut a ⊓ (F.reduce X).cut b))
    rw [F.len_mod, ← e]
    simp only [h.len_reduce, ← mul_add, rk_sup_add_rk_inf]

lemma reduce_stack (h : F.SlotLaw) (X : Shape K)
    (x : F.board.Flag A) (y : F.board.Flag B) :
    (F.reduce X).flag (stack x y) =
      stack ((F.reduce X).flag x) ((F.reduce X).flag y) := by
  rw [stack, stack, ← Beam.flag_run, ← Beam.flag_run]
  apply Beam.flag_add
  · intro s t; rw [Rack.ge_run, Rack.ge_run]
    exact reduce_inf h X (Port.apart _ _) _ _
  · intro s t; rw [Rack.ge_run, Rack.ge_run]
    exact reduce_sup h X _ _ (reduce_inf h X (Port.apart _ _) _ _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
