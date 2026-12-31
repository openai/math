module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Bank
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Traverse
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen
import OAI.NumberTheory.Langlands.ULPlan.TotalJump
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape.CassetteAPI

/-!
# Latch: candidate cut from a ridge and a Note
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge

open PIT Supply Cube Filter
open scoped Ac

variable {I : Type} {M : Machine I} {n : ℕ}
variable [Serre.Available.{0}]

section
variable {a b c : Batch M.N} {U : UFrame I} {p : Lamps M}

abbrev Seated (U : UFrame I) (p : Lamps M) (a : Batch M.N) :=
  (plank U p).ok (glow p a)

lemma meal_seq (hb : Seated U p b) (f : Tape M a b) (g : Tape M b c) :
    mealMap U p (f.seq g) = mealMap U p f ≫ₐ mealMap U p g := by
  unfold mealMap
  rw [ULPlan.totalMap_seq _ _ _ _ _ _ (fun _ _ => hb)]
  apply ULPlan.totalMap_congr
  exact .of_forall fun i => by
    change (p i).eye.map ((f.seq g).fire i) = _
    rw [Tape.fire_seq, Bench.Eye.map_seq]
    rfl

lemma meal_id (U : UFrame I) (p : Lamps M) (a) :
    mealMap U p (Tape.id M a) = aid _ := by
  unfold mealMap
  refine Eq.trans (ULPlan.totalMap_congr _ ?_) (ULPlan.totalMap_aid ..)
  exact .of_forall fun i => by
    change (p i).eye.map ((Tape.id M a).fire i) = _
    rw [Tape.fire_id, Bench.Eye.map_aid]

lemma meal_same (p : Lamps M) {f g : Tape M a b} (h : f.Same U g) :
    mealMap U p f = mealMap U p g :=
  ULPlan.totalMap_congr _ (h.fire.mono fun i hi => congrArg (p i).eye.map hi)

lemma meal_cancel (hb : Seated U p b) {f : Tape M a b} {g : Tape M b a}
    (e : (f.seq g).Same U (.id _ _)) :
    mealMap U p f ≫ₐ mealMap U p g = aid _ := by
  rw [← meal_seq hb, meal_same p e, meal_id]

lemma Withdraws.iso {f : Tape M a b} (w : Withdraws U f)
    (ha : Seated U p a) (hb : Seated U p b) :
    (mealMap U p f).IsIso := by
  obtain ⟨g, h, k⟩ := w
  exact ⟨_, meal_cancel hb h, meal_cancel ha k⟩
end

variable {s : Station I} {φ : Flight M n} {m : I → Marker} {a : Batch M.N}
variable {x w : Qty} {y : I → Qty} {c : ℝ}
variable {v : Viewer M} {Z : Type} {r : Recipe s.U v.lamp Z} {d : Note φ}
variable {vol : Qty → ℝ} {lo hi : Qty → Prop} {allow : Permit M}

def latch {U : UFrame I} (v : Viewer M) (r : Recipe U v.lamp Z)
    (x w : Qty) (d : Note φ) (a) (z : Z) : Sb (meal U v.lamp a) :=
  screen (fun e => mealMap U v.lamp (tap v d a e))
    (fun e => r.k (x+w) (a.mul (φ.load e.1)) z)

lemma Sends.withdraws {p : Lamps M} {r : Recipe s.U p Z}
    (send : Sends s lo r) (worth : Worthy s p vol) {b}
    (hx : lo x) (ha : Swell M s x a y m c) (hb : Swell M s x b y m c)
    {f : Tape M a b} (w : Withdraws s.U f) (z) :
    (mealMap s.U p f).push (r.k x a z) = r.k x b z := by
  have yy : ∀ᶠ i in s.U.f, y i ≤ y i := .of_forall fun _ => le_rfl
  obtain ⟨g, _, e⟩ := w
  refine le_antisymm (send hx ha hx hb le_rfl yy f z) ?_
  have t := (mealMap s.U p f).push_mono (send hx hb hx ha le_rfl yy g z)
  rwa [← Mor.seq_push, meal_cancel (worth.fits ha) e, Mor.aid_push] at t

lemma push_latch (worth : Worthy s v.lamp vol)
    (ha : Swell M s x a y m c)
    (h : φ.Valid s w) (fa : Fits s φ m a) (wd : Withdraws s.U d) (z) :
    (mealMap s.U v.lamp (enter d a)).push (latch v r x w d a z) =
      screen (fun e => mealMap s.U v.lamp (egress v φ a e))
        (fun e => r.k (x+w) (a.mul (φ.load e.1)) z) := by
  have b := worth.fits (swell_bottom h ha fa)
  have i := (wd.enter a).iso (worth.fits ha) b
  simp_rw [latch, tap, meal_seq b]
  rw [← pull_screen, i.epic.push_pull]

lemma latch_eq (worth : Worthy s v.lamp vol)
    (send : Sends s lo r) (rule : Rule s v lo hi allow r)
    (hx : lo x) (ha : Swell M s x a y m c)
    (h : φ.Valid s w) (ok : allow w φ) (up : hi (x+w))
    (fa : Fits s φ m a) (wd : Withdraws s.U d) (z) :
    latch v r x w d a z = r.k x a z := by
  have b := swell_bottom h ha fa
  have i := (wd.enter a).iso (worth.fits ha) (worth.fits b)
  apply i.monic.push_injective
  rw [push_latch worth ha h fa wd, send.withdraws worth hx ha b (wd.enter a)]
  exact (rule hx ha h ok up fa z).symm

variable {x' : Qty} {b : Batch M.N} {y' : I → Qty} {m' : I → Marker} {c' : ℝ}
variable {r₁ r₂ : Region M} {f : Tape M a b}

lemma tap_square (h : φ.Valid s w)
    (hf : f.Uses s.U r₁) (hd : d.Uses s.U r₂)
    (dis : ∀ᶠ i in s.U.f, Disjoint (r₁ i) (r₂ i))
    (e : Exit n)
    (ha : Seated s.U v.lamp (a.mul (φ.load e.1))) (hb : Seated s.U v.lamp b) :
    mealMap s.U v.lamp f ≫ₐ mealMap s.U v.lamp (tap v d b e) =
      mealMap s.U v.lamp (tap v d a e) ≫ₐ mealMap s.U v.lamp (f.wr _) := by
  rw [← meal_seq hb, ← meal_seq ha]
  exact meal_same _ (tap_natural h hf hd dis v e)

lemma latch_sends (worth : Worthy s v.lamp vol) (send : Sends s hi r)
    (h : φ.Valid s w)
    (up : hi (x+w)) (ha : Swell M s x a y m c) (fa : Fits s φ m a)
    (up' : hi (x'+w)) (hb : Swell M s x' b y' m' c') (fb : Fits s φ m' b)
    (xx : x ≤ x') (yy : ∀ᶠ i in s.U.f, y i ≤ y' i)
    (hf : f.Uses s.U r₁) (hd : d.Uses s.U r₂)
    (dis : ∀ᶠ i in s.U.f, Disjoint (r₁ i) (r₂ i)) (z) :
    (mealMap s.U v.lamp f).push (latch v r x w d a z) ≤ latch v r x' w d b z := by
  exact push_screen_le
    (fun _ => mealMap _ _ (f.wr _))
    (fun e => tap_square h hf hd dis e (worth.fits (swell_exit h ha fa e)) (worth.fits hb))
    (fun e => send up (swell_exit h ha fa e) up' (swell_exit h hb fb e)
      (fun i => add_le_add (xx i) le_rfl) (yy.mono fun _ le i => add_le_add (le i) le_rfl) _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge
