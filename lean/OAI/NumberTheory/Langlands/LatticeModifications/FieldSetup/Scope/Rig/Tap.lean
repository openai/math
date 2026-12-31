module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Sun.Vane

/-!
# Star varying one Witt digit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Gale _root_.OAI.NumberTheory.Langlands.Witt Wall
open Classical

abbrev Ball (p : Nat.Primes) := unitBall (K₀ p)
def keycap (p : Nat.Primes) : Ball p → WI p := WittVector.teichmuller p

structure Tap (p : Nat.Primes) (κ : Type) where
  key : κ
  digit : ℕ
  base : Ball p

variable {p : Nat.Primes} {κ : Type}

namespace Tap
variable (t : Tap p κ) (x : κ → WI p)

def formula {A : Type} [CommRing A] (f : WI p →+* A) (b : A) (k : κ) :=
  f (x k) + if k = t.key then (p.val : A)^t.digit * (b - f (keycap p t.base)) else 0

lemma map_formula {A B : Type} [CommRing A] [CommRing B] (f : WI p →+* A) (g : A →+* B)
    (b : A) (k) :
    g (t.formula x f b k) = t.formula x (g.comp f) (g b) k := by
  unfold formula
  split <;> simp

def play (b : Ball p) : κ → WI p := t.formula x (RingHom.id _) (keycap p b)

lemma play_key (b) :
    t.play x b t.key = x t.key + (p.val : WI p)^t.digit * (keycap p b - keycap p t.base) := by
  simp [play,formula]

lemma play_away (b) {k} (h : k ≠ t.key) : t.play x b k = x k := by
  simp [play,formula,h]

lemma play_base : t.play x t.base = x := by
  funext k; simp [play,formula]

lemma formula_le {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    (f : WI p →+* A) (hf : ∀ y, ‖f y‖ ≤ 1) {b : A} {d} (hd : 0 ≤ d)
    (hb : ‖b‖ ≤ Real.exp d) (k) :
    ‖t.formula x f b k‖ ≤ Real.exp d := by
  have hf' (y) : ‖f y‖ ≤ Real.exp d := (hf y).trans (Real.one_le_exp hd)
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le (hf' _) ?_)
  split
  · rw [← map_natCast f,← map_pow]
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans ?_)
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hb (by rw [norm_neg]; exact hf' _))
  · rw [norm_zero]; positivity

end Tap

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    (l : S.Scope p)

def port (X : Sheet p) : WI p →+* (Band l X).WB :=
  (Band l X).note.comp (Band l X).incl.w

lemma wb_port (X : Sheet p) (s : X.Pt) (x) :
    (voice l X s).wb (port l X x) = WB.of x := by
  rw [port,RingHom.comp_apply, Osc.Hom.wb_note,Osc.Hom.w_back]
  rfl

lemma norm_port (X : Sheet p) (x) : ‖port l X x‖ ≤ 1 := by
  let : PerfectRing (Band l X).B l.ground.p := (Band l X).perf
  exact WB.norm_of_le_one _

namespace Tap

variable (t : Tap p κ) (x : κ → WI p)
    {q : Finset (K p)} {L R L' R' : ℝ}
    (g : Sun q t.base L R L' R')

def arc : κ → (Band l g.X).WB :=
  t.formula x (port l g.X) ((Band l g.X).tecla (liftB l g.X g.T))

lemma norm_arc (h : 0 ≤ L') (k) : ‖t.arc l x g k‖ ≤ Real.exp L' :=
  t.formula_le x _ (norm_port l _) h
    (by rw [Osc.norm_tecla]; exact liftB_norm _ _ g.outer) _

lemma wb_arc (s : g.X.Pt) (k) :
    (voice l g.X s).wb (t.arc l x g k) =
      t.formula x WB.of (WB.teich p (s g.T)) k := by
  rw [arc,map_formula,Osc.Hom.wb_tecla,liftB_eval, show
    (voice l g.X s).wb.comp (port l g.X) = WB.of by exact RingHom.ext (wb_port l _ _)]
  rfl

lemma wb_le (s : g.X.Pt) (k) :
    ‖(voice l g.X s).wb (t.arc l x g k)‖ ≤ Real.exp (g.gust s) := by
  rw [wb_arc]
  exact t.formula_le x _ WB.norm_of_le_one (g.gust_nonneg s)
    (by rw [WB.norm_teich]; exact g.norm_gust s) _

lemma wb_play (s : g.X.Pt) (b : Ball p) (e : s g.T = b) (k) :
    (voice l g.X s).wb (t.arc l x g k) = WB.of (t.play x b k) := by
  rw [wb_arc,e,play,map_formula,keycap,WB.of_teichmuller]
  rfl

end Tap
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
