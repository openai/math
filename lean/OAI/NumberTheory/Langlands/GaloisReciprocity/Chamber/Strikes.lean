module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Console
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Comb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Music
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Debit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Hum
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scene.Sound.SceneOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Screen.AdjoinPair

/-!
# Tag pairs on stage with a fresh marker

With `seed` the newly appended static base and `hit` its stage
movement under a kick, the displaced plus-tag has low debit (against
the static minus-tag) when the hit is short. This also bounds

* the debit for a nearby tag (paid at scale of a backdrop distance),
* the fall for that nearby tag (paid at unit scale).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch

lemma dist_one {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
    {x : Score2 L} (h : x.pair x = 1) : dist x 0 = 1 := by
  rw [← Real.sqrt_sq dist_nonneg, Score2.dist_eq,
    Score2.toScore_zero, Score.d2_zero_sq, h, Real.sqrt_one]

structure Tambour (S : Static) (B : Alphabet) where
  seed : S.Flag B
  plus : S.Flag B
  minus : S.Flag B

namespace Tambour
variable {S : Static} {A B : Alphabet}
variable (r : Tambour S B)

structure Good : Prop where
  hi : Hum r.plus 1
  lo : Hum r.minus 1
  opp : r.plus + r.minus = 0
  level : r.seed.pair r.plus + r.seed.pair r.minus = 0

abbrev Kick (A B : Alphabet) := (A.prod B).Gate (A.prod B)

def sparkle (k : Kick A B) : S.Flag (A.prod B) :=
  S.run k.port (S.run (.right _ _) r.plus)

def ice : S.Flag (A.prod B) := S.run (.right _ _) r.minus

def Opp (k : Kick A B) := r.sparkle k + r.ice = 0

lemma Good.opp_of_fixed {r : Tambour S B} (h : r.Good)
    (k : Kick A B) (f : S.run k.port r.ice = r.ice) : r.Opp k := by
  rw [Opp, sparkle, ← f, ice, ← Rack.run_add, ← Rack.run_add,
    h.opp, Rack.run_zero, Rack.run_zero]

section
variable {ι : Type} [Fintype ι]
variable (X : Stage S ι A) (k : ι → Kick A B)

def note := X.draw (r.sparkle ∘ k)
def low := X.play (r.ice (A := A))

def bill := debit (X.base r.seed) (r.note X k) (r.low X)
def dim := fall (X.base r.seed) (r.note X k) (r.low X)

namespace Good
variable {r X}
variable (h : r.Good) (sx : X.Sound) (u : X.rank = 1)

omit [Fintype ι] in
lemma low_eq : r.low X = X.adjoin 0 r.minus := by
  rw [low, ice, Screen.zero_adjoin, Screen.play_run]

include sx in
lemma note_eq : r.note X k = X.act k (X.adjoin 0 r.plus) := by
  rw [Screen.zero_adjoin, ← Screen.play_run, ← sx.draw_const, sx.act_draw]
  rfl

include sx in
lemma opp_note (ho : ∀ i, r.Opp (k i)) :
    r.note X k + r.low X = 0 := by
  rw [note, low, ← sx.draw_const, ← sx.draw_add, ← sx.draw_zero]
  exact congrArg _ (funext ho)

include h u

omit [Fintype ι] in
lemma low_self : (r.low X).pair (r.low X) = 1 := by
  rw [low, ice, Screen.pair_play, u, one_mul, Rack.pair_run, h.lo.pair_self]

omit [Fintype ι] in
lemma low_base : (X.base r.seed).pair (r.low X) = r.seed.pair r.minus := by
  rw [low_eq, Stage.base, Screen.pair_adjoin, u, h.lo.mean]
  simp

lemma bill_eq : r.bill X k = X.cost r.seed (r.sparkle ∘ k) - r.seed.pair r.minus := by
  rw [bill, debit, h.low_base u]
  rfl

lemma dim_eq : r.dim X k = X.cost r.seed (r.sparkle ∘ k) -
    X.cost (r.seed + r.minus) (r.sparkle ∘ k) + 1 := by
  rw [dim, fall_eq, h.low_self u, note, Stage.cost, Stage.cost, low_eq,
    Stage.base, Stage.base, ← Screen.adjoin_add, add_zero]
  ring

include sx

lemma note_self : (r.note X k).pair (r.note X k) = 1 := by
  rw [note_eq k sx, sx.pair_act, Screen.zero_adjoin, Rack.pair_run, Screen.pair_play,
    u, one_mul, h.hi.pair_self]

lemma bill_le : r.bill X k ≤ X.motion r.seed k := by
  have yy : (X.act k (X.base r.seed)).pair (r.note X k) =
      -(X.base r.seed).pair (r.low X) := by
    rw [note_eq k sx, sx.pair_act, h.low_base u,
      Stage.base, Screen.pair_adjoin, u, h.hi.mean]
    simpa using eq_neg_of_add_eq_zero_left h.level
  have d : dist (r.note X k) 0 = 1 := dist_one (h.note_self k sx u)
  simpa [d, bill, Stage.motion] using debit_swap _ _ _ _ yy

variable {k} {l : ι → Kick A B}
variable {v : S.Flag A}

abbrev blank (v : S.Flag A) : S.Flag (A.prod B) := S.run (.left _ _) v

omit h u in
lemma baseline (fix : ∀ i, S.run (k i).port (blank (B := B) v) = blank v) :
    (X.play (blank (B := B) v)).pair (r.note X k) =
      (X.play (blank (B := B) v)).pair (X.adjoin (0 : X.Flag A) r.plus) := by
  have e : X.act k (X.play (blank (B := B) v)) = X.play (blank (B := B) v) := by
    rw [← sx.draw_const, sx.act_draw]
    exact congrArg _ (funext fix)
  rw [note_eq k sx]
  nth_rw 1 [← e]
  exact sx.pair_act _ _ _

omit h sx [Fintype ι] in
lemma baseline_dist (v : S.Flag A) :
    dist (X.base r.seed) (X.play (blank (B := B) v)) ≤
      dist X.point (X.play v) + dist r.seed 0 := by
  rw [blank, Screen.play_run, ← Screen.adjoin_zero, Stage.base]
  apply (dist_triangle _ (X.adjoin (X.play v) r.seed) _).trans
  rw [Screen.dist_adjoin_left, Screen.dist_adjoin_right, u, one_mul]

lemma compare (fk : ∀ i, S.run (k i).port (blank v) = blank v)
    (fl : ∀ i, S.run (l i).port (blank v) = blank v)
    (opp : ∀ i, r.Opp (l i))
    {t δ} (pay : X.motion r.seed l ≤ t)
    (pos : 0 ≤ δ)
    (close : ∀ i, dist (r.sparkle (k i)) (r.sparkle (l i)) ≤ δ) :
    r.bill X k ≤ t + (dist X.point (X.play v) + dist r.seed 0) * δ ∧
      r.dim X k ≤ t + δ := by
  have paid := (h.bill_le l sx u).trans pay
  have d : dist (r.note X k) (r.note X l) ≤ δ :=
    sx.dist_draw_le _ _ pos (fun i _ => close i)
  constructor
  · rw [bill]
    refine (debit_compare _ _ _ _ _ ((baseline sx fk).trans (baseline sx fl).symm)).trans ?_
    exact add_le_add paid (mul_le_mul (baseline_dist u v) d dist_nonneg (by positivity))
  · rw [dim]
    refine (fall_compare _ _ _ _ (opp_note _ sx opp)).trans ?_
    rw [dist_one (h.low_self u), one_mul]
    exact add_le_add paid d

end Good
end

end Tambour
end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

/-!
# Thermal strikes

Low strike: heat on the fresh marker, kicked by a pluck (row).
High strike: cool there, kicked by tap (column).
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch
variable {S : Static} {A Y B : Alphabet}

section
variable {X W Z : Type} {c : ℝ}

namespace Copies

lemma symm {f : X → W} {g : X → Z} (h : Copies c f g) : Copies c g f := by
  obtain ⟨C,cf,m,b,e⟩ := h
  exact ⟨C,cf,m,b,fun x y e' => (e x y e').symm⟩

lemma teaches {f : X → W} {g : X → Z} (h : Copies c f g) : Teaches c f g := by
  obtain ⟨C,cf,m,b,e⟩ := h
  exact ⟨C,cf,m,b,fun x y e' => (e x y e').mp⟩

end Copies

lemma Few.comp {f : W → Z} (h : Few c f) (g : X → W) :
    Few c (f ∘ g) := by
  obtain ⟨C,cf,m,b,e⟩ := h
  exact ⟨C,cf,m ∘ g,b,fun _ _ => e _ _⟩

lemma Few.copies [AddCommGroup W] {f g : X → W} (h : Few c (fun x => f x - g x)) :
    Copies c f g := by
  obtain ⟨C,cf,m,b,e⟩ := h
  refine ⟨C,cf,m,b,fun x y he => ?_⟩
  rw [← sub_eq_zero, sub_eq_sub_iff_sub_eq_sub.mp (e x y he), sub_eq_zero]

end

namespace Thermal

lemma Bound.copies {T : Thermal S} (b : T.Bound) (p : Port Y A) (q : Port B A) {t}
    (h : Copies t p.get q.get) :
    dist (T.tag p 1) (T.tag q 1)^2 ≤ 4 * T.rate * t :=
  b _ _ h.teaches h.symm.teaches

variable (T : Thermal S)

def polarity : Side → ℝ | .low => 1 | .high => -1

def drum (d : S.Flag B) (q : Side) : Tambour S B :=
  ⟨d, T.heat B (polarity q), T.heat B (-polarity q)⟩

lemma restore_pair (d : S.Flag B)
    (f : ∀ t, d + T.heat B t + T.heat B (-t) = d)
    (t) : d.pair (T.heat B t) + d.pair (T.heat B (-t)) = 0 := by
  let r := debit d (T.heat B t) (T.heat B (-t))
  have opp : T.heat B t + T.heat B (-t) = 0 := by rw [T.add, add_neg_cancel, T.zero]
  have rz : r = 0 := by
    by_contra n
    have p : 0 < r := lt_of_le_of_ne (debit_pos _ _ _ opp) (Ne.symm n)
    let x := (dist d 0 ^ 2 + 1) / r
    have xp : 0 ≤ x := by dsimp [x]; positivity
    have h := cycle_energy d _ _ opp xp
    rw [cycle, T.scale_heat _ _ xp, T.scale_heat _ _ xp, mul_neg, f] at h
    change 2*x*r ≤ _ at h
    rw [mul_assoc, show x*r = _ from div_mul_cancel₀ _ p.ne'] at h
    linarith [sq_nonneg (dist d 0)]
  unfold r debit at rz
  linarith

lemma drum_good (d : S.Flag B) (q : Side)
    (m : T.mass B = 1) (f : ∀ t, d + T.heat B t + T.heat B (-t) = d) :
    (T.drum d q).Good := by
  unfold drum
  constructor
  · simpa [m, show (polarity q)^2 = 1 by cases q <;> simp [polarity]]
      using T.hum_heat B (polarity q)
  · simpa [m, show (polarity q)^2 = 1 by cases q <;> simp [polarity]]
      using T.hum_heat B (-polarity q)
  · simp [T.add, T.zero]
  · exact T.restore_pair d f _

variable (d : S.Flag B)

lemma drum_sparkle (q : Side) (k : Tambour.Kick A B) :
    (T.drum d q).sparkle k = T.tag (target k) (polarity q) :=
  (S.run_trans ..).symm

lemma drum_ice (q : Side) :
    (T.drum d q).ice = T.tag (Port.right A B) (-polarity q) := rfl

variable (p : Port Y A)
section
variable [AddCommGroup B]

lemma stock_pluck (r : Y → B) :
    (stock (pluck p r)).get = (Port.left A B).get := by
  funext x
  change ((pluck p r).symm x).1 = x.1
  rw [pluck_symm]

lemma pluck_cold (r : Y → B) {t} (ht : 0 ≤ t) :
    T.tag (target (pluck p r)) (-t) = T.tag (.right A B) (-t) := by
  change _ = T.tag (target (.refl _)) (-t)
  rw [← T.stock_cold, ← T.stock_cold, T.tag_get _ _ ht (stock_pluck p r)]
  rfl

lemma drum_pluck (r : Y → B) : (T.drum d .low).Opp (pluck p r) := by
  rw [Tambour.Opp, drum_sparkle, drum_ice, polarity, ← T.pluck_cold p r zero_le_one,
    T.add_tag, add_neg_cancel, T.tag_zero]

lemma get_target_pluck (r : Y → B) (x) :
    (target (pluck p r)).get x = x.2 + r (p.get x.1) := by
  change ((pluck p r).symm x).2 = _
  rw [pluck_symm]

lemma Bound.pluck {T : Thermal S} (b : T.Bound)
    (r f : Y → B) {c} (few : Few c (fun y => r y - f y)) :
    dist ((T.drum d .low).sparkle (pluck p r)) ((T.drum d .low).sparkle (pluck p f)) ^ 2 ≤
      4 * T.rate * c := by
  rw [drum_sparkle, drum_sparkle]
  apply b.copies
  apply Few.copies
  simp only [get_target_pluck, add_sub_add_left_eq_sub]
  exact few.comp (fun x : A.prod B => p.get x.1)

end

section
variable [AddCommGroup Y]

lemma tap_hot (r : B → Y) {t} (ht : 0 ≤ t) :
    T.tag (target (tap p r)) t = T.tag (.right A B) t :=
  T.tag_get _ _ ht rfl

lemma drum_tap (r : B → Y) : (T.drum d .high).Opp (tap p r) := by
  rw [Tambour.Opp, drum_sparkle, drum_ice, polarity, neg_neg, ← T.tap_hot p r zero_le_one,
    T.add_tag, neg_add_cancel, T.tag_zero]

lemma stock_tap (r f : B → Y) (x) :
    (stock (tap p f)).get x = p.put ((stock (tap p r)).get x)
      (p.get ((stock (tap p r)).get x) - (r x.2 - f x.2)) := by
  have e (c) : (stock (tap p c)).get x = p.put x.1 (p.get x.1 + c x.2) := rfl
  rw [e,e]
  simp
  rw [add_sub_assoc, sub_sub_self]

lemma Bound.tap {T : Thermal S} (b : T.Bound)
    (r f : B → Y) {c} (few : Few c (fun z => r z - f z)) :
    dist ((T.drum d .high).sparkle (tap p r)) ((T.drum d .high).sparkle (tap p f)) ^ 2 ≤
      4 * T.rate * c := by
  rw [drum_sparkle, drum_sparkle, polarity]
  refine (pow_le_pow_left₀ dist_nonneg (T.target_dist _ _ 1) _).trans ?_
  apply b.copies
  obtain ⟨C,cf,m,a,e⟩ := few
  refine ⟨C,cf,fun x => m x.2,a,fun x y h => ?_⟩
  have e₁ : r x.2 - f x.2 = r y.2 - f y.2 := e _ _ h
  have e₂ : f x.2 - r x.2 = f y.2 - r y.2 := by rw [← neg_sub, e₁, neg_sub]
  constructor
  · intro he
    rw [stock_tap p r f x, stock_tap p r f y, he, e₁]
  · intro he
    rw [stock_tap p f r x, stock_tap p f r y, he, e₂]

end
end Thermal

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
