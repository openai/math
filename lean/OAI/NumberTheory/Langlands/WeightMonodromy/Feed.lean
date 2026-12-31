module

public import OAI.NumberTheory.Langlands.EN.Errors
public import OAI.NumberTheory.Langlands.EN.LowAll

/-!
# Feeding values into an emitter

Utilities for working directly with nonnegative emitters and pullback,
mostly order facts. In particular we need the *loss* inequality: the loss
of rank under feeding a fixed value is monotone in the emitter. And the
*split* formula: in the case of a quotient map, feeding is padding with
zero, after coordinating by any section.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Feed

open EN ALab Lab

variable {K : LabelKit} {G : Geo K}
variable {A B C : ALab K} {X : Lab K} {x : State G X}

lemma c_le_low [Control G] {e : Em G A} {t} (h : Em.c G A t ≤ e) :
    LowAll e.state t :=
  Low.all h

lemma nonneg_low [Control G] {e : Em G A} (h : 0 ≤ e) :
    LowAll e.state 0 :=
  c_le_low ((Em.c_zero ..).le.trans h)

lemma anchor_low (t) : LowAll (anchor G X t) t :=
  fun _ _ => low_anchor _ _ _ le_rfl

lemma low_mono {t s : ℝ} (h : LowAll x t) (hs : s ≤ t) : LowAll x s :=
  fun B f => (h B f).mono hs

lemma warm_low {s t : ℝ} (h : LowAll x s) : LowAll (warm x t) (s+t) :=
  fun B f => (h B f).warm _

lemma emit_const [Control G] (e : Em G A) (a : A) : Emit A (.const _ _ a) x e.state := by
  obtain ⟨l,u,h⟩ := e.capped
  have hf : Low A (.const _ _ (0:A)) x u := emit_zero ..
  exact (hf.comp _ (.const _ _ a)).emit_of h.high le_rfl

lemma order [Control G] {e y : Em G A} (hy : 0 ≤ y) :
    e ≤ y ↔ ∀ {X} (x : State G X) (g : Map X A.lab), LowAll x 0 →
      Emit A g x y.state → Emit A g x e.state :=
  ⟨fun h _ _ _ _ emits => emits.trans_id h, fun h => h _ _ (nonneg_low hy) y.emits⟩

lemma eq [Control G] {e y : Em G A} (he : 0 ≤ e) (hy : 0 ≤ y)
    (h : ∀ {X} (x : State G X) (g : Map X A.lab), LowAll x 0 →
      (Emit A g x e.state ↔ Emit A g x y.state)) : e = y :=
  le_antisymm ((order hy).mpr fun x g l => (h x g l).mpr)
    ((order he).mpr fun x g l => (h x g l).mp)

/-- Default null system from the geometry (for feeding exact homomorphisms). -/
def errors (G : Geo K) : Nulls K where
  null A := rate G A.lab = 0
  unit := rate_unit G
  prod h k := (rate_prod ..).trans (add_eq_zero_iff_eq_neg.mpr (by rw [h,k,neg_zero]))

theorem ok : RatesOK G (errors G) := fun _ => id

variable [EmErrorTheorem] [Control G] [Split G]
variable {N : Nulls K} (r : RatesOK G N)

/-- Feed a value into the emitter, with floor zero. -/
def val (f : Approx N A B) (y : Em G B) : Em G A :=
  y.pull r f 0

/-- Feed an additive map. -/
def exactVal (f : A.Hom B) : Em G B → Em G A := val ok (.exact _ f)

variable (f : Approx N A B)

lemma nonneg (y : Em G B) : 0 ≤ val r f y := by
  rw [← Em.c_zero]
  exact Em.le_pull ..

lemma emit_val_iff {y : Em G B} (g : Map X A.lab) (hx : LowAll x 0) :
    Emit A g x (val r f y).state ↔ Emit B (f.toMap.comp g) x y.state :=
  (Em.emit_pull_iff ..).trans (and_iff_right (hx _ _))

lemma le_iff {e : Em G A} {y : Em G B} (he : 0 ≤ e) :
    val r f y ≤ e ↔ Emit B f.toMap e.state y.state :=
  emit_val_iff r f (.id _) (nonneg_low he)

lemma emits (y : Em G B) : Emit B f.toMap (val r f y).state y.state :=
  Em.pull_emit ..

lemma mono : Monotone (val r f) :=
  fun _ _ h => (le_iff r f (nonneg ..)).mpr ((emits ..).trans_id h)

lemma cap {t : ℝ} (ht : 0 ≤ t) {y : Em G B} (hy : y ≤ Em.c G B t) :
    val r f y ≤ Em.c G A t :=
  (le_iff r f ((Em.c_zero ..).ge.trans (Em.c_le_c _ _ ht))).mpr
    ((emit_anchor _ _ _ le_rfl).trans_id hy)

@[simp] lemma zero : val r f 0 = 0 :=
  le_antisymm ((cap r f le_rfl (Em.c_zero ..).ge).trans (Em.c_zero ..).le) (nonneg ..)

lemma sup (y z : Em G B) : val r f (y ⊔ z) = val r f y ⊔ val r f z := by
  apply eq (nonneg ..) (le_sup_of_le_left (nonneg ..))
  intro X x g h
  rw [emit_val_iff r f g h, Em.emit_sup, Em.emit_sup,
    emit_val_iff r f g h, emit_val_iff r f g h]

lemma comp (g : Approx N B C) (z : Em G C) :
    val r (g.comp f) z = val r f (val r g z) := by
  apply eq (nonneg ..) (nonneg ..)
  intro X x h l
  rw [emit_val_iff r _ h l, emit_val_iff r f h l, emit_val_iff r g _ l]
  rfl

lemma congr (g : Approx N A B) (h : Small N A.lab B.lab (fun a => f a - g a))
    (y : Em G B) : val r f y = val r g y :=
  let t (e : Em G A) := (EmErrorTheorem.errors r).congr f.toMap g.toMap e.capped y.capped h
  le_antisymm ((le_iff r f (nonneg ..)).mpr ((t _).mpr (emits ..)))
    ((le_iff r g (nonneg ..)).mpr ((t _).mp (emits ..)))

lemma id_val {y : Em G B} (hy : 0 ≤ y) : val r (.id N B) y = y :=
  le_antisymm ((le_iff r _ hy).mpr y.emits) (emits r (.id N B) y)

/-- The graph before grading. -/
def graph (y : Em G B) : Em G (A.prod B) :=
  (Em.pair (Em.c G A 0) y).act r (approxShear f).symm

lemma val_eq (y : Em G B) : val r f y = (graph r f y).ker (.right A B) := rfl

lemma graph_nonneg {y : Em G B} (hy : 0 ≤ y) : 0 ≤ graph r f y := by
  rw [← Em.c_zero, ← Em.act_c r (approxShear f).symm, ← Em.pair_c]
  exact Em.act_mono _ _ (Em.pair_mono le_rfl ((Em.c_zero ..).le.trans hy))

lemma rank_graph (y : Em G B) : rk (graph r f y) = rk y := by
  simp [graph, Em.rk_pair]

lemma graph_mono : Monotone (graph r f) :=
  fun _ _ h => Em.act_mono _ _ (Em.pair_mono le_rfl h)

/-- Loss of rank is monotone. -/
lemma loss : Monotone (fun y => rk y - rk (val r f y)) := by
  have h (y) := sub_eq_of_eq_add (Em.rk_quot_add_ker (.right A B) (graph r f y)).symm
  intro y z l
  dsimp only
  rw [← rank_graph r f y, ← rank_graph r f z, val_eq, val_eq, h, h]
  exact rk_mono (Em.quot_mono _ (graph_mono r f l))

lemma rank_le {y : Em G B} (hy : 0 ≤ y) : rk (val r f y) ≤ rk y := by
  simpa using loss r f hy

lemma dist_sq_le (y z : Em G B) : dist (val r f y) (val r f z) ^ 2 ≤ dist y z ^ 2 := by
  refine (le_add_of_nonneg_left (sq_nonneg _)).trans
    ((Em.dist_quot_ker (.right A B) (graph r f y) (graph r f z)).trans_eq ?_)
  rw [← Em.dist_state, graph, graph, Em.state_act, Em.state_act, dist_push,
    Em.dist_state, Em.dist_pair_sq, dist_self]
  ring

lemma graph_cap {t : ℝ} (ht : 0 ≤ t) {y : Em G B} (hy : y ≤ Em.c G B t) :
    graph r f y ≤ Em.c G _ t := by
  rw [← Em.act_c r (approxShear f).symm, ← Em.pair_c]
  exact Em.act_mono _ _ (Em.pair_mono (Em.c_le_c _ _ ht) hy)

lemma emit_graph (y : Em G B) (a : Map X A.lab) (b : Map X B.lab) :
    Emit (A.prod B) (a.pair b) x (graph r f y).state ↔
      Low A a x 0 ∧ Emit B (valueAdd B b (f.toMap.comp a)) x y.state := by
  rw [graph, Em.emit_act_iff, Em.emit_pair_iff]
  rfl

lemma pad {y d : Em G B} (hy : y ≤ d) :
    graph r f y ⊔ Em.pair (Em.c G A 0) d = (val r f y).pair d := by
  have k {J : Lab K} (z : State G J) (a : Map J A.lab) (b : Map J B.lab) :
      Emit (A.prod B) (a.pair b) z (graph r f y ⊔ Em.pair (Em.c G A 0) d).state ↔
      Emit (A.prod B) (a.pair b) z ((val r f y).pair d).state := by
    rw [Em.emit_sup, emit_graph, Em.emit_pair_iff, Em.emit_pair_iff, val, Em.emit_pull_iff]
    change (Low A a z 0 ∧ _) ∧ (Low A a z 0 ∧ Emit B b z d.state) ↔
      (Low A a z 0 ∧ Emit B (f.toMap.comp a) z y.state) ∧ Emit B b z d.state
    constructor
    · rintro ⟨⟨h,g⟩,-,m⟩
      have e : valueAdd B (valueNeg B b) (valueAdd B b (f.toMap.comp a)) = f.toMap.comp a :=
        Map.ext fun _ => neg_add_cancel_left ..
      exact ⟨⟨h, e ▸ (m.trans_id hy).neg.add g⟩, m⟩
    · exact fun ⟨⟨h,g⟩,m⟩ => ⟨⟨h,(m.trans_id hy).add g⟩,h,m⟩
  exact le_antisymm ((k _ (.fst ..) (.snd ..)).mpr (Em.emits _))
    ((k _ (.fst ..) (.snd ..)).mp (Em.emits _))

lemma warm {t : ℝ} (ht : 0 ≤ t) (y : Em G B) :
    val r f (0 ⊔ shift y (-t)) = 0 ⊔ shift (val r f y) (-t) := by
  apply eq (nonneg ..) le_sup_left
  intro X x g l
  have h : LowAll (EN.warm x t) 0 :=
    low_mono (warm_low l) (by linarith)
  simp only [emit_val_iff r f g l, Em.emit_sup, ← Em.c_zero, Em.state_c, Em.state_shift]
  rw [and_iff_right (l ..).emit, and_iff_right (l ..).emit, ← emit_warm_iff t,
    ← emit_warm_iff t (B := A), warm_warm_neg, warm_warm_neg, emit_val_iff r f g h]

lemma saturated {e : Em G A} (he : 0 ≤ e) {x : State G A.lab}
    (h : Emits A x e.state) (h' : dist x 0 ^ 2 ≤ dist e 0 ^ 2) :
    x = e.state := by
  have hs := EmErrorTheorem.saturation e ((Em.c_zero ..).le.trans he) x h
  rw [anchor_zero, Em.c_zero] at hs
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith))

variable (F : Flag C A B)

lemma quot_nonneg {e : Em G A} (he : 0 ≤ e) : 0 ≤ e.quot F := by
  simpa only [Em.quot_c, ← Em.c_zero] using Em.quot_mono F ((Em.c_zero ..).le.trans he)

lemma ker_nonneg {e : Em G A} (he : 0 ≤ e) : 0 ≤ e.ker F := by
  simpa only [Em.ker_c, ← Em.c_zero] using Em.ker_mono F ((Em.c_zero ..).le.trans he)

/-- Feeding on a kernel recovers the kernel grade. -/
lemma ker {e : Em G A} (he : 0 ≤ e) : exactVal F.i e = e.ker F :=
  eq (nonneg ..) (ker_nonneg F he)
    fun _ g h => (emit_val_iff ok (.exact _ F.i) g h).trans (Em.emit_ker_iff ..).symm

variable {y : Em G B}

lemma quot_rank (hy : 0 ≤ y) :
    (exactVal F.p y).quot F = y ∧ rk (exactVal F.p y) = rk y := by
  let e := exactVal F.p y
  have h₁ : y ≤ e.quot F := (Em.le_quot F).mpr (emits ok (.exact _ F.p) y)
  have h₂ : rk (e.quot F) ≤ rk e := by
    rw [← e.rk_quot_add_ker F]
    exact le_add_of_nonneg_right ((Em.rk_zero ..).ge.trans (rk_mono (ker_nonneg F (nonneg ..))))
  have h₃ : rk e ≤ rk y := rank_le _ _ hy
  exact ⟨(eq_of_le_of_rk_ge h₁ (h₂.trans h₃)).symm, le_antisymm h₃ ((rk_mono h₁).trans h₂)⟩

lemma of_quot {e : Em G A} (he : 0 ≤ e) (hk : e.ker F = 0) :
    exactVal F.p (e.quot F) = e := by
  apply eq_of_le_of_rk_ge
  · exact (le_iff _ _ he).mpr (e.emit_quot F)
  rw [(quot_rank F (quot_nonneg F he)).2, ← e.rk_quot_add_ker F, hk, Em.rk_zero, add_zero]

lemma quot_dist (hy : 0 ≤ y) {z : Em G B} (hz : 0 ≤ z) :
    dist (exactVal F.p y) (exactVal F.p z)^2 = dist y z ^ 2 := by
  have h := le_of_add_le_of_nonneg_left (Em.dist_quot_ker F (exactVal F.p y) (exactVal F.p z))
    (sq_nonneg _)
  rw [(quot_rank F hy).1, (quot_rank F hz).1] at h
  exact le_antisymm (dist_sq_le ..) h

lemma quot_sq (hy : 0 ≤ y) :
    dist (exactVal F.p y) 0 ^ 2 = dist y 0 ^ 2 := by
  simpa only [exactVal, zero] using quot_dist F hy le_rfl

/-- Feeding on a quotient amounts to padding with zero, up to the splitting gate.
We use saturation to avoid explicitly managing carries in the splitting. -/
lemma split (hy : 0 ≤ y) :
    (exactVal F.p y).state = push F.coord.symm (y.state ⊗ₑ 0) := by
  refine (saturated (e := exactVal F.p y) (nonneg ..) ?_ ?_).symm
  · have hl : LowAll (y.state ⊗ₑ (0 : State G C.lab)) 0 :=
      nonneg_low ((Em.pair_zero ..).ge.trans (Em.pair_mono hy le_rfl))
    rw [Emits, emit_push_iff]
    apply (emit_val_iff _ _ _ hl).mpr
    change Emit B (F.p.toMap.comp F.coord.symm.toMap) _ _
    have e : F.p.toMap.comp F.coord.symm.toMap = .fst .. :=
      Map.ext fun x => by simpa using (F.coord_fst (F.coord.symm x)).symm
    rw [e]
    exact y.pair_fst 0
  · rw [dist_push_zero, dist_tens_zero_sq, dist_self, quot_sq _ hy]
    simp [← Em.state_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Feed
