module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Echo.Caliper
import OAI.NumberTheory.Langlands.BTEnergy
public import OAI.NumberTheory.Langlands.WeightMonodromy.Feed
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Exact presentations of echoes

Proves the Echo API with a criterion for fitting a given quotient.
The main point is descent to a coarser quotient when all the kernel
values already pass the tests. This uses grading and the pullback
loss lemma of Feed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Echo

open EN Function
open ALab (ofFinite)

variable {G : Geo finiteKit} {R S : Type} [AddCommGroup R] [AddCommGroup S]
variable {A B : Type} [AddCommGroup A] [Finite A] [AddCommGroup B] [Finite B]

abbrev labHom (f : A →+ B) : (ofFinite A).Hom (ofFinite B) := ⟨f, trivial⟩

/-- Flag presenting a quotient map. -/
def flag (f : A →+ B) (h : Surjective f) :
    ALab.Flag (ofFinite f.ker) (ofFinite A) (ofFinite B) where
  i := labHom f.ker.subtype
  p := labHom f
  σ := ⟨surjInv h, trivial⟩
  sec := rightInverse_surjInv h
  injective := Subtype.val_injective
  exact' x := ⟨fun hx => ⟨⟨x,hx⟩, rfl⟩, by rintro ⟨k,rfl⟩; exact k.prop⟩

/-- Common refinement of two finite quotients. -/
lemma refine_two (p : R →+ A) (q : R →+ B) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Finite T) (r : R →+ T),
      Surjective r ∧ r.ker ≤ p.ker ∧ r.ker ≤ q.ker := by
  refine ⟨(p.prod q).range, inferInstance, inferInstance, _, (p.prod q).rangeRestrict_surjective,
    fun x h => congrArg (fun z : (p.prod q).range => z.val.1) (AddMonoidHom.mem_ker.mp h),
    fun x h => congrArg (fun z : (p.prod q).range => z.val.2) (AddMonoidHom.mem_ker.mp h)⟩

lemma factor {T : Type} [AddCommGroup T] {p : R →+ S} {q : R →+ T} (hp : Surjective p)
    (hk : p.ker ≤ q.ker) : ∃ f : S →+ T, f.comp p = q :=
  ⟨p.liftOfSurjective hp ⟨q,hk⟩, by simp⟩

variable {P Q : Echo G R}

lemma ext_low (h : ∀ X (x : State G X) f, LowAll x 0 → (P.Reads x f ↔ Q.Reads x f)) :
    P = Q :=
  le_antisymm (le_of_reads fun x f l => (h _ x f l).mpr) (le_of_reads fun x f l => (h _ x f l).mp)

variable {p : R →+ A} {q : R →+ B} {e d : Em G (ofFinite A)}

lemma Rep.nonneg (h : P.Rep p e) : 0 ≤ e :=
  (Em.c_zero ..).ge.trans h.pos

section
variable [Control G]

lemma le_iff (h : P.Rep p e) (k : Q.Rep p d) : P ≤ Q ↔ e ≤ d := by
  rw [Feed.order k.nonneg]
  constructor
  · intro le X x g l
    obtain ⟨f,hf⟩ : ∃ f : X → R, (⟨fun a => p (f a), trivial⟩ : Lab.Map _ _) = g :=
      ⟨fun a => surjInv h.surj (g a), Lab.Map.ext fun _ => rightInverse_surjInv ..⟩
    rw [← hf, ← k.reads_iff l, ← h.reads_iff l]
    exact fun r => le r
  · intro le
    apply le_of_reads
    intro X x f l
    rw [h.reads_iff l, k.reads_iff l]
    exact le x _ l

lemma Rep.uniq (h : P.Rep p e) (k : P.Rep p d) : e = d :=
  le_antisymm ((le_iff h k).mp le_rfl) ((le_iff k h).mp le_rfl)

end

lemma Rep.bound_test (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) :
    P.Bound t ↔ e ≤ Em.c G _ t := by
  constructor
  · intro b
    have l := Feed.anchor_low (G := G) (X := (ofFinite A).lab) t
    have a := (h.reads_iff (f := surjInv h.surj) (Feed.low_mono l ht)).mp (b.2 l)
    have e : (⟨fun x => p (surjInv h.surj x), trivial⟩ : Lab.Map (ofFinite A).lab (ofFinite A).lab) = .id (ofFinite A).lab :=
      Lab.Map.ext (rightInverse_surjInv h.surj)
    rw [e] at a; exact a
  · intro le
    exact ⟨ht, fun _ _ _ l => (h.reads_iff (Feed.low_mono l ht)).mpr ((l ..).emit.trans_id le)⟩

lemma Rep.sup [EmCore G] (h : P.Rep p e) (k : Q.Rep p d) :
    (P ⊔ Q).Rep p (e ⊔ d) := by
  refine ⟨h.surj, h.pos.trans le_sup_left, ext_low fun _ _ _ l => ?_⟩
  rw [reads_test, imp_iff_right l, Em.emit_sup, reads_sup, h.reads_iff l, k.reads_iff l]

variable [EmErrorTheorem] [Control G] [Split G]

/-- A single test can be fed on any refining quotient. -/
lemma test_feed (hp : Surjective p) (f : A →+ B) (y : Em G (ofFinite B)) :
    (test (f.comp p) y).Rep p (Feed.exactVal (labHom f) y) := by
  refine ⟨hp, (Em.c_zero ..).le.trans (Feed.nonneg ..), ext_low fun _ _ _ l => ?_⟩
  rw [reads_test, imp_iff_right l, reads_test, imp_iff_right l]
  exact Feed.emit_val_iff _ _ _ l

lemma Rep.pull_feed (h : P.Rep p e) (g : S →+ R) {r : S →+ B} (hr : Surjective r)
    {f : B →+ A} (hf : f.comp r = p.comp g) :
    (P.pull g).Rep r (Feed.exactVal (labHom f) e) :=
  h.eqn ▸ show ((test p e).pull g).Rep .. from
    pull_test g p e ▸ hf ▸ test_feed hr f e

lemma Rep.feed (h : P.Rep p e) (hq : Surjective q) {f : B →+ A} (hf : f.comp q = p) :
    P.Rep q (Feed.exactVal (labHom f) e) := h.pull_feed (.id R) hq hf

lemma Rep.upward (h : P.Rep p e) (hq : Surjective q) (hk : q.ker ≤ p.ker) : P.Fits q :=
  (factor hq hk).elim fun _ hf => (h.feed hq hf).fits

lemma present (P : Echo G R) : P.Rep P.display.map P.display.e := by
  induction P using induct with
  | nil => exact display_rep_of (rep_bot (p := (0 : R →+ Unit)) (fun _ => ⟨0,rfl⟩))
  | @pair P Q h k =>
    obtain ⟨_,_,_,_,hr,ha,hb⟩ := refine_two P.display.map Q.display.map
    exact display_rep_of ((h.upward hr ha).rep.sup (k.upward hr hb).rep)
  | test p y =>
    exact display_rep_of (test_feed p.rangeRestrict_surjective p.range.subtype y)

/-- Descent across a quotient, if values in its kernel are silent. -/
lemma Rep.descend (h : P.Rep p e) (f : A →+ B) (hf : Surjective f)
    (hk : ∀ X (x : State G X) a, (∀ i, f (p (a i)) = 0) → P.Reads x a) :
    P.Rep (f.comp p) (e.quot (flag f hf)) := by
  let F := flag f hf
  have hz : e.ker F = 0 := by
    refine le_antisymm ((Em.ker_le F).mpr ?_) (Feed.ker_nonneg _ h.nonneg)
    let x := (0 : Em G (ofFinite f.ker))
    let a (k : f.ker) := surjInv h.surj k
    have ha (k) : p (a k) = k.val := rightInverse_surjInv ..
    have ab := (h.reads_iff (Feed.nonneg_low (show 0 ≤ x from le_rfl))).mp
      (hk _ _ a fun i => (ha i).symm ▸ AddMonoidHom.mem_ker.mp i.prop)
    have e' : (⟨fun i => p (a i), trivial⟩ : Lab.Map (ofFinite f.ker).lab (ofFinite A).lab) = F.i.toMap := Lab.Map.ext ha
    rw [e'] at ab
    exact ab
  refine ⟨hf.comp h.surj, (Em.c_zero ..).le.trans (Feed.quot_nonneg _ h.nonneg), ?_⟩
  rw [← (test_feed h.surj f _).eqn]
  change test _ (Feed.exactVal F.p (e.quot F)) = _
  rw [Feed.of_quot F h.nonneg hz, h.eqn]

lemma fits_iff (hp : Surjective p) :
    P.Fits p ↔ ∀ X (x : State G X) a, (∀ i, p (a i) = 0) → P.Reads x a := by
  constructor
  · intro h X x a ha
    by_cases l : LowAll x 0
    · rw [h.rep.reads_iff l]
      have e : (⟨fun i => p (a i), trivial⟩ : Lab.Map X (ofFinite A).lab) =
        .const _ _ (0:A) := Lab.Map.ext ha
      rw [e]
      exact emit_zero ..
    · exact reads_of_not_low l
  · intro hs
    obtain ⟨_,_,_,q,hq,h₁,h₂⟩ := refine_two P.display.map p
    obtain ⟨f,rfl⟩ := factor hq h₂
    exact (((present P).upward hq h₁).rep.descend f
      (Function.Surjective.of_comp (g := q) hp) hs).fits

lemma Rep.downward (h : P.Rep p e) (l : Q ≤ P) : Q.Fits p :=
  (fits_iff h.surj).mpr fun _ _ _ hk => l ((fits_iff h.surj).mp h.fits _ _ _ hk)

lemma Rep.same_size (h : P.Rep p e) {y} (k : P.Rep q y) (hk : q.ker ≤ p.ker) :
    rk y = rk e ∧ dist y 0 ^ 2 = dist e 0 ^ 2 := by
  obtain ⟨f,rfl⟩ := factor k.surj hk
  let F := flag f (Surjective.of_comp (g := q) h.surj)
  rw [k.uniq (h.feed k.surj rfl)]
  exact ⟨(Feed.quot_rank F h.nonneg).2, Feed.quot_sq F h.nonneg⟩

lemma Rep.size (h : P.Rep p e) : rk e = P.len ∧ dist e 0 ^ 2 = P.sq := by
  obtain ⟨_,_,_,_,hq,h₁,h₂⟩ := refine_two p P.display.map
  have k := (h.upward hq h₁).rep
  rw [← (h.same_size k h₁).1, ← (h.same_size k h₁).2]
  exact (present P).same_size k h₂

lemma Rep.trim_solution (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) :
    (P.trim t).Rep p (e ⊓ Em.c G _ t) ∧
    IsGreatest {Q | Q ≤ P ∧ Q.Bound t} (P.trim t) := by
  let R := test p (e ⊓ Em.c G _ t)
  have r : R.Rep p (e ⊓ Em.c G _ t) := ⟨h.surj, le_inf h.pos (Em.c_le_c _ _ ht), rfl⟩
  have hr : IsGreatest {Q | Q ≤ P ∧ Q.Bound t} R := by
    refine ⟨⟨(le_iff r h).mpr inf_le_left, (r.bound_test ht).mpr inf_le_right⟩, ?_⟩
    rintro Q ⟨le,b⟩
    have k := (h.downward le).rep
    exact (le_iff k r).mpr (le_inf ((le_iff k h).mp le) ((k.bound_test ht).mp b))
  have h' : IsGreatest {Q | Q ≤ P ∧ Q.Bound t} (P.trim t) := by
    rw [trim, max_eq_right ht]
    exact Classical.epsilon_spec ⟨_,hr⟩
  exact ⟨hr.unique h' ▸ r,h'⟩

lemma Rep.trim (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) : (P.trim t).Rep p (e ⊓ Em.c G _ t) :=
  (h.trim_solution ht).1

lemma Rep.drop_solution (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) :
    (P.drop t).Rep p (0 ⊔ shift e (-t)) ∧
    ∀ X (x : State G X) a, LowAll x 0 →
      ((P.drop t).Reads x a ↔ P.Reads (warm x t) a) := by
  let Z := test p (0 ⊔ shift e (-t))
  have r : Z.Rep p (0 ⊔ shift e (-t)) :=
    ⟨h.surj, (Em.c_zero ..).le.trans le_sup_left, rfl⟩
  have hr : ∀ X (x : State G X) a, LowAll x 0 →
      (Z.Reads x a ↔ P.Reads (warm x t) a) := by
    intro X x a l
    rw [r.reads_iff l, h.reads_iff (Feed.low_mono (Feed.warm_low l) (by simpa)),
      Em.emit_sup, ← Em.c_zero, Em.state_c, and_iff_right (l ..).emit, Em.state_shift,
      ← emit_warm_iff t, warm_warm_neg]
  have h' : ∀ X (x : State G X) a, LowAll x 0 →
      ((P.drop t).Reads x a ↔ P.Reads (warm x t) a) := by
    unfold drop
    rw [max_eq_right ht]
    intro X x a l
    let D : Echo G R → Prop := fun Z => ∀ X (x : State G X) a, LowAll x 0 →
      (Z.Reads x a ↔ P.Reads (warm x t) a)
    exact Classical.epsilon_spec (p := D) ⟨_,hr⟩ X x a l
  have he : Z = P.drop t :=
    ext_low fun _ _ _ l => (hr _ _ _ l).trans (h' _ _ _ l).symm
  exact ⟨he ▸ r,h'⟩

lemma Rep.drop (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) :
    (P.drop t).Rep p (0 ⊔ shift e (-t)) :=
  (h.drop_solution ht).1

lemma rep_facts (k : P.Rep p e) : Facts P where
  details h := {
    view_eq := h.fits.rep.uniq h
    lon_eq := h.size.1
    sq_eq := h.size.2
    le_iff := le_iff h
    bound_iff := h.bound_test
    downward := h.downward
    upward := h.upward
    sup := fun f => (h.sup f.rep).fits
  }
  display := present P
  bound := by
    obtain ⟨_,t,-,-,he⟩ := e.bounded
    exact ⟨_,(k.bound_test (le_max_left 0 t)).mpr
      (he.trans (Em.c_le_c _ _ (le_max_right ..)))⟩
  bound_mono h le := ⟨h.1.trans le, fun _ _ _ l => h.2 (Feed.low_mono l le)⟩
  trim_spec ht := (k.trim_solution ht).2
  drop_reads ht := (k.drop_solution ht).2 _ _ _
  drop_le ht := (le_iff (k.drop ht) k).mpr (sup_le k.nonneg
    ((shift_mono le_rfl (neg_nonpos.mpr ht)).trans_eq (shift_zero _)))
  reads_const _ := k.eqn ▸ fun _ => Feed.emit_const ..
  reads_add {X x f g} h h' := by
    by_cases l : LowAll x 0
    · rw [k.reads_iff l] at h h' ⊢
      convert h.add h' using 1
      exact Lab.Map.ext fun _ => map_add p ..
    exact reads_of_not_low l
  reads_sub {X x f g} h h' := by
    by_cases l : LowAll x 0
    · rw [k.reads_iff l] at h h' ⊢
      convert h.add h'.neg using 1
      exact Lab.Map.ext fun _ => (map_sub p ..).trans (sub_eq_add_neg ..)
    exact reads_of_not_low l
  len_strict {Q} h := by
    have k := present Q
    have k' := (k.downward h.le).rep
    rw [← k.size.1, ← k'.size.1]
    apply rk_strictMono
    rw [lt_iff_le_not_ge, ← le_iff k' k, ← le_iff k k']
    exact ⟨h.le,h.not_ge⟩
  sq_mono {Q} h := by
    have k := present Q
    have k' := (k.downward h).rep
    have hs := EmErrorTheorem.saturation _ k'.pos _ ((le_iff k' k).mp h)
    rw [Em.c_zero, anchor_zero, ← Em.state_zero, Em.dist_state] at hs
    rw [← k.size.2, ← k'.size.2]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hs

theorem sound : API G where
  em_trans := le_trans
  facts P := rep_facts (present P)
  fits_id P := (present P).upward Function.surjective_id
    (by simp)

/-! ## Caliper soundness -/

open MeasureTheory

attribute [local instance] sound

lemma Rep.meet (h : P.Rep p e) (k : Q.Rep p d) :
    ∃ M, M.Rep p (e ⊓ d) ∧ (∀ Z, Z ≤ M ↔ Z ≤ P ∧ Z ≤ Q) := by
  have r : Rep (test p (e ⊓ d)) p (e ⊓ d) :=
    ⟨h.surj, le_inf h.pos k.pos, rfl⟩
  refine ⟨_, r, fun Z => ⟨fun le => ?_, ?_⟩⟩
  · exact ⟨le.trans ((le_iff r h).mpr inf_le_left),
      le.trans ((le_iff r k).mpr inf_le_right)⟩
  · rintro ⟨l,t⟩
    have z := (h.downward l).rep
    exact (le_iff z r).mpr (le_inf ((le_iff z h).mp l) ((le_iff z k).mp t))

private lemma glb_sound (P Q : Echo G R) :
    ∃ M : Echo G R, (∀ Z, Z ≤ M ↔ Z ≤ P ∧ Z ≤ Q) ∧
      (P ⊔ Q).len + M.len = P.len + Q.len := by
  obtain ⟨_,f,g⟩ := exists_common P Q
  obtain ⟨_,r,l⟩ := f.rep.meet g.rep
  refine ⟨_,l,?_⟩
  rw [← r.size.1, ← (f.rep.sup g.rep).size.1, ← f.rep.size.1, ← g.rep.size.1,
    rk_sup_add_rk_inf]

private lemma loss_sound (p : S →+ R) (h : P ≤ Q) :
    P.len - (P.pull p).len ≤ Q.len - (Q.pull p).len := by
  have r := Q.display_rep
  have t := (r.downward h).rep
  let f := Q.display.map.comp p
  have fs := f.rangeRestrict_surjective
  rw [← t.size.1, ← r.size.1,
    ← (r.pull_feed p fs (f := f.range.subtype) rfl).size.1,
    ← (t.pull_feed p fs (f := f.range.subtype) rfl).size.1]
  exact Feed.loss _ _ ((le_iff t r).mp h)

lemma Rep.len_drop (h : P.Rep p e) {t : ℝ} (ht : 0 ≤ t) :
    (P.drop t).len = gap e (Em.c G _ t) := by
  rw [← (h.drop ht).size.1, ← Em.shift_origin, gap_shift_right, gap_eq, sup_comm, Em.rk_zero,
    sub_zero]

private lemma cuts_sound : Cuts G where
  split P _ ht := by
    have r := P.display_rep
    rw [← (r.trim ht).size.1, r.len_drop ht, gap, r.size.1]; ring
  dist_sq le _ _ _ _ _ _ r t := by
    rw [Em.dist_state, dist_eq_d₂, d₂_sq, sqGap_eq_zero.mpr ((le_iff t r).mp le), add_zero]
    unfold sqGap
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    rw [gap_shift_right, gap_eq, ← ((r.drop (le_of_lt hu)).sup t).size.1, ← t.size.1,
      sup_assoc, sup_eq_right.mpr (t.nonneg.trans le_sup_right)]
  int_len P := by
    have r := P.display_rep
    refine (integrableOn_gap_shift P.display.e 0 0).congr_fun (fun t ht => ?_) measurableSet_Ioi
    rw [r.len_drop (le_of_lt ht)]
    rfl

theorem calibrated : Caliper G where
  toAPI := sound
  toCuts := cuts_sound
  glb := glb_sound
  loss := loss_sound
  fits := fits_iff

attribute [local instance] calibrated

lemma Rep.inf (h : P.Rep p e) (k : Q.Rep p d) :
    (P ⊓ Q).Rep p (e ⊓ d) := by
  obtain ⟨M,r,hr⟩ := h.meet k
  have he : M = P ⊓ Q := eq_of_forall_le_iff (fun _ => by rw [hr, le_inf_iff])
  exact he ▸ r

end OAI.NumberTheory.Langlands.WeightMonodromy.Echo
