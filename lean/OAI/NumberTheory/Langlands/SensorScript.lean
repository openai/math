module

public import OAI.NumberTheory.Langlands.Bose.ReadLaw.WindowReads
public import OAI.NumberTheory.Langlands.Bose.Same
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.SensorBasic
import OAI.NumberTheory.Langlands.SensorTransform
import OAI.NumberTheory.Langlands.Bose.Placements

/-!
# Probe semantics for the shear tests

A desk is a background and a probe. The desk may have a tap of some label,
or be able to read some observable up to a given exposure. These are predicates
on desks, with inference rules. Furthermore certain sheets represent predicates:
they are delete/copy-compatible (as in an information lattice), and a desk
satisfies the predicate iff the desk can install this sheet.

Representatives of logically equivalent predicates are interchangeable.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

lemma IsPL.overPlane {f : ℂ → ℝ} (h : IsPL f) :
    IsPL (fun z : Bose.Space => f z.snd) :=
  h.comp_linear ({ toFun := (·.snd), map_add' := fun _ _ => rfl,
                   map_smul' := fun _ _ => rfl } : Bose.Space →ₗ[ℝ] ℂ)

namespace Bose

open Tensor

variable {K L : Type} [Field K]

structure Desk (p : Price Space K) (τ : Tariff K) (b : ℝ) (L : Type) where
  s : Back Space K (L → K)
  law : ReadLaw p τ b s
  x : Sheet Space (L → K)

variable {p : Price Space K} {τ : Tariff K} {b : ℝ}
  {A C : Type} [Finite A] [Finite C]

namespace Desk

variable (d : Desk p τ b L)

def Has (B : Body) (a : L → A) : Prop := Free p d.s d.x (labels B.base a)

def Can (f : ℂ → ℝ) (y : L → K) : Prop := Reads p b d.s d.x y (fun z => f z.snd)

variable {d} {B : Body} {a : L → A} {y z : L → K} {f g : ℂ → ℝ}

lemma Has.comp (h : d.Has B a) (g : A → C) : d.Has B (g ∘ a) :=
  d.law.labels_of h _ (fun _ _ => congrArg g)

lemma Has.mono (h : d.Has B a) {U : Body} (hu : ∀ v, U v ≤ B v) :
    d.Has U a :=
  d.law.labels_base U hu h

lemma Has.pair (h : d.Has B a) {c : L → C} (g : d.Has B c) :
    d.Has B (fun l => (a l, c l)) := by
  rw [Has, labels_pair]
  exact Free.mul h g

lemma Has.full [Finite L] (h : d.Has B a) (ha : Function.Injective a) :
    d.Has B id :=
  d.law.labels_of h _ (fun _ _ h' => ha h')

lemma Has.can (h : d.Has B a) (g : A → K) (hg : ∀ i, τ.abs (g i) ≤ 1) :
    d.Can B (g ∘ a) :=
  d.law.labels_base_read h _ (fun _ _ => congrArg g) (fun _ => hg _)

lemma Has.bonus [Finite L] (h : d.Has B id) {k : ℝ}
    (hy : ∀ l, τ.charge (y l) ≤ ↑(-k/b)) :
    d.Can (fun v => B v + k) y :=
  d.law.labels_base_read_d h y (fun _ _ => congrArg y) k hy

lemma Can.mono (h : d.Can f y) (hg : IsPL g) (hi : ∀ v, g v ≤ f v) :
    d.Can g y :=
  d.law.mono h hg.overPlane (fun _ => hi _)

lemma Can.add (h : d.Can f y) (k : d.Can f z) : d.Can f (y + z) :=
  d.law.add' h k

lemma Can.neg (h : d.Can f y) : d.Can f (-y) :=
  d.law.neg h

lemma Can.sub (h : d.Can f y) (k : d.Can f z) : d.Can f (y - z) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma Can.translate (h : d.Can f (z - y)) : d.Can f y ↔ d.Can f z :=
  ⟨fun k => by simpa using h.add k,
   fun k => by simpa using k.sub h⟩

lemma Can.max (h : d.Can f y) (k : d.Can g y) :
    d.Can (fun v => max (f v) (g v)) y :=
  d.law.max h k

lemma Can.scale (h : d.Can f y) (c : K) (k : ℝ) (hc : τ.charge c ≤ ↑(-k/b)) :
    d.Can (fun v => f v + k) (c • y) :=
  d.law.smul h c k hc

lemma Can.mul (h : d.Can f y) (k : d.Can g z)
    {t} (ht : IsPL t) (hi : ∀ u v, t (u + v) ≤ f u + g v) :
    d.Can t (y * z) :=
  d.law.mul h k ht.overPlane (fun _ _ => hi _ _)

end Desk

structure Presents (u : Sheet Space (L → K)) (P : Desk p τ b L → Prop) : Prop where
  del {s} (H : ReadLaw p τ b s) : Under p s 1 u
  copy {s} (H : ReadLaw p τ b s) : Free p s u u
  iff (d : Desk p τ b L) : Free p d.s d.x u ↔ P d

namespace Presents

variable {u v : Sheet Space (L → K)} {P Q : Desk p τ b L → Prop}

lemma congr (h : Presents u P) (hh : ∀ d, P d ↔ Q d) : Presents u Q := by
  rwa [← funext (fun d => propext (hh d))]

lemma free (h : Presents u P) (g : Presents v Q) (hpq : ∀ d, P d → Q d)
    {s} (H : ReadLaw p τ b s) :
    Free p s u v :=
  (g.iff ⟨_,H,u⟩).2 (hpq _ ((h.iff _).1 (h.copy H)))

lemma same (h : Presents u P) (g : Presents v Q) (H : ∀ s : Back Space K (L → K), ReadLaw p τ b s)
    (hpq : ∀ d, P d ↔ Q d) : Same p u v :=
  Same.of_free fun s =>
    ⟨h.free g (fun d => (hpq d).1) (H s), g.free h (fun d => (hpq d).2) (H s),
      h.del (H s), g.del (H s)⟩

lemma mul (h : Presents u P) (g : Presents v Q) :
    Presents (u*v) (fun d => P d ∧ Q d) where
  del H := (h.del H).del_mul (g.del H)
  copy H := ((h.copy H).right v).mul ((g.copy H).left u)
  iff d := by
    rw [← h.iff d, ← g.iff d]
    exact ⟨fun e => ⟨e.of_under ((g.del d.law).del_right u),
      e.of_under ((h.del d.law).del_left v)⟩, fun e => e.1.mul e.2⟩

lemma taps (B : Body) (a : L → A) :
    Presents (labels B.base a) (fun d : Desk p τ b L => d.Has B a) where
  del H := H.labels_del _ _
  copy H := H.labels_self _ _
  iff _ := Iff.rfl

lemma upgrade (h : Presents u P) {f g : ℂ → ℝ} {l : Lens Space}
    (hl : l.Upgrade (fun z => f z.snd) (fun z => g z.snd)) {y : L → K}
    (hy : ∀ d, P d → d.Can f y) :
    Presents (u * l.sheet b y) (fun d => P d ∧ d.Can g y) := by
  have read {s} (H : ReadLaw p τ b s) :
      Reads p b s (u * l.sheet b y) y (fun z => g z.snd) :=
    H.upgrade_read hl (hy ⟨_,H,u⟩ ((h.iff _).1 (h.copy H)))
  have del {s} (H : ReadLaw p τ b s) :=
    (h.del H).del_mul (H.upgrade_del hl y)
  refine ⟨del, fun H => ((h.copy H).right _).mul (H.upgrade_free hl (read H)), ?_⟩
  intro d
  rw [← h.iff]
  constructor
  · exact fun e => ⟨e.of_under ((d.law.upgrade_del hl y).del_right u),
      e.of_reads (read d.law) (del d.law)⟩
  · exact fun e => e.1.mul (d.law.upgrade_free hl e.2)

end Presents
end Bose
end OAI.NumberTheory.Langlands
end
end

/-!
# Panel scripts

Describe the draw of a panel by a predicate (usually a short list of
taps and exposure reads), in the logic of `Desk`. At fixed price.
Can then compare draws by logical equivalence. Gate and product
work because we ask for presentation over an arbitrary label
observed externally.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Bose Tensor

variable {K : Type} [Field K] {T : Thermal K} {i : Index} {w : T.Sample i}

abbrev Thermal.Desk (T : Thermal K) (i) (w : T.Sample i) (A : Lab finiteKit) :=
  Bose.Desk (T.p i w) (T.τ i w) i.b A

variable {A X Y : Lab finiteKit}

/-- A script against label A, under any observation of label X on it. -/
def Script (x : Panel T X) (P : T.Desk i w A → (A → X) → Prop) : Prop :=
  ∀ a : A → X,
    Presents ((x.draw i.b (T.tag i w)).map (fun v => v ∘ a)) (fun d => P d a)

namespace Script

variable {x : Panel T X} {P : T.Desk i w A → (A → X) → Prop}

lemma gate (hx : Script x P) (e : X.Gate Y) :
    Script (x.gate e) (fun d a => P d (e.symm ∘ a)) := by
  intro a
  dsimp only [Panel.gate]
  rw [Sheet.map_map]
  exact hx _

lemma prod (hx : Script x P) {y : Panel T Y} {Q : T.Desk i w A → (A → Y) → Prop}
    (hy : Script y Q) :
    Script (x.prod y) (fun d a => P d (fun l => (a l).1) ∧ Q d (fun l => (a l).2)) := by
  intro a
  let φ : (X.prod Y → K) →* (A → K) :=
    { toFun := fun v => v ∘ a
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  change Presents (Sheet.map _ φ) _
  dsimp only [Panel.prod]
  rw [Sheet.map_mul_hom, Sheet.map_map, Sheet.map_map]
  exact (hx _).mul (hy _)

lemma presents {P : T.Desk i w X → (X → X) → Prop} (h : Script x P) :
    Presents (x.draw i.b (T.tag i w)) (fun d => P d id) := by
  rw [← Sheet.map_id (x.draw ..)]
  exact h id

lemma invariant [ReadAPI] {P : T.Desk i w X → (X → X) → Prop} (h : Script x P)
    (e : X.Gate X) (he : ∀ d, P d id ↔ P d e) :
    Same (T.p i w) (x.draw i.b (T.tag i w)) ((x.gate e.symm).draw i.b (T.tag i w)) :=
  h.presents.same (h.gate e.symm).presents
    (ReadAPI.law (T.law i w) (T.side i w) i.b_pos) he

variable (i) (w : T.Sample i)

lemma body (X : Lab finiteKit) (B : Body) :
    Script (T.body X B) (fun (d : T.Desk i w A) a => d.Has B a) := by
  intro a
  dsimp only [Thermal.body]
  rw [labels_precomp]
  exact Presents.taps B a

lemma sensorOne [ChordAPI] {q} {y : T.Tag → X → K}
    (hy : T.Slot q y) (B : Body) {f : ℂ → ℝ} {a c : ℝ} (hf : Band a c f) :
    Script (T.sensorOne X B f y)
      (fun (d : T.Desk i w A) u => d.Has B u ∧
        d.Can (fun v => B v + f v) (y (T.tag i w) ∘ u)) := by
  intro u
  rw [Thermal.sensorOne]
  change Presents (Sheet.map _ (fun (v : X → K) l => v (u l))) _
  rw [T.map_draw, Fintype.prod_unique]
  exact (Presents.taps B u).upgrade (hf.inBand B).upgrade
    (fun _ h => h.can _ ((hy i w).abs_le ()))

end Script
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
