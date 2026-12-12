module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Ops
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.PresentationMaps

/-!
# More presentation operations and complexity

* Pull, guard (explicit rows), scaling
* Limits syntax: admissibility (`Tray`) under the operations

Adapted (modified code) from PeriodBounds.OperatorBounds.PresentationMaps, PeriodBounds.OperatorBounds.PresentationOperations;
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Matrix

namespace Tablet

variable {X Y : Type} [Fintype X] [Fintype Y] {K : Subfield ℂ}
  (p : Tablet X) (q : Tablet Y) (M : Matrix Y X ℂ) (h : Inj M) (k : InMat K M)

@[implicit_reducible]
def pull (q : Tablet Y) (M : Matrix Y X ℂ) (h : Inj M) (k : InMat K M) : Tablet X :=
  q.slice _ (k.split h).surj

lemma pull_pack (s) : (q.pull M h k).pack s = (q.pack s).pullK M h k := by
  unfold pull slice
  rw [fiber_pack, push_pack]
  rfl

lemma sol_pull (v x) :
    (q.pull M h k).Sol v x ↔ q.Sol v (M *ᵥ x) := by
  unfold pull; rw [sol_slice]
  constructor
  · rintro ⟨y,hy,e⟩
    rwa [← (k.split h).inj (e.trans ((k.split h).pad x).symm)]
  · exact fun hx => ⟨_,hx,(k.split h).pad x⟩

lemma Over.pull {q : Tablet Y} (g : q.Over K) : (q.pull M h k).Over K :=
  (g.push (k.split_mem h) _).fiber

variable [DecidableEq X] [DecidableEq Y]

def screen : Matrix (Y ⊕ X) (X ⊕ Y) ℂ := fromBlocks M (-1) 1 0

lemma screen_vec (w) :
    screen M *ᵥ w = Sum.elim (M *ᵥ (w ∘ Sum.inl) - w ∘ Sum.inr) (w ∘ Sum.inl) := by
  rw [screen, fromBlocks_mulVec, neg_mulVec, zero_mulVec, one_mulVec, one_mulVec,
    add_zero, ← sub_eq_add_neg]

lemma screen_surj : Surj (screen M) := by
  intro w
  refine ⟨Sum.elim (w ∘ Sum.inr) (M *ᵥ (w ∘ Sum.inr) - w ∘ Sum.inl), ?_⟩
  rw [screen_vec]
  change Sum.elim (M *ᵥ (w ∘ Sum.inr) - (_ - _)) _ = w
  rw [sub_sub_cancel]
  ext (_|_) <;> rfl

@[implicit_reducible]
def guardAlong : Tablet X := (p.sum q).slice _ (screen_surj M)

lemma sol_guardAlong (v x) :
    (p.guardAlong q M).Sol v x ↔ p.Sol (v ∘ left p q) x ∧
      q.Sol (v ∘ right p q) (M *ᵥ x) := by
  unfold guardAlong
  rw [sol_slice]
  simp only [sol_sum, screen_vec]
  constructor
  · rintro ⟨w,⟨h,g⟩,e⟩
    have a : w ∘ Sum.inl = x := funext fun i => congrFun e (.inr i)
    have b : M *ᵥ (w ∘ Sum.inl) = w ∘ Sum.inr :=
      sub_eq_zero.mp (funext fun i => congrFun e (.inl i))
    rw [← a, b]
    exact ⟨h,g⟩
  · rintro ⟨h,g⟩
    exact ⟨Sum.elim x (M *ᵥ x), ⟨h,g⟩, congrArg (fun y => Sum.elim y x) (sub_self _)⟩

lemma guard_pull (v x) :
    (p.guardAlong q M).Sol v x ↔
      ((p.sum q).pull _ (Inj.graph M) (.rows .one k)).Sol v x := by
  rw [sol_guardAlong, sol_pull, fromRows_mulVec, one_mulVec, sol_sum]
  rfl

abbrev join (p q : Tablet X) : Tablet X := p.merge q 1
abbrev meet (p q : Tablet X) : Tablet X := p.guardAlong q 1

abbrev scale (c : ℂ) (hc : c ≠ 0) : Tablet X := p.push _ (.csmul_one hc)

lemma sol_scale (c hc v x) :
    (p.scale c hc).Sol v x ↔ p.Sol v (c⁻¹ • x) := by
  simp only [scale, sol_push, smul_mulVec, one_mulVec]
  exact ⟨by rintro ⟨_,e,rfl⟩; rwa [inv_smul_smul₀ hc], fun e => ⟨_,e,smul_inv_smul₀ hc _⟩⟩

end Tablet

variable {ι : Type} {m : ValuedScale ι} {d e : Bulk ι} {X Y : Frame ι}
  {p p' : ∀ i, Tablet (X i)} {q : ∀ i, Tablet (Y i)} {c c' : ι → Clay}

lemma FitsInk.of_pack (r : Scroll m d X) {a : ∀ i, (p i).clay.Ink}
    (h : ∀ i, (p i).pack (a i) = r.pp i) :
    FitsInk m _ a := by
  have e i : (r.pp i).portLayout = (a i).portLayout := by rw [← h]; rfl
  exact ⟨by simpa only [e] using r.rad, by simpa only [e] using r.sites⟩

lemma FitsInk.pair {s t} (h : FitsInk m c s) (k : FitsInk m c' t) :
    FitsInk m (fun i => (c i).prod (c' i)) (fun i => (c i).pair (c' i) (s i) (t i)) :=
  ⟨h.rad.rad_prod k.rad, h.sites.sites_prod k.sites⟩

namespace FitsClay

lemma rescale (h : FitsClay m d c) (s : m.Fits d e) : FitsClay m e c :=
  ⟨h.std, h.size.rescale s, h.number, h.field⟩

lemma prod (h : FitsClay m d c) (k : FitsClay m e c') :
    FitsClay m (d*e) (fun i => (c i).prod (c' i)) where
  std := (h.std.pair k.std).std
  size := by simpa only [Clay.prod_size] using h.size.prod_bulk k.size (fun _ => Clay.size_nonneg _)
  number := (h.number.mul k.number).of_le (fun _ => Clay.prod_number_le le_rfl le_rfl)
  field i := (h.field i).prod (k.field i)

lemma solo (g : BoundedGenerator m d X) :
    FitsInk m (fun i => Clay.once (g.gen i)) (fun i => Clay.solo (g.gen i)) :=
  ⟨g.rad,g.sites⟩

lemma once (g : BoundedGenerator m d X) : FitsClay m d (fun i => Clay.once (g.gen i)) :=
  ⟨(solo g).std, by simpa only [Clay.once_size] using! g.dim,
    by simpa only [Clay.once_number, max_self] using m.polyn_one, fun i _ => g.field i⟩

end FitsClay

open scoped Classical in
abbrev joint (c : ι → Clay) : Frame ι := .mk fun i => (c i).Var

@[implicit_reducible]
def FitsClay.stack (h : FitsClay m d c) {s} (g : FitsInk m c s) :
    BoundedGenerator m d (joint c) where
  gen i := (s i).stack (c i).g
  dim := h.size
  rad := g.rad
  sites := g.sites
  field i := (s i).stack_inMat _ _ (h.field i)

namespace Tray

lemma frame (h : FitsClay m d c) : Tray m d (joint c) (fun i => Tablet.frame (c i)) :=
  ⟨h, fun i => (Tablet.frame_over _ (h.field i)).2⟩

lemma single (g : BoundedGenerator m d X) : Tray m d X (fun i => Tablet.single (g.gen i)) :=
  ⟨.once g, fun i => (Tablet.single_over _ (g.field i)).2⟩

variable (t : Tray m d X p) (t' : Tray m d X p') (u : Tray m d Y q)

include t in
lemma rescale (s : m.Fits d e) : Tray m e X p :=
  ⟨t.clay.rescale s,t.field⟩

include t in
lemma push (Y : Frame ι) (M : Mats Y X) (h : ∀ i, Surj (M i))
    (k : InMats m.K M) : Tray m d Y (fun i => (p i).push (M i) (h i)) :=
  ⟨t.clay, fun i => ((t.over i).push (k i) _).2⟩

include t in
lemma reindex (Y : Frame ι) (s : ∀ i, X i ≃ Y i) :
    Tray m d Y (fun i => (p i).reindex (s i)) :=
  ⟨t.clay, fun i => ((t.over i).reindex _).2⟩

lemma fiber {p} (t : Tray m d (X.sum Y) p) : Tray m d Y (fun i => (p i).fiber) :=
  ⟨t.clay, fun i => (t.over i).fiber.2⟩

include u in
lemma pull (X : Frame ι) (M : Mats Y X) (h : ∀ i, Inj (M i))
    (k : InMats m.K M) : Tray m d X (fun i => (q i).pull (M i) (h i) (k i)) :=
  ⟨u.clay, fun i => ((u.over i).pull _ _ (k i)).2⟩

include t in
lemma prod (v : Tray m e Y q) :
    Tray m (d*e) (X.prod Y) (fun i => (p i).prod (q i)) :=
  ⟨t.clay.prod v.clay, fun i => ((t.over i).prod (v.over i)).2⟩

lemma sum_size {A B : Type} (p : Tablet A) (q : Tablet B) :
    (p.sum q).clay.size = p.clay.size + q.clay.size := by
  rw [add_comm]
  simpa using! Clay.sigma_size (Tablet.bricks (p.sides q))

lemma sum_number {A B : Type} (p : Tablet A) (q : Tablet B) :
    (p.sum q).clay.number = p.clay.number + q.clay.number := by
  rw [add_comm]
  simpa using! Clay.sigma_number (Tablet.bricks (p.sides q))

include t u in
lemma sumInk {s r}
    (h : FitsInk m (fun i => (p i).clay) s) (g : FitsInk m (fun i => (q i).clay) r) :
    FitsInk m (fun i => ((p i).sum (q i)).clay) (fun i => (p i).sumInk (q i) (s i) (r i)) :=
  .of_pack ((t.pack h).sum (u.pack g)) (p := fun i => (p i).sum (q i)) (fun _ => Tablet.sum_pack ..)

include t u in
lemma sum : Tray m d (X.sum Y) (fun i => (p i).sum (q i)) := by
  have f i := (t.over i).sum (u.over i)
  refine ⟨⟨(t.sumInk u t.clay.std u.clay.std).std, ?_, ?_, fun i => (f i).1⟩, fun i => (f i).2⟩
  · simpa only [sum_size, add_div] using t.clay.size.add u.clay.size
  · exact (t.clay.number.add u.clay.number).of_le fun _ => by rw [sum_number]; omega

include t u in
lemma merge (M : Mats Y X) (k : InMats m.K M) :
    Tray m d Y (fun i => (p i).merge (q i) (M i)) :=
  (t.sum u).push Y _ _ (fun i => .cols (k i) .one)

include t u in
lemma guardAlong (M : Mats Y X) (k : InMats m.K M) :
    Tray m d X (fun i => (p i).guardAlong (q i) (M i)) :=
  ((t.sum u).push (Y.sum X) _ _ (fun i => .blocks (k i) InMat.one.neg .one .zero)).fiber

include t t' in
lemma join : Tray m d X (fun i => (p i).join (p' i)) := t.merge t' 1 .one

include t t' in
lemma meet : Tray m d X (fun i => (p i).meet (p' i)) := t.guardAlong t' 1 .one

include t in
lemma scale (v : ι → ℂ) (h : ∀ i, v i ≠ 0) (k : ∀ i, v i ∈ m.K) :
    Tray m d X (fun i => (p i).scale (v i) (h i)) :=
  t.push X _ _ (fun i => .csmul (k i) .one)

end Tray
end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
