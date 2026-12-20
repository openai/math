module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Core

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Spectrum Set
open scoped Pointwise

/-- Finite interpolation in a function algebra. -/
lemma mem_of_sep {K α : Type*} [Field K] [Finite α] (M : Subalgebra K (α → K))
    (f : α → K) (sep : ∀ a b, f a ≠ f b → ∃ g ∈ M, g a ≠ g b) :
    f ∈ M := by
  classical
  have build (s : Finset α) : ∃ g ∈ M, ∀ a ∈ s, g a = f a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨0, M.zero_mem, by simp⟩
    | @insert a s _ ih =>
      obtain ⟨g, hg, hg'⟩ := ih
      by_cases eq : g a = f a
      · exact ⟨g, hg, (Finset.forall_mem_insert ..).mpr ⟨eq, hg'⟩⟩
      have localize (b : s) : ∃ u ∈ M, u a = 1 ∧ u b = 0 := by
        obtain ⟨t, ht, ne⟩ : ∃ t ∈ M, t a ≠ t b := by
          by_cases ef : f a = f b
          · exact ⟨g, hg, by rwa [hg' _ b.property, ← ef]⟩
          exact sep a b ef
        refine ⟨(t a - t b)⁻¹ • (t - algebraMap K _ (t b)),
          M.smul_mem (M.sub_mem ht (M.algebraMap_mem _)) _, ?_, ?_⟩
        · exact inv_mul_cancel₀ (sub_ne_zero.mpr ne)
        · change _ * (t b - t b) = 0
          rw [sub_self, mul_zero]
      choose u hu ua uz using localize
      refine ⟨g + (f a - g a) • ∏ b, u b,
        M.add_mem hg (M.smul_mem (M.prod_mem (fun b _ => hu b)) _),
        (Finset.forall_mem_insert ..).mpr ⟨?_, ?_⟩⟩
      · simp [ua]
      · intro b hb
        have h : (∏ c, u c) b = 0 := by
          rw [Finset.prod_apply]
          exact Finset.prod_eq_zero (Finset.mem_univ (⟨b,hb⟩ : s)) (uz _)
        rw [Pi.add_apply, Pi.smul_apply, h, smul_zero, add_zero, hg' _ hb]
  let := Fintype.ofFinite α
  obtain ⟨g, hg, hg'⟩ := build Finset.univ
  rwa [← funext (fun a => hg' a (Finset.mem_univ _))]

namespace DC

variable {S : Scene}

def Negative {E : Type} (U : Set (FloorSpace E)) : Prop :=
  ∃ a, a < 0 ∧ ∀ q ∈ U, q.fst < a

lemma negative_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (FloorSpace E)} (h : Negative U) {r : ℝ} (hr : 0 < r) : Negative (r • U) := by
  obtain ⟨a, ha, h⟩ := h
  exact ⟨_, mul_neg_of_pos_of_neg hr ha,
    by rintro _ ⟨_,hq,rfl⟩; exact mul_lt_mul_of_pos_left (h _ hq) hr⟩

lemma pos_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : Set (FloorSpace E)} (h : PosBand U) {r : ℝ} (hr : 0 < r) : PosBand (r • U) := by
  obtain ⟨a, b, ha, h⟩ := h
  exact ⟨_, r*b, mul_pos hr ha,
    by
      rintro _ ⟨_,hq,rfl⟩
      exact ⟨mul_lt_mul_of_pos_left (h hq).1 hr, mul_lt_mul_of_pos_left (h hq).2 hr⟩⟩

variable (F : Frame S)

def left (a : ℝ) := half F.H a
def right (a : ℝ) := half (-F.H) (-a)

lemma mem_left (a : ℝ) (q : F.M) : q ∈ left F a ↔ q.fst < a := by
  rw [left, mem_half, F.inner_H]
lemma mem_right (a : ℝ) (q : F.M) : q ∈ right F a ↔ a < q.fst := by
  rw [right, mem_half, inner_neg_left, F.inner_H, neg_lt_neg_iff]

lemma left_cell {a : ℝ} (ha : a ≠ 0) : IsCell (left F a) := isCell_half _ ha
lemma right_cell {a : ℝ} (ha : a ≠ 0) : IsCell (right F a) :=
  isCell_half _ (neg_ne_zero.mpr ha)

variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A] (e : Action S K A)

lemma split {a : ℝ} (ha : a ≠ 0) (x) :
    e.e F (left F a) x + e.e F (right F a) x = x := by
  have c : IsCut univ F.H a := ⟨.univ, F.H_ne_zero, fun _ => ha⟩
  simpa only [left, right, univ_inter, e.univ] using e.cut F c x

def Up (x : A) : Prop := ∀ U, IsCell U → Negative U → e.e F U x = 0

lemma stays {x : A} (hx : Up F e x) {a : ℝ} (ha : a < 0) :
    e.e F (right F a) x = x := by
  have h := split F e ha.ne x
  rwa [hx _ (left_cell F ha.ne) ⟨_, ha, fun _ => (mem_left F a _).mp⟩, zero_add] at h

lemma far_mul {x y : A} {U} (c : IsCell U) {a b d : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hd : d ≠ 0)
    (hu : ∀ q ∈ U, q.fst < d) (hs : d ≤ a + b)
    (hx : e.e F (right F a) x = x) (hy : e.e F (right F b) y = y) :
    e.e F U (x * y) = 0 := by
  refine e.disjoint_range F c (right_cell F hd) (disjoint_left.mpr ?_)
    (e.mul F (right_cell F ha) (right_cell F hb) (right_cell F hd) ?_ hx hy)
  · exact fun _ hq h => (hu _ hq).not_gt ((mem_right F d _).mp h)
  · rintro _ ⟨_,hq,_,hr,rfl⟩
    rw [mem_right] at hq hr ⊢
    exact hs.trans_lt (add_lt_add hq hr)

def ups : Subalgebra K A where
  carrier := {x | Up F e x}
  add_mem' hx hy U c h := by rw [map_add, hx U c h, hy U c h, add_zero]
  mul_mem' hx hy U c := by
    rintro ⟨d,hd,h⟩
    have a := div_neg_of_neg_of_pos hd (show (0:ℝ) < 2 from zero_lt_two)
    exact far_mul F e c a.ne a.ne hd.ne h (by rw [add_halves])
      (stays F e hx a) (stays F e hy a)
  algebraMap_mem' k U c := by
    rintro ⟨d,hd,h⟩
    have h0 : 0 ∉ U := fun hg => hd.not_gt (h _ hg)
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h0, smul_zero]

def Static (x : A) : Prop :=
  Up F e x ∧ ∀ U, IsCell U → PosBand U → e.e F U x = 0

lemma tail {x : A} (hx : Static F e x) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    e.e F (right F b) (e.e F (right F a) x) = e.e F (right F a) x := by
  have h := split F e hb.ne' (e.e F (right F a) x)
  have c := (left_cell F hb.ne').inter (right_cell F ha.ne')
  have p : PosBand (left F b ∩ right F a) :=
    ⟨a,b,ha, fun _ ⟨h,g⟩ => ⟨(mem_right F _ _).mp g, (mem_left F _ _).mp h⟩⟩
  rwa [e.inter F (left_cell F hb.ne') (right_cell F ha.ne'), hx.2 _ c p, zero_add] at h

lemma comm {U V} (c : IsCell U) (d : IsCell V) (x : A) :
    e.e F U (e.e F V x) = e.e F V (e.e F U x) := by
  rw [e.inter F c d, e.inter F d c, inter_comm]

lemma static_mul {x y : A} (hx : Static F e x) (hy : Static F e y) :
    Static F e (x*y) := by
  refine ⟨(ups F e).mul_mem hx.1 hy.1, ?_⟩
  rintro U c ⟨a,b,ha,h⟩
  let d := max b 1
  have hd : 0 < d := lt_max_of_lt_right zero_lt_one
  have hu : ∀ q ∈ U, q.fst < d := fun q hq => (h hq).2.trans_le (le_max_left ..)
  have hp := add_pos hd zero_lt_one
  have hn : (-1:ℝ) < 0 := neg_one_lt_zero
  have ht := half_pos ha
  rw [← split F e ht.ne' x, add_mul, map_add]
  rw [far_mul F e c hp.ne' hn.ne hd.ne' hu (by linarith)
    (tail F e hx ht hp) (stays F e hy.1 hn), add_zero]
  rw [← split F e ht.ne' y, mul_add, map_add]
  have l := left_cell F ht.ne'
  have hstay := comm F e (right_cell F hn.ne) l x
  rw [stays F e hx.1 hn] at hstay
  rw [far_mul F e c hn.ne hp.ne' hd.ne' hu (by linarith)
    hstay (tail F e hy ht hp), add_zero]
  refine e.disjoint_range F c (left_cell F ha.ne') (disjoint_left.mpr ?_)
    (e.mul F l l (left_cell F ha.ne') ?_ (e.idempotent F l x) (e.idempotent F l y))
  · exact fun _ hq hh => (h hq).1.not_gt ((mem_left F ..).mp hh)
  · rintro _ ⟨q,hq,r,hr,rfl⟩
    rw [mem_left] at hq hr ⊢
    exact (add_lt_add hq hr).trans_le (add_halves a).le

def statics : Subalgebra K A where
  carrier := {x | Static F e x}
  add_mem' hx hy := ⟨(ups F e).add_mem hx.1 hy.1, fun U c h => by
    rw [map_add, hx.2 U c h, hy.2 U c h, add_zero]⟩
  mul_mem' := static_mul F e
  algebraMap_mem' k := ⟨(ups F e).algebraMap_mem k, by
    rintro U c ⟨a,b,ha,h⟩
    have h0 : 0 ∉ U := fun hg => ha.not_gt (h hg).1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, e.one_zero F c h0, smul_zero]⟩

end DC

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof

namespace OAI.NumberTheory.RankCircuits.Spectrum.World

open Set DeskTheory.Proof
open scoped Pointwise

variable {S : Scene} {p : Nat.Primes} {α β : Type} (w : World S p α)

lemma proj_ghost_dc (F : Frame S) {U} (c : IsCell U) (f) (j : ℤ) :
    W.ghost j (w.proj F U f) =
    w.M.act.e F (((p.val:ℝ)^j) • U) (w.x.val (fun a => W.ghost j (f a))) :=
  (w.M.ghost_e F c _ j).trans (congrArg _ (w.x.ghost_wval f j))

lemma vanishA_int (F : Frame S) {U} (c : IsCell U) (f : α → ℤ)
    (h : w.proj F U (fun a => (f a : Ainf p)) = 0) :
    w.M.act.e F U (w.x.val (fun a => (f a : Cp p))) = 0 := by
  have hh := congrArg (W.ghost 0) h
  rwa [w.proj_ghost_dc F c, zpow_zero, one_smul, map_zero,
    show (fun a => W.ghost 0 (f a : Ainf p)) = (fun a => (f a : Cp p)) from
      funext fun _ => map_intCast ..] at hh

/-- To prove forwardness, it suffices (at finite alphabet) to check the vanishing
of strictly negative projections at the A-level on a separating family. -/
lemma forward_of_sep [Finite α]
    (sep : ∀ (F : Frame S) (a b : α), a ≠ b →
      ∃ g : α → Cp p, DC.Up F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Forward := by
  intro F U c h f
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.ups F w.M.act).comap w.x.val)
    (fun a => W.ghost j (f a))
    (fun a b hn => sep F a b (by rintro rfl; exact hn rfl))
  exact hg _ (c.smul r) (DC.negative_smul h r)

/-- Signal vanishes on positive bands for any payload. -/
def Vanish (f : α → β) : Prop :=
  ∀ (F : Frame S) (U : Set F.M), IsCell U → PosBand U →
    ∀ g : β → Ainf p, w.proj F U (g ∘ f) = 0

/-- A separating family suffices, at A-level. -/
lemma vanish_of_static_sep [Finite α] {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b →
      ∃ g : α → Cp p, DC.Static F w.M.act (w.x.val g) ∧ g a ≠ g b) :
    w.Vanish f := by
  intro F U c h g
  refine W.ext fun j => ?_
  rw [w.proj_ghost_dc F c, map_zero]
  have r := Model.scale_pos p j
  have hg := mem_of_sep ((DC.statics F w.M.act).comap w.x.val)
    (fun a => W.ghost j (g (f a)))
    (fun a b hn => sep F a b (fun eq => hn (congrArg (fun x => W.ghost j (g x)) eq)))
  exact hg.2 _ (c.smul r) (DC.pos_smul h r)

variable {w}

lemma Forward.up_dc [Finite α] (hw : w.Forward) (F : Frame S) (g : α → Cp p) :
    DC.Up F w.M.act (w.x.val g) := by
  classical
  exact mem_of_sep ((DC.ups F w.M.act).comap w.x.val) g fun a b hab =>
    let t (x : α) : ℤ := if g x = g a then 1 else 0
    ⟨fun x => (t x : Cp p),
      fun U c h => w.vanishA_int F c t (hw F U c h _), by simp [t, hab.symm]⟩

lemma Vanish.comp {γ : Type} {f : α → β}
    (h : w.Vanish f) (g : β → γ) : w.Vanish (g ∘ f) :=
  fun F U c p l => h F U c p (l ∘ g)

lemma Vanish.carry {γ : Type} {w' : World S p γ} {f : α → β} {g : γ → β}
    (h : w.Vanish f) (hc : w.Carries f w' g) : w'.Vanish g :=
  fun F U c p l => hc.zero F U c p.hBd l (h F U c p l)

/-- A separating family suffices, at W-level (integer payload tests). -/
lemma vanish_of_sep [Finite α] (hw : w.Forward) {f : α → β}
    (sep : ∀ (F : Frame S) (a b : α), f a ≠ f b → ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0) :
    w.Vanish f := by
  apply vanish_of_static_sep
  intro F a b hab
  obtain ⟨g, ne, h⟩ := sep F a b hab
  exact ⟨fun i => (g i : Cp p),
    ⟨hw.up_dc F _, fun U c p => w.vanishA_int F c g (h U c p)⟩,
    fun e => ne (Int.cast_injective e)⟩

theorem vanish_int_iff [Finite α] (hw : w.Forward) (f : α → ℤ) :
    w.Vanish f ↔ ∀ F U, IsCell U → PosBand U →
      w.proj F U (fun a => (f a : Ainf p)) = 0 :=
  ⟨fun h F U c p => h F U c p Int.cast,
    fun h => vanish_of_sep hw (fun F _ _ ne => ⟨_, ne, h F⟩)⟩

lemma vanish_proj_of_slabs (F : Frame S) {g : α → Ainf p}
    (h : ∀ b, w.proj F (F.slab b) g = 0)
    (G : Frame S) {U} (c : IsCell U) (hp : PosBand U) :
    w.proj G U g = 0 := by
  obtain ⟨a,b,ha,hb⟩ := hp
  let k : Band := ⟨a,max b (a+1),ha,lt_max_of_lt_right (by linarith)⟩
  have sub : U ⊆ G.slab k := fun _ hx => ⟨(hb hx).1, (hb hx).2.trans_le (le_max_left ..)⟩
  have h0 : w.M.wact.e G (G.slab k) (w.x.wval g) = 0 :=
    (w.M.wact.cross_eq (G.slab_tandem F k) _).trans (h k)
  have := congrArg (w.M.wact.e G U) h0
  rw [w.M.wact.inter G c (G.slab_cell k), inter_eq_left.mpr sub, map_zero] at this
  exact this

lemma Vanish.separate {f : α → β} (h : w.Vanish f)
    (F : Frame S) {a b} (ne : f a ≠ f b) :
    ∃ g : α → ℤ, g a ≠ g b ∧
      ∀ U, IsCell U → PosBand U → w.proj F U (fun i => (g i : Ainf p)) = 0 := by
  classical
  let t (x : β) : ℤ := if x = f b then 1 else 0
  exact ⟨t ∘ f, by simp [t, ne], fun U c hp => h F U c hp (fun x => (t x : Ainf p))⟩

lemma Vanish.prod [Finite α] {γ : Type} {f : α → β} {g : α → γ}
    (hf : w.Vanish f) (hg : w.Vanish g) (hw : w.Forward) :
    w.Vanish (fun a => (f a, g a)) :=
  vanish_of_sep hw fun F a b ne => by
    by_cases h : f a = f b
    · exact hg.separate F (fun h' => ne (Prod.ext h h'))
    · exact hf.separate F h

lemma vanish_pi [Finite α] {I : Type} {X : I → Type} (hw : w.Forward) {f : α → ∀ i, X i}
    (h : ∀ i, w.Vanish (fun a => f a i)) : w.Vanish f :=
  vanish_of_sep hw fun F _ _ ne => by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    exact (h i).separate F hi

lemma vanish_const [Finite α] (b : β) : w.Vanish (fun _ => b) :=
  vanish_of_static_sep w fun _ _ _ ne => (ne rfl).elim

private lemma deepZero (k : ℕ) (h : ℝ) :
    W.Deep k h (0 : W p w.M.A) := by
  have e : W.D (0 : W p w.M.A) = 0 := by
    apply W.seq_inj
    rw [W.seq_D, map_zero, W.delta_zero]
  intro m _ j _
  rw [Function.iterate_fixed e, map_zero, norm_zero]
  exact (Real.exp_pos _).le

lemma Vanish.quiet {f : α → β} (h : w.Vanish f) : w.Quiet f := by
  intro l k F U c p
  exact ⟨1, zero_lt_one, by rw [h F U c p l]; exact deepZero (w := w) k 1⟩

end OAI.NumberTheory.RankCircuits.Spectrum.World

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Desk

open Spectrum

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α A B : Type} {x : Desk P α}

lemma Vanish.world {f : α → A} (h : x.Vanish f) (v : FinPlace K) :
    (x.world v).Vanish f := h v

lemma vanish_const (x : Desk P α) (a : A) : x.Vanish (fun _ => a) :=
  have := x.finite
  fun _ => World.vanish_const _

variable [Probing P]

lemma vanish_int_iff (x : Desk P α) (f : α → ℤ) :
    x.Vanish f ↔ ∀ v F U, IsCell U → PosBand U →
      (x.world v).proj F U (fun a => (f a : Ainf v.1)) = 0 :=
  have := x.finite
  forall_congr' fun v => World.vanish_int_iff (x.forward v) f

lemma Vanish.prod {f : α → A} {g : α → B}
    (hf : x.Vanish f) (hg : x.Vanish g) :
    x.Vanish (fun a => (f a, g a)) :=
  have := x.finite
  fun v => (hf.world v).prod (hg.world v) (x.forward v)

lemma vanish_pi {I : Type} {X : I → Type} {f : α → ∀ i, X i}
    (h : ∀ i, x.Vanish (fun a => f a i)) : x.Vanish f :=
  have := x.finite
  fun v => World.vanish_pi (x.forward v) (fun i => (h i).world v)

variable [Grading P]

/-- World vanishing at even one place forces zero entropy (for this signal). -/
lemma H_zero_of_vanish {f : α → A} (v : FinPlace K)
    (h : (x.world v).Vanish f) : x.H f = 0 := by
  obtain ⟨y, hy⟩ := Grading.image x f
  rw [← hy.e]
  apply Probing.quiet y v
  have := y.nonempty
  obtain ⟨g, hg⟩ :=
    (show Function.Injective ((↑) : Set.range f → A) from Subtype.val_injective).hasLeftInverse
  rw [← hg.id]
  exact ((h.carry (hy.carry v)).comp g).quiet

lemma Vanish.H_zero {f : α → A} (h : x.Vanish f) : x.H f = 0 :=
  H_zero_of_vanish Classical.ofNonempty (h.world _)

end OAI.NumberTheory.RankCircuits.DeskTheory.Desk
