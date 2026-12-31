module

public import OAI.NumberTheory.Langlands.Arrows.Scene.Windows
public import OAI.NumberTheory.Langlands.GPCat
import OAI.NumberTheory.Langlands.ArrowSys.Pair
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.BTBasic

/-!
# Horizontal category (P7)

There is one horizontal category per scene (e.g. per geometry in
the entropy application). Its objects are rows, and `W.eval h`
takes it into the window of height `h`. Morphisms extend the row
morphisms via `W.inc`; we take all compatible families of morphisms
in windows. Compatibility is phrased using the vertical comparisons
of predicates: the graphs satisfy all such comparisons. This is
stable by composition, addition and inversion.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac

variable {C D : Ac} [Abel D] (F : AF C D) {X Y : C}

private theorem prodSb_via_inv (S : Sb (F X)) (T : Sb (F Y)) :
    F.prodSb S T = (F.bipIso X Y).inv.push (S.prod T) := by
  rw [← IsoA.pull_eq_push]
  ext v
  rw [mem_prodSb, Mor.mem_pull, Sb.mem_prod, ← Mor.seq_apply, ← Mor.seq_apply,
    bipIso_hom_fst, bipIso_hom_snd]

private theorem graphSb_via_shear (f : Mor X Y) :
    F.graphSb (F.map f) =
      (F.map (bip.shear f).hom).push (F.prodSb ⊤ ⊥) := by
  change _ = (F.iso (bip.shear f)).hom.push _
  rw [IsoA.push_eq_pull]
  change _ = (F.map (bip.shear f).inv).pull _
  ext v
  simp [bip.shear, map_lift_apply, ← sub_eq_add_neg, sub_eq_zero]
  exact eq_comm

end OAI.NumberTheory.Langlands.AF

namespace OAI.NumberTheory.Langlands.Arrows.Scene.Windows

open scoped Ac

variable {C : Ac.{0}} {S : Scene C} (W : S.Windows) {X Y : C}

/-! ## Positive windows -/

section
variable (h : ℝ)

/-- Window of width `h`, based at 0. Read as width 0 for negative `h`. -/
@[implicit_reducible] def dual : AF C W.D :=
  W.win.seq (Win.eval W.D 0 h)

/-- Read back a predicate, from the window. -/
def read : Sb (W.dual h X) → S.P X :=
  (W.lens 0 h).read

@[simp] theorem read_le_read {u v : Sb (W.dual h X)} :
    W.read h u ≤ W.read h v ↔ u ≤ v :=
  (W.lens 0 h).read_le_read

theorem read_injective : Function.Injective (W.read h (X := X)) :=
  (W.lens 0 h).read_injective

@[simp] theorem read_inj {u v : Sb (W.dual h X)} :
    W.read h u = W.read h v ↔ u = v :=
  (W.read_injective h).eq_iff

@[simp] theorem read_inf (u v : Sb (W.dual h X)) :
    W.read h (u ⊓ v) = W.read h u ⊓ W.read h v :=
  (W.lens 0 h).read_inf u v

@[simp] theorem read_sup (u v : Sb (W.dual h X)) :
    W.read h (u ⊔ v) = W.read h u ⊔ W.read h v :=
  (W.lens 0 h).read_sup u v

@[simp] theorem read_bot (X : C) : W.read h (X := X) ⊥ = 0 :=
  ((W.lens 0 h).read_bot X).trans (S.anchor_zero X)

@[simp] theorem read_top (X : C) : W.read h ⊤ = S.anchor X (max 0 h) :=
  (W.lens 0 h).read_top X

theorem read_nonneg (u : Sb (W.dual h X)) : 0 ≤ W.read h u := by
  rw [← W.read_bot h X, W.read_le_read]; exact bot_le

theorem read_le (u : Sb (W.dual h X)) :
    W.read h u ≤ S.anchor X (max 0 h) :=
  (W.lens 0 h).read_le_anchor u

theorem sb_eq_rk (u : Sb (W.dual h X)) : (len W.D).sb u = rk (W.read h u) := by
  simpa only [read, zero_mul, sub_zero] using (W.lens 0 h).len_sb u

theorem test (f : Mor X Y) (u v) :
    ((W.dual h).map f).push u ≤ v ↔ S.arrow.arr (W.read h u) f (W.read h v) :=
  (W.lens 0 h).test f u v

theorem read_prodSb (u : Sb (W.dual h X)) (v : Sb (W.dual h Y)) :
    W.read h ((W.dual h).prodSb u v) = S.arrow.pair (W.read h u) (W.read h v) := by
  rw [AF.prodSb_via_inv]
  exact (W.lens 0 h).read_prod u v

theorem read_tr (e : IsoA X Y) (u : Sb (W.dual h X)) :
    W.read h (((W.dual h).map e.hom).push u) = S.arrow.tr e (W.read h u) :=
  (W.lens 0 h).read_tr e u

theorem read_graphSb_map (f : Mor X Y) :
    W.read h ((W.dual h).graphSb ((W.dual h).map f)) =
      S.arrow.tr (bip.shear f) (S.arrow.pair (S.anchor X (max 0 h)) 0) := by
  rw [AF.graphSb_via_shear, read_tr, read_prodSb, read_top, read_bot]

/-- Encode a point in the window. Only use when in bounds. -/
def write (x : S.P X) : Sb (W.dual h X) := Function.invFun (W.read h) x

@[simp] theorem write_read (u : Sb (W.dual h X)) : W.write h (W.read h u) = u :=
  Function.leftInverse_invFun (W.read_injective h) u

theorem read_write {x : S.P X} (hx : 0 ≤ x) (h' : x ≤ S.anchor X (max 0 h)) :
    W.read h (W.write h x) = x := by
  have : x ∈ Set.range ((W.lens 0 h).read (X := X)) := by
    rw [W.range_read, S.anchor_zero]; exact ⟨hx, h'⟩
  exact Function.invFun_eq this

end

/-! ## Comparisons across windows -/

-- Work in scene. Names scoped locally to avoid clashes with later
-- general API.
private theorem pair_le_shift {x x' : S.P X} {y y' : S.P Y} {t : ℝ} :
    S.arrow.pair x y ≤ BT.shift (S.arrow.pair x' y') t ↔
      x ≤ BT.shift x' t ∧ y ≤ BT.shift y' t := by
  constructor
  · intro h
    have lf := S.arrow.anti_left (S.arr_shift t (S.arrow.pair_fst x' y')) h
    have rt := S.arrow.anti_left (S.arr_shift t (S.arrow.pair_snd x' y')) h
    simpa only [bip.inl_fst, bip.inr_snd, S.arrow.arr_id] using
      And.intro (S.arrow.pair_arr.mp lf).1 (S.arrow.pair_arr.mp rt).2
  · rintro ⟨h, k⟩
    rw [← S.arrow.arr_id, S.arrow.pair_arr, Mor.seq_aid, Mor.seq_aid]
    exact ⟨S.arrow.anti_left (S.arr_shift t (S.arrow.pair_inl x' y')) h,
      S.arrow.anti_left (S.arr_shift t (S.arrow.pair_inr x' y')) k⟩

private theorem tr_le_shift (e : IsoA X Y) {x y : S.P X} {t : ℝ} (h : x ≤ BT.shift y t) :
    S.arrow.tr e x ≤ BT.shift (S.arrow.tr e y) t := by
  simpa only [e.inv_hom, S.arrow.arr_id] using S.arrow.arr_seq (S.arrow.tr_inv e x)
    (S.arrow.anti_left (S.arr_shift t (S.arrow.tr_hom e y)) h)


/-- Valid vertical step: can move predicate at width `a` to
width `b` after shifting down by `t`. -/
structure Step (a b t : ℝ) : Prop where
  nonneg : 0 ≤ t
  le : max 0 a ≤ max 0 b + t

/-- Vertical comparison between two predicates. -/
def Cross (a b t : ℝ) (u : Sb (W.dual a X)) (v : Sb (W.dual b X)) : Prop :=
  W.read a u ≤ BT.shift (W.read b v) t

namespace Cross

variable {a b t : ℝ}

private theorem anchors (s : Step a b t) :
    S.anchor X (max 0 a) ≤ BT.shift (S.anchor X (max 0 b)) t := by
  rw [anchor, anchor, shift_shift]
  exact shift_mono le_rfl s.le

theorem bot (s : Step a b t) (X : C) : W.Cross (X := X) a b t ⊥ ⊥ := by
  rw [Cross, read_bot, read_bot]
  exact le_shift _ s.nonneg

theorem top (s : Step a b t) (X : C) : W.Cross (X := X) a b t ⊤ ⊤ := by
  rw [Cross, read_top, read_top]
  exact anchors s

theorem graph (s : Step a b t) (f : Mor X Y) :
    W.Cross a b t
      ((W.dual a).graphSb ((W.dual a).map f))
      ((W.dual b).graphSb ((W.dual b).map f)) := by
  rw [Cross, read_graphSb_map, read_graphSb_map]
  apply tr_le_shift
  exact pair_le_shift.mpr ⟨anchors s, le_shift _ s.nonneg⟩

variable {W} {u u' : Sb (W.dual a X)} {v v' : Sb (W.dual b X)}

theorem inf (h : W.Cross a b t u v) (k : W.Cross a b t u' v') :
    W.Cross a b t (u ⊓ u') (v ⊓ v') := by
  rw [Cross, read_inf, read_inf, shift_inf]
  exact inf_le_inf h k

theorem sup (h : W.Cross a b t u v) (k : W.Cross a b t u' v') :
    W.Cross a b t (u ⊔ u') (v ⊔ v') := by
  rw [Cross, read_sup, read_sup, shift_sup]
  exact sup_le_sup h k

theorem prod_iff {u₂ : Sb (W.dual a Y)} {v₂ : Sb (W.dual b Y)} :
    W.Cross a b t ((W.dual a).prodSb u u₂) ((W.dual b).prodSb v v₂) ↔
      W.Cross a b t u v ∧ W.Cross a b t u₂ v₂ := by
  rw [Cross, read_prodSb, read_prodSb]
  exact pair_le_shift

end Cross

/-- Good predicates for data related by selected comparisons.
The horizontal category uses all valid comparisons. -/
def gpCross {I : Type} (w : I → ℝ) (r : I → I → ℝ → Prop)
    (s : ∀ {i j t}, r i j t → Step (w i) (w j) t) :
    GP (fun i => W.dual (w i)) where
  Good U := ∀ ⦃i j t⦄, r i j t → W.Cross (w i) (w j) t (U i) (U j)
  bot _ := fun _ _ _ p => Cross.bot W (s p) _
  top _ := fun _ _ _ p => Cross.top W (s p) _
  inf h k := fun _ _ _ p => Cross.inf (h p) (k p)
  sup h k := fun _ _ _ p => Cross.sup (h p) (k p)
  prod_iff _ _ := ⟨
    fun h => ⟨fun _ _ _ p => (Cross.prod_iff.mp (h p)).1,
      fun _ _ _ p => (Cross.prod_iff.mp (h p)).2⟩,
    fun h _ _ _ p => Cross.prod_iff.mpr ⟨h.1 p, h.2 p⟩⟩
  graph f := fun _ _ _ p => Cross.graph W (s p) f

/-! ## The horizontal category and evaluation functors -/

/-- Predicate families satisfying all vertical comparisons. -/
def gp : GP W.dual := W.gpCross (fun h => h) Step (fun p => p)

def Coherent (u : ∀ h, Sb (W.dual h X)) : Prop :=
  ∀ ⦃a b t⦄, Step a b t → W.Cross a b t (u a) (u b)

def Horizontal (f : ∀ h, Mor (W.dual h X) (W.dual h Y)) : Prop :=
  W.Coherent fun h => (W.dual h).graphSb (f h)

/-- Horizontal category. -/
@[implicit_reducible] def HC : Ac := W.gp.cat

@[implicit_reducible] def inc : AF C W.HC := W.gp.inc

@[implicit_reducible] def row (X : W.HC) : C := W.gp.base X

@[simp] theorem row_inc (X : C) : W.row (W.inc X) = X := rfl
@[simp] theorem inc_row (X : W.HC) : W.inc (W.row X) = X := rfl

/-- Evaluate in one window. -/
@[implicit_reducible] def eval (h : ℝ) : AF W.HC W.D :=
  { W.gp.eval h with obj := fun X => W.dual h (W.row X) }

theorem eval_inc (h : ℝ) (X : C) : W.eval h (W.inc X) = W.dual h X := rfl

@[simp] theorem eval_map_inc (h : ℝ) (f : Mor X Y) :
    (W.eval h).map (W.inc.map f) = (W.dual h).map f := rfl

theorem horizontal (f : Mor (W.inc X) (W.inc Y)) :
    W.Horizontal (X := X) (Y := Y) fun h => (W.eval h).map f :=
  W.gp.arrow f

def mkMor (f) (hf : W.Horizontal (X := X) (Y := Y) f) :
    Mor (W.inc X) (W.inc Y) :=
  W.gp.ofArrow f hf

@[simp] theorem eval_map_mkMor (f) (hf : W.Horizontal (X := X) (Y := Y) f) (h : ℝ) :
    (W.eval h).map (W.mkMor f hf) = f h := rfl

theorem mor_ext {X Y : W.HC} {f g : Mor X Y}
    (h : ∀ a, (W.eval a).map f = (W.eval a).map g) : f = g :=
  W.gp.mor_ext h

theorem reflects {X Y : W.HC} (f : Mor X Y)
    (h : ∀ a, ((W.eval a).map f).IsIso) : f.IsIso :=
  W.gp.reflects f h

/-! ## Horizontal arrows respect comparisons -/

section
variable {a b t : ℝ}

namespace Cross

private def two (a b : ℝ) : Bool → ℝ
  | false => a
  | true => b

private def gp (s : Step a b t) : GP (fun i => W.dual (two a b i)) :=
  W.gpCross (two a b) (fun i j t' => i = false ∧ j = true ∧ t' = t)
    (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact s)

private theorem good (s : Step a b t) (u : ∀ i, Sb (W.dual (two a b i) X)) :
    (gp W s).Good u ↔ W.Cross a b t (u false) (u true) := by
  refine ⟨fun h => h (i := false) (j := true) ⟨rfl, rfl, rfl⟩, ?_⟩
  rintro h _ _ _ ⟨rfl, rfl, rfl⟩
  exact h

private theorem arrow (s : Step a b t) (f : Mor (W.inc X) (W.inc Y)) :
    (gp W s).Arrow (X := X) (Y := Y) fun i => (W.eval (two a b i)).map f :=
  (good W s _).mpr (W.horizontal f s)

variable {W}

theorem push (s : Step a b t) (f : Mor (W.inc X) (W.inc Y))
    {u v} (h : W.Cross a b t u v) :
    W.Cross (X := Y) a b t (((W.eval a).map f).push u) (((W.eval b).map f).push v) := by
  let p : ∀ i, Sb (W.dual (two a b i) X) := Bool.rec u v
  exact (good W s _).mp ((gp W s).push (arrow W s f) ((good W s p).mpr h))

theorem pull (s : Step a b t) (f : Mor (W.inc X) (W.inc Y))
    {u v} (h : W.Cross a b t u v) :
    W.Cross (X := X) a b t (((W.eval a).map f).pull u) (((W.eval b).map f).pull v) := by
  let p : ∀ i, Sb (W.dual (two a b i) Y) := Bool.rec u v
  exact (good W s _).mp ((gp W s).pull (arrow W s f) ((good W s p).mpr h))

end Cross

end

/-! ## Vertical maps: Galois pair for the step -/

/-- Drop by `t` in height (and clip at 0); use with `Step a b t`. -/
def drop (a b t : ℝ) (u : Sb (W.dual a X)) : Sb (W.dual b X) :=
  W.write b (BT.shift (W.read a u) (-t) ⊔ 0)

/-- Right adjoint to `drop`. -/
def trim (a b t : ℝ) (v : Sb (W.dual b X)) : Sb (W.dual a X) :=
  W.write a (BT.shift (W.read b v) t ⊓ S.anchor X (max 0 a))

variable {a b t : ℝ}

private theorem anchor_max_nonneg (S : Scene C) (X : C) (a : ℝ) :
    0 ≤ S.anchor X (max 0 a) :=
  (S.anchor_zero X).ge.trans (S.anchor_mono X (le_max_left ..))

theorem read_drop (s : Step a b t) (u : Sb (W.dual a X)) :
    W.read b (W.drop a b t u) = BT.shift (W.read a u) (-t) ⊔ 0 := by
  have ht : S.anchor X (max 0 a) ≤ BT.shift (S.anchor X (max 0 b)) t := by
    rw [anchor, anchor, shift_shift]
    exact shift_mono le_rfl s.le
  exact W.read_write _ le_sup_right
    (sup_le (le_shift_iff.mp ((W.read_le _ u).trans ht)) (anchor_max_nonneg ..))

theorem read_trim (s : Step a b t) (v : Sb (W.dual b X)) :
    W.read a (W.trim a b t v) = BT.shift (W.read b v) t ⊓ S.anchor X (max 0 a) :=
  W.read_write _ (le_inf ((W.read_nonneg _ v).trans (le_shift _ s.nonneg))
    (anchor_max_nonneg ..)) inf_le_right

theorem drop_le (s : Step a b t) {u : Sb (W.dual a X)} {v} :
    W.drop a b t u ≤ v ↔ W.Cross a b t u v := by
  rw [← W.read_le_read, W.read_drop s, sup_le_iff,
    and_iff_left (W.read_nonneg _ v), ← le_shift_iff, Cross]

theorem le_trim (s : Step a b t) {u : Sb (W.dual a X)} {v} :
    u ≤ W.trim a b t v ↔ W.Cross a b t u v := by
  rw [← W.read_le_read, W.read_trim s, le_inf_iff, and_iff_left (W.read_le _ u), Cross]

theorem gc_drop_trim (s : Step a b t) :
    GaloisConnection (W.drop (X := X) a b t) (W.trim a b t) :=
  fun _ _ => (W.drop_le s).trans (W.le_trim s).symm

section Mor

variable (s : Step a b t) (f : Mor (W.inc X) (W.inc Y))
include s

theorem cross_push (u : Sb (W.dual a X)) (v : Sb (W.dual b Y)) :
    W.Cross a b t (((W.eval a).map f).push u) v ↔
      W.Cross a b t u (((W.eval b).map f).pull v) := by
  constructor
  · intro h
    rw [← W.le_trim s]
    exact (Mor.push_le_iff.mp le_rfl).trans ((W.le_trim s).mpr (h.pull s f))
  · intro h
    rw [← W.drop_le s]
    exact ((W.drop_le s).mpr (h.push s f)).trans (Mor.push_le_iff.mpr le_rfl)

theorem drop_push (u : Sb (W.dual a X)) :
    W.drop a b t (((W.eval a).map f).push u) =
      ((W.eval b).map f).push (W.drop a b t u) := by
  apply eq_of_forall_ge_iff
  intro v
  rw [W.drop_le s, Mor.push_le_iff, W.drop_le s]
  exact W.cross_push s f u v

theorem trim_pull (v : Sb (W.dual b Y)) :
    W.trim a b t (((W.eval b).map f).pull v) =
      ((W.eval a).map f).pull (W.trim a b t v) := by
  apply eq_of_forall_le_iff
  intro u
  rw [W.le_trim s, ← Mor.push_le_iff, W.le_trim s]
  exact (W.cross_push s f u v).symm

end Mor

theorem Step.rise (h : a ≤ b) : Step a b 0 :=
  ⟨le_rfl, by rw [add_zero]; exact max_le_max le_rfl h⟩

theorem Step.fall (h : a ≤ b) : Step b a (max 0 b - max 0 a) :=
  ⟨sub_nonneg.mpr (max_le_max le_rfl h), (add_sub_cancel ..).ge⟩

theorem drop_top (h : a ≤ b) (X : C) :
    W.drop (X := X) b a (max 0 b - max 0 a) ⊤ = ⊤ := by
  apply W.read_injective a
  rw [W.read_drop (.fall h), read_top, read_top, anchor, anchor, shift_shift,
    neg_sub, add_sub_cancel]
  exact sup_eq_left.mpr (anchor_max_nonneg ..)

theorem trim_bot (h : a ≤ b) (X : C) :
    W.trim (X := X) a b 0 ⊥ = ⊥ := by
  apply W.read_injective a
  rw [W.read_trim (.rise h), read_bot, read_bot, shift_zero]
  exact inf_eq_left.mpr (anchor_max_nonneg ..)

theorem drop_range (h : a ≤ b) (f : Mor (W.inc X) (W.inc Y)) :
    W.drop b a (max 0 b - max 0 a) ((W.eval b).map f).range =
      ((W.eval a).map f).range := by
  rw [← Mor.push_top, W.drop_push (.fall h), W.drop_top h, Mor.push_top]

theorem trim_ker (h : a ≤ b) (f : Mor (W.inc X) (W.inc Y)) :
    W.trim a b 0 ((W.eval b).map f).ker = ((W.eval a).map f).ker := by
  rw [← Mor.pull_bot, W.trim_pull (.rise h), W.trim_bot h, Mor.pull_bot]

end OAI.NumberTheory.Langlands.Arrows.Scene.Windows
