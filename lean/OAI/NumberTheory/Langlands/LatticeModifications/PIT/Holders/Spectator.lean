module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.WP
import OAI.NumberTheory.Langlands.LatticeModifications.Gadget.Exact
import OAI.NumberTheory.Langlands.DepthCuts
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# The spectator lemma

Thickness and strong joint detection are stable upon tensoring by a spectator
coupon (thick, with all ranks appropriately controlled).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Pillar Supply
open scoped Ac

namespace Holders

open CategoryTheory.Langlands

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p}
variable {s : Station I} {U : UFrame I} {x y w : Qty}
variable {c d e : Cash U} {X Y Z : Battery M} {A A' : h.Cuts X} {B B' : h.Cuts Y}

abbrev bundle (X Y : Battery M) : Battery M := fun i => X i ⊗ₒ Y i

def rect (h : Holders p) (A : h.Cuts X) (B : h.Cuts Y) : h.Cuts (bundle X Y) :=
  fun i => (h i).g.rect (A i) (B i)

/-- Rank bounded at the ratio of two cashes. -/
def Metered (h : Holders p) (c d : Cash U) (Y : Battery M) :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in U.f, (h i).g.rank (Y i) / d.unit i ≤ C / c.unit i

set_option backward.isDefEq.respectTransparency.types false in
theorem Metered.light (m : h.Metered c d Y)
    {L L' : h.Cuts Z} (l : c.Light A A')
    (g : ∀ᶠ i in U.f, gap (L i) (L' i) ≤ gap (A i) (A' i) * (h i).g.rank (Y i)) :
    d.Light L L' := by
  obtain ⟨C,_,hm⟩ := m
  have t := Tendsto.mul_const C l
  rw [zero_mul] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
  · exact d.pos.mono fun _ w => div_nonneg (gap_nonneg ..) w.le
  · filter_upwards [hm,g,d.pos] with i b gi w
    refine (div_le_div_of_nonneg_right gi w.le).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left b (gap_nonneg ..)

set_option backward.isDefEq.respectTransparency.types false in
theorem Metered.left (m : h.Metered c d Y) (l : c.Light A A') (B : h.Cuts Y) :
    d.Light (h.rect A B) (h.rect A' B) :=
  m.light l (.of_forall fun i => (h i).g.gap_left ..)

set_option backward.isDefEq.respectTransparency.types false in
theorem Metered.right (m : h.Metered c d X) (l : c.Light B B') (A : h.Cuts X) :
    d.Light (h.rect A B) (h.rect A B') :=
  m.light l (.of_forall fun i => (h i).g.gap_right ..)

theorem line_rect {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X Y : Battery M) :
    h.line (a+b) (bundle X Y) = h.rect (h.line a X) (h.line b Y) := by
  funext i
  dsimp [line]
  rw [mul_add]
  exact ((h i).g.rect_slice (mul_nonneg (h i).pos.le ha) (mul_nonneg (h i).pos.le hb) ..).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem Thick.rect (l : h.Thick c A) (r : h.Thick e B)
    (ml : h.Metered c d Y) (mr : h.Metered e d X) : h.Thick d (h.rect A B) := by
  obtain ⟨a,ha,l⟩ := l
  obtain ⟨b,hb,r⟩ := r
  refine ⟨_,add_nonneg ha hb,?_⟩
  rw [line_rect ha hb]
  exact (ml.left l _).trans (mr.right r _)

set_option backward.isDefEq.respectTransparency.types false in
theorem light_push (l : c.Light A A') (t : ℝ) : c.Light (h.push t A) (h.push t A') :=
  Cash.light_of_bound l (.of_forall fun _ => Mor.gap_push ..)

theorem push_line {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (X : Battery M) :
    h.push b (h.line a X) = h.line (a+b) X := by
  funext i
  dsimp [line]
  rw [mul_add]
  exact (h i).g.shift_slice (mul_nonneg (h i).pos.le ha) (mul_nonneg (h i).pos.le hb) _

theorem push_push {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (A : h.Cuts X) :
    h.push b (h.push a A) = h.push (a+b) A := by
  funext i
  unfold push
  rw [mul_add]
  exact ((h i).g.postpone_add (mul_nonneg (h i).pos.le ha) (mul_nonneg (h i).pos.le hb) _).symm

theorem push_rect (a : ℝ) (A : h.Cuts X) (B : h.Cuts Y) :
    h.push a (h.rect A B) = h.rect (h.push a A) B :=
  funext fun i => ((h i).g.shift_rect ..).symm

theorem Thick.push (l : h.Thick c A) {t : ℝ} (ht : 0 ≤ t) : h.Thick c (h.push t A) := by
  obtain ⟨a,ha,l⟩ := l
  refine ⟨_,add_nonneg ha ht,?_⟩
  rw [← push_line ha ht]
  exact light_push l _

theorem line_anti {a b : ℝ} (l : a ≤ b) (X : Battery M) (i) :
    h.line b X i ≤ h.line a X i :=
  Depths.D_anti (mul_le_mul_of_nonneg_left l (h i).pos.le) _

set_option backward.isDefEq.respectTransparency.types false in
theorem Thick.eventually (l : h.Thick c A) : ∀ᶠ a in atTop, c.Light (h.line a X) A := by
  obtain ⟨a,_,l⟩ := l
  exact (eventually_ge_atTop a).mono fun _ ge =>
    (Cash.light_of_le (.of_forall (line_anti ge X))).trans l

variable {J : Type*} [Fintype J] {V : J → Battery M}

def test (h : Holders p) (f : ∀ j i, Mor (X i) (V j i))
    (T : ∀ j, h.Cuts (V j)) : h.Cuts X :=
  fun i => Finset.univ.inf fun j => (h i).c.comap (f j i) (T j i)

set_option backward.isDefEq.respectTransparency.types false in
theorem light_test {T T' : ∀ j, h.Cuts (V j)}
    (l : ∀ j, c.Light (T j) (T' j)) (f : ∀ j i, Mor (X i) (V j i)) :
    c.Light (h.test f T) (h.test f T') :=
  Cash.light_inf fun j _ => Cash.light_of_bound (l j) (.of_forall fun _ => Mor.gap_pull ..)

set_option backward.isDefEq.respectTransparency.types false in
/-- Unshifted conclusion. Target rank bounds not needed. -/
theorem test_rect (deep : h.Deep U)
    (l : h.Thick c A) (r : h.Thick e B)
    {T : ∀ j, h.Cuts (V j)} (t : ∀ j, h.Thick c (T j))
    (ml : h.Metered c d Y) (mr : h.Metered e d X)
    (f : ∀ j i, Mor (X i) (V j i))
    (g : ∀ b : ℝ, 0 ≤ b → c.Light (h.test f (fun j => h.push b (T j))) (h.push b A)) :
    d.Light (h.test (V := fun j => bundle (V j) Y)
      (fun j i => f j i ▷ₐ Y i) (fun j => h.rect (T j) B)) (h.rect A B) := by
  obtain ⟨b,hb,hB⟩ := r
  obtain ⟨a,ha,hA,hT⟩ := ((eventually_ge_atTop 0).and
    (l.eventually.and (eventually_all.mpr fun j => (t j).eventually))).exists
  let A₀ : h.Cuts X := fun i => A i ⊔ h.line a X i
  let T₀ (j) : h.Cuts (V j) := fun i => T j i ⊔ h.line a _ i
  let B₀ : h.Cuts Y := fun i => B i ⊔ h.line b Y i
  have s : c.Light (h.test f (fun j => h.push b (T₀ j))) (h.push b A₀) :=
    ((light_test (fun j => light_push ((Cash.Light.refl _).sup_left (hT j)) b) f).trans
      (g b hb)).trans (light_push (Cash.light_of_le (.of_forall fun _ => le_sup_left)) b)
  have back : d.Light (h.rect A₀ B₀) (h.rect A B) :=
    (ml.left ((Cash.Light.refl _).sup_left hA) B₀).trans
      (mr.right ((Cash.Light.refl _).sup_left hB) A)
  have widen (j) : d.Light (h.rect (T j) B) (h.rect (T₀ j) B₀) :=
    Cash.light_of_le (.of_forall fun i => (h i).g.rect_mono le_sup_left le_sup_left)
  refine (light_test widen _).trans ((ml.light s ?_).trans back)
  filter_upwards [deep (a+b+b)] with i w
  rw [mul_add, mul_add] at w
  exact (h i).g.gap_comaps_rect (mul_nonneg (h i).pos.le ha) (mul_nonneg (h i).pos.le hb) w
    le_sup_right le_sup_right Finset.univ (fun j => f j i) (fun j => T₀ j i)
    (fun j => le_sup_right)

variable {T : ∀ j, h.Cuts (V j)} {f : ∀ j i, Mor (X i) (V j i)}

/-- Strong detection tensor extension. -/
theorem Detects.rect (z : h.Detects c V A f T) (deep : h.Deep U) (r : h.Thick e B)
    (ml : h.Metered c d Y) (mr : h.Metered e d X) (mt : ∀ j, h.Metered e d (V j)) :
    h.Detects d (fun j => bundle (V j) Y) (h.rect A B)
      (fun j i => f j i ▷ₐ Y i) (fun j => h.rect (T j) B) where
  thick := z.thick.rect r ml mr
  targets j := (z.targets j).rect r ml (mt j)
  pull t ht := by
    simp only [push_rect]
    apply test_rect deep (z.thick.push ht) r (fun j => (z.targets j).push ht) ml mr f
    intro b hb
    simp only [push_push ht hb]
    exact z.pull _ (add_nonneg ht hb)

section

variable {N : Ac} [Tensor N] {X₁ X₂ Y₁ Y₂ : N}
variable {C : Ac} [Abel C] [Measured C] [TauDepth C] [SemTensor C] [ProfileTensor C]
variable {G : Gadget N C} {u : Mor X₁ X₂}
variable {P P' : G.c.Cut X₁} {Q Q' : G.c.Cut X₂}

theorem move_gap (l : G.c.Moves P u Q) (l' : G.c.Moves P' u Q') :
    gap Q Q' = gap P P' := by
  rw [← l.eq, ← l'.eq, gap_eq, gap_eq, ← G.c.map_sup]
  exact congrArg₂ _ (G.c.map_size_iso l.iso _) (G.c.map_size_iso l.iso _)

private theorem move_shift (l : G.c.Moves P u Q) (a : ℝ) :
    G.c.Moves (G.postpone a P) u (G.postpone a Q) :=
  ⟨l.iso, by rw [← G.postpone_map, l.eq]⟩

private theorem move_slice (iso : u.IsIso) (a : ℝ) :
    G.c.Moves (G.slice a _) u (G.slice a _) := by
  rw [← G.postpone_top, ← G.postpone_top]
  exact move_shift ⟨iso, G.c.map_top iso⟩ _

theorem move_map {v : Mor Y₁ Y₂} (l : G.c.Moves P u Q) (iso : v.IsIso)
    {a : Mor X₁ Y₁} {b : Mor X₂ Y₂} (e : u ≫ₐ b = a ≫ₐ v) :
    G.c.Moves (G.c.map a P) v (G.c.map b Q) :=
  ⟨iso, by rw [← G.c.map_seq, ← e, G.c.map_seq,l.eq]⟩

omit [Fintype J] in
theorem move_sup (iso : u.IsIso) {p : J → G.c.Cut X₁} {q : J → G.c.Cut X₂}
    (l : ∀ j, G.c.Moves (p j) u (q j)) (t : Finset J) :
    G.c.Moves (t.sup p) u (t.sup q) := by
  classical
  refine ⟨iso, ?_⟩
  induction t using Finset.induction_on with
  | empty => simp
  | @insert j t _ ih => rw [Finset.sup_insert, Finset.sup_insert, G.c.map_sup, ih, (l j).eq]

private theorem move_tests (iso : u.IsIso) {V₁ V₂ : J → N}
    {p : ∀ j, G.c.Cut (V₁ j)} {q : ∀ j, G.c.Cut (V₂ j)}
    {a : ∀ j, Mor X₁ (V₁ j)} {b : ∀ j, Mor X₂ (V₂ j)}
    (l : ∀ j, ∃ v, G.c.Moves (p j) v (q j) ∧ u ≫ₐ b j = a j ≫ₐ v) :
    G.c.Moves (Finset.univ.inf fun j => G.c.comap (a j) (p j)) u
      (Finset.univ.inf fun j => G.c.comap (b j) (q j)) := by
  have k (D : G.c.Cut X₁) :
      (G.c.map u D ≤ Finset.univ.inf fun j => G.c.comap (b j) (q j)) ↔
        (D ≤ Finset.univ.inf fun j => G.c.comap (a j) (p j)) := by
    simp only [Finset.le_inf_iff, ← Palet.map_le]
    refine forall_congr' fun j => forall_congr' fun _ => ?_
    obtain ⟨v,m,e⟩ := l j
    rw [← G.c.map_seq,e,G.c.map_seq,← m.eq,G.c.map_iso_le m.iso]
  refine ⟨iso, le_antisymm ((k _).mpr le_rfl) ?_⟩
  have cm (D : G.c.Cut X₂) : G.c.map u (G.c.comap u D) = D := by
    simpa only [top_inf_eq,G.c.map_top iso] using G.c.map_inf_comap u ⊤ D
  refine (cm _).symm.trans_le ?_
  rw [G.c.map_iso_le iso, ← k, cm]

end

set_option backward.isDefEq.respectTransparency.types false in
theorem Thick.moves (t : h.Thick c A)
    (l : ∀ᶠ i in U.f, ∃ u, (h i).c.Moves (A i) u (B i)) : h.Thick c B := by
  obtain ⟨a,ha,k⟩ := t
  refine ⟨a,ha,Cash.light_of_bound k (l.mono fun i hi => ?_)⟩
  obtain ⟨u,m⟩ := hi
  exact (move_gap (move_slice m.iso _) m).le

set_option backward.isDefEq.respectTransparency.types false in
theorem Detects.moves (t : h.Detects c V A f T)
    {V' : J → Battery M} {T' : ∀ j, h.Cuts (V' j)} {g : ∀ j i, Mor (Y i) (V' j i)}
    (l : ∀ᶠ i in U.f, ∃ u, (h i).c.Moves (A i) u (B i) ∧ ∀ j, ∃ v,
      (h i).c.Moves (T j i) v (T' j i) ∧ u ≫ₐ g j i = f j i ≫ₐ v) :
    h.Detects c V' B g T' where
  thick := t.thick.moves (l.mono fun _ ⟨_,m,_⟩ => ⟨_,m⟩)
  targets j := (t.targets j).moves (l.mono fun _ ⟨_,_,k⟩ =>
    (k j).imp fun _ a => a.1)
  pull a ha := by
    refine Cash.light_of_bound (t.pull a ha) (l.mono fun i hi => ?_)
    obtain ⟨u,m,k⟩ := hi
    exact (move_gap (move_tests m.iso fun j => (k j).imp fun _ h =>
      ⟨move_shift h.1 _,h.2⟩) (move_shift m _)).le

set_option backward.isDefEq.respectTransparency.types false in
/-- Pay transport. -/
theorem Metered.transfer (m : h.Metered c d Z) (T : h.Cuts Z)
    {f : ∀ i, Mor (X i) (Y i)} (p : c.Light (fun i => (h i).c.map (f i) (A i)) B)
    {X' Y' : Battery M} {A' : h.Cuts X'} {B' : h.Cuts Y'} {g : ∀ i, Mor (X' i) (Y' i)}
    (l : ∀ᶠ i in U.f, ∃ u v,
      (h i).c.Moves ((h i).g.rect (A i) (T i)) u (A' i) ∧
      (h i).c.Moves ((h i).g.rect (B i) (T i)) v (B' i) ∧
      u ≫ₐ g i = (f i ▷ₐ Z i) ≫ₐ v) :
    d.Light (fun i => (h i).c.map (g i) (A' i)) B' := by
  refine Cash.light_of_bound (m.left p T) (l.mono fun i hi => ?_)
  obtain ⟨u,v,mu,mv,k⟩ := hi
  have t := move_map mu mv.iso k
  rw [Gadget.map_rect, Palet.map_aid] at t
  exact (move_gap t mv).le

set_option backward.isDefEq.respectTransparency.types false in
/-- Generation transport. -/
theorem Metered.cover (m : h.Metered c d Y) (B : h.Cuts Y)
    {f : ∀ j i, Mor (V j i) (X i)}
    (p : c.Light A (fun i => h.push 1 A i ⊔
      Finset.univ.sup fun j => (h i).c.map (f j i) (T j i)))
    {X' : Battery M} {A' : h.Cuts X'} {V' : J → Battery M}
    {T' : ∀ j, h.Cuts (V' j)} {g : ∀ j i, Mor (V' j i) (X' i)}
    (l : ∀ᶠ i in U.f, ∃ u,
      (h i).c.Moves ((h i).g.rect (A i) (B i)) u (A' i) ∧ ∀ j, ∃ v,
      (h i).c.Moves ((h i).g.rect (T j i) (B i)) v (T' j i) ∧
      v ≫ₐ g j i = (f j i ▷ₐ Y i) ≫ₐ u) :
    d.Light A' (fun i => h.push 1 A' i ⊔
      Finset.univ.sup fun j => (h i).c.map (g j i) (T' j i)) := by
  refine Cash.light_of_bound (m.left p B) (l.mono fun i hi => ?_)
  obtain ⟨u,mu,r⟩ := hi
  refine (move_gap mu ?_).le
  have distribute (t : Finset J) (b : J → (h i).c.Cut (X i)) :
      (h i).g.rect (t.sup b) (B i) = t.sup fun j => (h i).g.rect (b j) (B i) := by
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert _ _ _ ih => rw [Finset.sup_insert, Finset.sup_insert, Gadget.sup_rect, ih]
  unfold rect
  rw [Gadget.sup_rect,distribute]
  refine ⟨mu.iso, ?_⟩
  rw [Palet.map_sup]
  refine congrArg₂ (· ⊔ ·) ?_ ?_
  · have e := congrFun (push_rect 1 A B) i
    unfold rect at e
    rw [← e]
    exact (move_shift mu _).eq
  refine (move_sup mu.iso (fun j => ?_) _).eq
  obtain ⟨_,mv,k⟩ := r j
  have z := move_map mv mu.iso k
  rw [Gadget.map_rect, Palet.map_aid] at z
  exact z

end Holders

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
