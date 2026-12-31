module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Layer
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Blend
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.BlendGrain
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Nodes
import OAI.NumberTheory.Langlands.Win.WinLaw

/-!
# Leveling: stationary diagram from horizontal averaging
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

namespace Layer.Law
variable {C T : Ac} [Abel C] [Measured C] [Abel T] [Measured T]
  {V A G Y : Type} [Fintype V] [Fintype A]
  {D : Diagram C V (Option A) G} {F : Layer D Y}
  {W : World V (Option A) G} {s : V → Site A Y} {rd c : ℝ}
  (h : F.Law W s rd c) (B : Blend (A → ℝ) C T)

include h

theorem degree_agree (a) : W.degree a = degree s a := by
  simp [World.degree, World.dot, degree, total, h.same]

def boxWay (a : V → ℝ) : Runway A C where
  X x := D.box x a
  f x y := D.shrink x a y a
  rate := max (degree s a) 0
  len_eq hx := by rw [h.valid.len_box hx, h.degree_agree]
  self hx := h.valid.shrink_self hx _
  trans hyx hzy hz := h.valid.shrink_trans hyx hzy hz le_rfl le_rfl
  epic hyx hy := h.valid.shrink_epi hyx hy le_rfl
  disjoint e hw := h.valid.crt e hw _

def slabWay (v : V) (a b : ℝ) : Runway A C where
  X x := (D.loc v).slab x a b
  f x y := ((D.loc v).shrink x y).seg a b
  rate := max (b-a) 0 * W.n v
  len_eq hx := by rw [((h.valid.basic v).slab hx).len_all, ← mul_assoc, mul_comm]
  self hx := congrArg (fun f => Mor.seg f a b) ((h.valid.basic v).shrink_self hx)
  trans hyx hzy hz := congrArg (fun f => Mor.seg f a b)
    ((h.valid.basic v).shrink_trans hyx hzy hz)
  epic hyx hy := (h.valid.basic v).shrink_epi hyx hy _ _
  disjoint e hw := (h.valid.basic v).crt e hw _ _

def tray (v : V) (H : ℝ) : WinRack (A → ℝ) C where
  w i := (D.loc v).slab (node H i)
  bounded a b := ((h.slabWay v a b).rack H).bounded

def slabs (v : V) : Slabs T A where
  slab H := B.win (h.tray v H)
  shrink H K x := B.winImage (h.tray v H) (h.tray v K) (offset_step x)
    (fun _ => (D.loc v).shrink _ _)

theorem slabs_law (v : V) : (h.slabs B v).Law (s v).n where
  slab {H} hH := B.win_law _ fun i => by
    simpa only [width_node_of hH, h.same, tray] using (h.valid.basic v).slab (node_nonneg H i)
  action a b := (h.slabWay v a b).action B
  crt a b := (h.slabWay v a b).crt B

def level : Ground T V A Y where
  sl := h.slabs B
  box H a := B.obj ((h.boxWay a).rack H)
  shift a := (h.boxWay a).slide B
  raise H a b := B.image _ _ (fun i => i) fun i => D.shrink (node H i) a (node H i) b
  read v H a l t := B.image ((h.tray v H).seg l t) _ (fun i => i) fun _ => D.read v _ a l t
  grain v H := B.grain (h.tray v H) fun _ => F.g v _

theorem read_ab (v) {x} (hx : 0 ≤ width x) {a b} (hab : a ≤ b)
    {l} (hl : l ≤ a v) (t) :
    D.read v x a l t ≫ₐ D.shrink x a x b = D.read v x b l t := by
  rw [h.valid.read_shrink v le_rfl hx hab hl, (h.valid.basic v).shrink_self hx]
  exact Mor.aid_seq _

theorem square_ab {x y} (hyx : y ≤ x) (hy : 0 ≤ width y) {a b} (hab : a ≤ b) :
    D.shrink x a x b ≫ₐ D.shrink x b y b =
      D.shrink x a y a ≫ₐ D.shrink y a y b := by
  rw [h.valid.shrink_trans le_rfl hyx hy hab le_rfl,
    h.valid.shrink_trans hyx le_rfl hy le_rfl hab]

theorem vertical {H} {a b} (hab : a ≤ b) :
    ((h.level B).raise H a b).ker =
      Finset.univ.sup fun v => ((h.level B).read v H a (a v) (b v)).range := by
  let R := (h.boxWay a).rack H
  let S (v : V) : R.Subs := fun i => (D.read v (node H i) a (a v) (b v)).range
  calc
    _ = B.sub R (fun i => (D.shrink (node H i) a (node H i) b).ker) := B.ker_id ..
    _ = B.sub R (fun i => Finset.univ.sup fun v => S v i) :=
      B.sub_eq _ fun i => h.valid.floor_kernel (node_nonneg H i) hab
    _ = Finset.univ.sup (fun v => B.sub R (S v)) := (B.sup_sub R S).symm
    _ = _ := Finset.sup_congr rfl fun v _ => Eq.symm (B.range_id ..)

theorem sections : (h.level B).toSections.Law s where
  sl := h.slabs_law B
  box hH a := (h.boxWay a).len_obj B hH
  action a := (h.boxWay a).action B
  crt a := (h.boxWay a).crt B
  raise_self _ a := B.aid_of _ _ fun _ => h.valid.shrink_self (node_nonneg ..) a
  raise_trans _ _ _ _ hab hbc := B.seq_vertical _ _ _ _ _ _ fun _ =>
    h.valid.shrink_trans le_rfl le_rfl (node_nonneg ..) hab hbc
  raise_shift hx _ _ hab :=
    B.square _ _ _ _ (offset_step _) _ _ _ _ fun _ =>
      h.square_ab (hx.back _) (node_nonneg ..) hab
  raise_epic _ _ _ hab := B.epic _ _ .identity _ fun _ =>
    h.valid.shrink_epi le_rfl (node_nonneg ..) hab
  vertical _ _ _ hab := h.vertical B hab
  ch_read v _ _ _ _ _ _ _ hl ht hla :=
    B.seq_vertical _ _ _ _ _ _ fun _ => h.valid.ch_read v (node_nonneg ..) hl ht hla
  read_raise v _ _ _ _ hab _ hl t :=
    B.seq_vertical _ _ _ _ _ _ fun _ => h.read_ab v (node_nonneg ..) hab hl t
  read_shift v _ _ _ hx _ _ hl t :=
    B.square _ _ _ _ (offset_step _) _ _ _ _ fun _ =>
      h.valid.read_shrink v (hx.back _) (node_nonneg ..) le_rfl hl t

theorem joint (H a) {ι : Type} [Fintype ι] (v : ι → V) (w J t) :
    (h.level B).joint H a v w J t =
      B.sub ((h.boxWay a).rack H) (fun i => F.joint (node H i) a v w J t) := by
  let R := (h.boxWay a).rack H
  let S (j : ι) : R.Subs := fun i =>
    (D.read (v j) (node H i) a (a (v j)) (a (v j) + t j)).push
      (F.g (v j) (node H i) (w j) (J j) _ _)
  unfold Ground.joint
  refine Eq.trans ?_ (B.sup_sub R S)
  exact Finset.sup_congr rfl fun j _ => B.push_id ..

theorem lawful : (h.level B).Law s rd c where
  reg := h.reg
  sections := h.sections B
  grain v H hH := B.grain_law _ _ fun i => by
    have := h.grain v (node_nonneg H i)
    rw [width_node_of hH] at this
    exact this
  step v _ _ _ hx := B.grain_step _ _ _ _ (offset_step _) fun i => by
    have := h.step v (hx.back i) (node_nonneg ..)
    rw [hx.gap] at this
    exact this
  translate hH _ _ hab _ _ v w J t hw hJ ht := by
    rw [Ground.rank, Ground.rank, h.joint, h.joint]
    exact B.sb_eq _ _ fun _ =>
      h.translate (node_nonneg ..) hab v w J t hw hJ ht
  bound {H} hH _ hd _ ht _ hw _ _ _ hJ := by
    dsimp only
    rw [Ground.rank, h.joint]
    exact B.cap _ fun i => by
      have := h.bound (node_nonneg H i) hd ht hw hJ
      rw [width_node_of hH] at this
      exact this

include B in
public theorem exists_ground : ∃ X : Ground T V A Y, X.Law s rd c :=
  ⟨_, h.lawful B⟩

end Layer.Law
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
