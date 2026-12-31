module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Album
public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Kernel
import OAI.NumberTheory.Langlands.GenericCylinder
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.LatticeModifications.PoseMerge
import OAI.NumberTheory.Langlands.LatticeModifications.CatWords.SlotProduct

/-!
# Pair of ordinary albums and the stack

A pair of representatives induces the stack for any finite family of plaques.
We connect stack length to receipt pressure and place contact offers in the
correct lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {f : Fleet R p} {E : Type*}

variable {a : S.QuakeShape}

structure Duet (b : Banner l a) (r : Station I l (fun _ => a))
    (X Y : Badges) (μ : E → f.Single) where
  left : Album r X μ b.x
  right : Album r Y μ b.z

def Laced (r : Station I l y) (μ : E → f.Single) : Prop :=
  ∀ (X Y A : Badges) (h : CatWords X Y A) (e : E) (i : I),
    ∃ z : IsoA ((pages r X μ).bundle i e ⊗ₒ (pages r Y μ).bundle i e) ((pages r A μ).bundle i e),
      ∀ u v, ((gen _).iso z).sub (u.tensor v) = r.rect (μ e).D ⊤ h i u v

namespace Duet

open CategoryTheory.Langlands

variable {b : Banner l a} {r : Station I l (fun _ => a)}
    {X Y A : Badges} {μ : E → f.Single}
    (D : Duet b r X Y μ) {ι : Type} [Fintype ι]
    (list : ι → b.Plaint r.v)

def printer (e : I → E) : Printer b (stage S (μ ∘ e)) r X Y where
  x f q i := D.left.jet f q i (e i)
  z f q i := D.right.jet f q i (e i)

def leftPage (d : b.Plaint r.v) := D.left.jet (b.left d.port d.c) d.q.1

def rightPage (d : b.Plaint r.v) := D.right.jet (b.right d.port d.c) d.q.2

def bill (A : Badges) (i : I) (W : ℝ) (e : E) : ℝ :=
  length (D.left.book i e) (D.right.book i e)
    (fun d => D.leftPage (list d) i e)
    (fun d => D.rightPage (list d) i e) W / ((pages r A μ).unit i * W)

def product (p : Partition b.x b.z X Y A) : (pages r A μ).Pages :=
  fun i e => r.rect (μ e).D ⊤ p.cat i (D.left.book i e) (D.right.book i e)

lemma bill_eq (p : Partition b.x b.z X Y A) (lace : Laced r μ)
    (e : I → E) (i W) :
    D.bill list A i W (e i) =
      rk (Finset.univ.sup fun d => genRed W ((D.printer e).sale p (list d) i)) /
        ((pages r A μ).unit i * W) := by
  obtain ⟨z,h⟩ := lace _ _ _ p.cat (e i) i
  unfold bill
  rw [agrees_iso _ _ _ _ _ z]
  · congr 3
    funext d
    congr 1
    exact h _ _
  · exact fun _ => D.left.le _ _ _ _
  · exact fun _ => D.right.le _ _ _ _

lemma packed [Nonempty E]
    (p : Partition b.x b.z X Y A) (lace : Laced r μ)
    (lx : (pages r X μ).Packed U (loose r X) D.left.book)
    (ly : (pages r Y μ).Packed U (loose r Y) D.right.book)
    (vx : ∀ e, ((pages r X μ).cap e).Valid U)
    (vy : ∀ e, ((pages r Y μ).cap e).Valid U) :
    (pages r A μ).Packed U (loose r A) (D.product p) := by
  refine lx.product (O := pages r A μ) ly vx vy (fun i e => r.rect (μ e).D ⊤ p.cat i) ?_ ?_ ?_ ?_
  · intro i e a b c d u v
    obtain ⟨z,h⟩ := lace _ _ _ p.cat e i
    erw [← h, ← h]
    exact (IsoA.sub _).monotone (Sb.tensor_mono u v)
  · intro i e a b
    obtain ⟨z,h⟩ := lace _ _ _ p.cat e i
    erw [← h]
    refine Eq.trans ?_ (Sb.rk_tensor a b)
    exact (len _).sb_push_monic ((gen _).iso z).hom_monic _
  · intro i
    dsimp only [pages]
    rw [p.cat.reserve_mass, p.cat.weight_mul]
    exact mul_mul_mul_comm _ _ _ _
  · intro n
    refine ⟨n,n, Eventually.of_forall fun i e z h => ?_⟩
    have x := z.projects_restrict (A := X) (Finset.image_subset_image p.cat.left)
    have y := z.projects_restrict (A := Y) (Finset.image_subset_image p.cat.right)
    obtain ⟨hx,hy⟩ := (p.cat.allows x y n).mp h
    refine ⟨_,_, hx, hy, ?_⟩
    dsimp only [pages]
    refine Eq.trans ?_ (congrArg₂ (r.rect (μ e).D ⊤ p.cat i)
      (r.cut_projects ⊤ (μ e).D x).symm (r.cut_projects ⊤ (μ e).D y).symm)
    exact ((μ e).D.panelCut_merge _ _ _ _ _ (r.cat_word p.cat i)).symm

lemma bill_bound (p : Partition b.x b.z X Y A) {tx tz}
    (lx : (pages r X μ).Size U D.left.book tx)
    (ly : (pages r Y μ).Size U D.right.book tz) :
    ∃ d, ∀ᶠ i in U.f, ∀ w > 0, ∀ e, D.bill list A i w e ∈ Set.Icc 0 d := by
  refine ⟨(tx + 1) * (tz + 1), ?_⟩
  filter_upwards [lx 1 one_pos, ly 1 one_pos] with i hx hy w hw e
  have bdX : rk (D.left.book i e) / (pages r X μ).unit i ≤ tx + 1 :=
    sub_le_iff_le_add'.mp (abs_le.mp (hx e)).2
  have bdY : rk (D.right.book i e) / (pages r Y μ).unit i ≤ tz + 1 :=
    sub_le_iff_le_add'.mp (abs_le.mp (hy e)).2
  have pos := mul_pos ((pages r A μ).unit_pos i) hw
  constructor
  · exact div_nonneg ((len _).nonneg _) pos.le
  have d : (pages r A μ).unit i = (pages r X μ).unit i * (pages r Y μ).unit i :=
    p.cat.reserve_unit _ _ _ _ _ (by simp [p.left, p.right, p.ne])
  calc
    _ ≤ w * (rk (D.left.book i e) * rk (D.right.book i e)) / ((pages r A μ).unit i * w) := by
      refine div_le_div_of_nonneg_right ?_ pos.le
      refine (length_le _ _ _ _ _ ?_ ?_).trans (le_of_eq (by rw [max_eq_left hw.le]))
      · exact fun _ => D.left.le _ _ _ _
      · exact fun _ => D.right.le _ _ _ _
    _ = (rk (D.left.book i e) / (pages r X μ).unit i) *
        (rk (D.right.book i e) / (pages r Y μ).unit i) := by
      rw [d, div_mul_div_comm, mul_comm w, mul_div_mul_right _ _ hw.ne']
    _ ≤ _ := mul_le_mul bdX bdY
      (div_nonneg (rk_nonneg _) ((pages r Y μ).unit_pos i).le)
      ((div_nonneg (rk_nonneg _) ((pages r X μ).unit_pos i).le).trans bdX)

end Duet

lemma laced_of_vocalists [VelocityKit.{0}] (r : Station I l y) (μ : E → f.Single)
    (sings : ∀ e, ∃ q : Vocalist R p (μ e).C, q.vox = (μ e).D) :
    Laced r μ := by
  intro X Y A h e i
  obtain ⟨q,hq⟩ := sings e
  change ∃ z : IsoA (r.bundle (μ e).D ⊤ X i ⊗ₒ r.bundle (μ e).D ⊤ Y i)
    (r.bundle (μ e).D ⊤ A i), ∀ u v,
      ((gen _).iso z).sub (u.tensor v) = r.rect (μ e).D ⊤ h i u v
  rw [← hq]
  refine ⟨r.bundleMerge q ⊤ h i,fun u v => ?_⟩
  exact q.rep.genericPair (r.joinLab R ⊤ h i) u v

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
