module

public import OAI.NumberTheory.Langlands.Radial
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Glyph
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.FBand.Partition
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.Subdivision

/-!
# Split frame pairs as binary coproducts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open ArithmeticIntersections
open scoped Ac

structure Sep {A : Ac} [Abel A] {X Y Z : A} (f : Mor X Z) (g : Mor Y Z) : Prop where
  left : f.Monic
  right : g.Monic
  disjoint : Disjoint f.range g.range
  span : f.range ⊔ g.range = ⊤

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Terrain}
  {B C D : t.Frame L} {T : ETape P L}

namespace SplitFrame
variable (h : SplitFrame B C D)
include h

lemma partition [DecidableEq (FBand L)] :
    FBand.Partition {D.val.band, C.val.band} B.val.band.lo B.val.band.hi := by
  rw [← h.lo, ← h.hi]
  exact FBand.Partition.append (by rw [← h.mid]; exact .singleton _)

lemma ne_band : C.val.band ≠ D.val.band := by
  intro e
  have h₁ := h.mid
  rw [← e] at h₁
  exact C.val.band.lt.ne' h₁

lemma cle' : B.val.withBand C.val.band = C.val := by
  ext <;> first | rfl | exact h.cage.symm

lemma dle' : B.val.withBand D.val.band = D.val := by
  ext <;> first | rfl | exact h.dage.symm

end SplitFrame

private lemma sep_pair {A : Type*} [DecidableEq A] {S : Type*} [Lattice S] [BoundedOrder S]
    {a b : A} {f : A → S} (hne : a ≠ b)
    (h : ({b,a} : Finset A).sup f = ⊤ ∧ ({b,a} : Finset A).SupIndep f) :
    Disjoint (f a) (f b) ∧ f a ⊔ f b = ⊤ :=
  ⟨h.2.pairwiseDisjoint (by simp) (by simp) hne, by rw [sup_comm]; simpa using h.1⟩

namespace Fit

variable (k : Fit T)
include k

lemma resG_monic {X Y} (h : Y ≤ X) (w) : (T.resG X Y w).Monic := by
  rcases k.cases with v|v
  · exact v.resG_monic h w
  · exact ((v.slotG Y w).isoOf (v.slotG X w) _).monic

lemma resR_monic {X Y} (p) (h : Y ≤ X) (w a b) : (T.resR p X Y w a b).Monic := by
  rcases k.cases with v|v
  · exact v.resR_monic p h w a b
  · exact ((v.slotR p a b Y w).isoOf (v.slotR p a b X w) _).monic

lemma sep_gen (h : SplitFrame B C D) (w) :
    Sep (T.resG B C w) (T.resG B D w) := by
  classical
  have hl := k.resG_monic h.cle w
  have hr := k.resG_monic h.dle w
  rcases k.cases with v|v
  · have hh := sep_pair h.ne_band (v.resG_subdivide w h.partition)
    rw [h.cle',h.dle'] at hh
    exact ⟨hl,hr,hh.1,hh.2⟩
  · have hz := v.slotG B w
    exact ⟨hl,hr, disjoint_iff.mpr hz.onlyCut, hz.onlyCut⟩

lemma sep_red (h : SplitFrame B C D) (w p) {a b} (hab : a ≤ b) :
    Sep (T.resR p B C w a b) (T.resR p B D w a b) := by
  classical
  have hl := k.resR_monic p h.cle w a b
  have hr := k.resR_monic p h.dle w a b
  rcases k.cases with v|v
  · have hh := sep_pair h.ne_band (v.resR_subdivide w h.partition p hab)
    rw [h.cle',h.dle'] at hh
    exact ⟨hl,hr,hh.1,hh.2⟩
  · have hz := v.slotR p a b B w
    exact ⟨hl,hr, disjoint_iff.mpr hz.onlyCut, hz.onlyCut⟩

end Fit

variable {A : Ac} [Abel A] {X Y Z X' Y' Z' : A}

def splice (f : Mor X Z) (g : Mor Y Z) (U : Sb X) (V : Sb Y) : Sb Z :=
  f.push U ⊔ g.push V

namespace Sep

variable {f : Mor X Z} {g : Mor Y Z} (h : Sep f g)
include h

lemma decomp (z : El Z) : ∃ x y, f x + g y = z := by
  have : z ∈ f.range ⊔ g.range := h.span.symm ▸ Sb.mem_top _
  simp only [Sb.mem_sup, Mor.mem_range] at this
  obtain ⟨_, ⟨x,rfl⟩, _,⟨y,rfl⟩,rfl⟩ := this
  exact ⟨x,y,rfl⟩

lemma unique {x x' : El X} {y y' : El Y} (e : f x + g y = f x' + g y') :
    x = x' ∧ y = y' := by
  have ez : f x - f x' ∈ f.range ⊓ g.range := by
    rw [Sb.mem_inf, Mor.mem_range, Mor.mem_range]
    exact ⟨⟨x-x', by simp⟩,⟨y'-y, by simp; rw [sub_eq_sub_iff_add_eq_add]; rw [add_comm _ (f x'), e]⟩⟩
  rw [disjoint_iff.mp h.disjoint, Sb.mem_bot, sub_eq_zero] at ez
  rw [ez] at e
  exact ⟨h.left ez, h.right (add_left_cancel e)⟩

lemma mem_splice {U : Sb X} {V : Sb Y} {x y} :
    f x + g y ∈ splice f g U V ↔ x ∈ U ∧ y ∈ V := by
  simp only [splice, Sb.mem_sup, Mor.mem_push]
  constructor
  · rintro ⟨_,⟨x',hx,rfl⟩,_,⟨y',hy,rfl⟩,e⟩
    obtain ⟨rfl,rfl⟩ := h.unique e
    exact ⟨hx,hy⟩
  · rintro ⟨hx,hy⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩

lemma l (U : Sb X) (V : Sb Y) : f.pull (splice f g U V) = U := by
  ext x
  simpa using h.mem_splice (U := U) (V := V) (x := x) (y := 0)

lemma r (U : Sb X) (V : Sb Y) : g.pull (splice f g U V) = V := by
  ext y
  simpa using h.mem_splice (U := U) (V := V) (x := 0) (y := y)

lemma top : splice f g ⊤ ⊤ = ⊤ := by simp [splice,h.span]

lemma inf (U U' : Sb X) (V V' : Sb Y) :
    splice f g (U ⊓ U') (V ⊓ V') = splice f g U V ⊓ splice f g U' V' := by
  ext z
  obtain ⟨x,y,rfl⟩ := h.decomp z
  simp only [Sb.mem_inf,h.mem_splice]
  exact and_and_and_comm

variable {f' : Mor X' Z'} {g' : Mor Y' Z'}
  {a : Mor X X'} {b : Mor Y Y'} {c : Mor Z Z'}

lemma pull (k : Sep f' g')
    (s : f ≫ₐ c = a ≫ₐ f') (t : g ≫ₐ c = b ≫ₐ g')
    (U : Sb X') (V : Sb Y') :
    splice f g (a.pull U) (b.pull V) = c.pull (splice f' g' U V) := by
  ext z
  obtain ⟨x,y,rfl⟩ := h.decomp z
  rw [h.mem_splice, Mor.mem_pull, Mor.mem_pull, Mor.mem_pull, Mor.map_add,
    ← Mor.seq_apply f c, ← Mor.seq_apply g c, s,t, Mor.seq_apply, Mor.seq_apply, k.mem_splice]

omit h

lemma push (s : f ≫ₐ c = a ≫ₐ f') (t : g ≫ₐ c = b ≫ₐ g')
    (U : Sb X) (V : Sb Y) :
    splice f' g' (a.push U) (b.push V) = c.push (splice f g U V) := by
  simp only [splice, Mor.push_sup, ← Mor.seq_push, s, t]

lemma bot : splice f g ⊥ ⊥ = ⊥ := by simp [splice]

lemma sup (U U' : Sb X) (V V' : Sb Y) :
    splice f g (U ⊔ U') (V ⊔ V') = splice f g U V ⊔ splice f g U' V' := by
  simp only [splice, Mor.push_sup]; exact sup_sup_sup_comm ..

lemma disjoint_push (h : Sep f g) (U V) : Disjoint (f.push U) (g.push V) :=
  h.disjoint.mono (f.push_le_range U) (g.push_le_range V)

lemma rank {X Y Z : R.G} {f : Mor X Z} {g : Mor Y Z}
    (h : Sep f g) (U V) : rk (splice f g U V) = rk U + rk V := by
  have e := (len R.G).modular (f.push U) (g.push V)
  rw [disjoint_iff.mp (h.disjoint_push ..), (len _).sb_bot, add_zero,
    (len _).sb_push_monic h.left, (len _).sb_push_monic h.right] at e
  exact e

lemma deg {X Y Z : R.C} {f : Mor X Z} {g : Mor Y Z}
    (h : Sep f g) (U V) :
    R.deg (splice f g U V).obj = R.deg U.obj + R.deg V.obj := by
  have e := R.deg_sup_add_deg_inf (f.push U) (g.push V)
  rw [disjoint_iff.mp (h.disjoint_push ..), R.deg_bot, add_zero,
    R.deg_push_of_monic h.left, R.deg_push_of_monic h.right] at e
  exact e

end Sep

lemma Glyph.Pure.splice_eq (hT : Fit T) {x : Glyph t T} (h : x.Pure .full)
    (g : SplitFrame B C D) (w) :
    splice (T.resG B C w) (T.resG B D w) (x C w) (x D w) = x B w := by
  refine eq_of_le_of_rk_ge (sup_le ?_ ?_) ?_
  · exact Mor.push_le_iff.mpr (h.restrict trivial trivial g.cle).ge
  · exact Mor.push_le_iff.mpr (h.restrict trivial trivial g.dle).ge
  · rw [show _ = splice _ _ _ _ from rfl, (hT.sep_gen g w).rank, h.split g trivial]

end OAI.NumberTheory.Langlands.GaloisReciprocity
