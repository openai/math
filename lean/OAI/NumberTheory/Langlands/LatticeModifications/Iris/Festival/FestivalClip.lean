module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Cutaway
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Festival.FestivalDuet
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.ReadAlong
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# The clip at a licensed festival

One partition. The lift pulse forms a faithful cutaway.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Supply Peak Filter
open scoped Topology Ac

variable {I : Type} {M : Machine I} {L : Lamps M}
  {h : Holders L} {s : Station I} {A : Atlas s h}
  {Z C : Type}

namespace Festival

variable {w : Festival A Z C} {q : Call I} {F : Filament I} {r : ℚ}

variable [GeneralizedBooleanAlgebra C]
variable {n : ℕ} {pilot : C → Stencil Z}
variable (p : LiftPulse (w.seed q n pilot))

/-- Actual pulse pointed into the extra slot. -/
abbrev spot (i : I) (c : C) :
    Mor (p.D.wire i) (M.V i (q.extra w.S w.T i) ⊗ₒ p.E.wire i) :=
  p.val c i ≫ₐ
    ((M.book i).mul ((w.V q).a i) ((w.Y q).a i) _) ▷ₐ _

/-- Actual reel with an arbitrary subset of cells. -/
abbrev reel (keep : Finset C) : Reel M keep (q.extra w.S w.T) :=
  ⟨p.D.wire,p.E.wire,fun i c => spot p i c⟩

omit [GeneralizedBooleanAlgebra C] in
lemma rated (keep : Finset C) (k : A.Valid)
    (hp : Powered (A.wire (w.Y q)) w.mass p.D p.E) :
    (reel p keep).Rated s.U (fun i => w.mass * s.unit (Slots.markers q.m w.T) i) := by
  constructor
  · filter_upwards [k.instruments.live,hp.battery.rank] with i l d
    exact (l.rank _).symm.trans d
  · filter_upwards [k.instruments.live,hp.rank,hp.unit] with i l e u
    exact (l.rank _).symm.trans (e.trans (u.trans (one_div _)))

abbrev source (F) := A.wire F * p.D

abbrev stage (w : Festival A Z C) (q) (F) := A.wire (w.R q F) * A.wire (w.Y q)

abbrev venue (w : Festival A Z C) (q) (F) :=
  fun i => (w.R q F).a i ∪ (w.Y q).a i

abbrev plan (F) (π : Finpartition w.Ω) :
    Projection (source p F) (w.stage q F) p.E C :=
  ⟨π.parts,p.plug (A.mul F (w.V q) (w.R q F)), w.mask q n F⟩

abbrev clip (F) (keep : Finset C) : Cutaway (source p F) p.E (w.venue q F) C where
  keep := keep
  run i c := act (spot p i c) (F.a i) (w.venue q F i)
  target c b := (w.z.panel A.D.epoch (w.target n c b)).on _

private lemma compose {N : Ac} [Tensor N] {X V Y R S T D E : N}
    (p : Mor D ((V ⊗ₒ Y) ⊗ₒ E))
    (m : Mor (X ⊗ₒ V) R) (j : Mor (R ⊗ₒ Y) T) (a : Mor (V ⊗ₒ Y) S) (b : Mor (X ⊗ₒ S) T)
    (h : m ▷ₐ Y ≫ₐ j = (tAssoc ..).hom ≫ₐ X ◁ₐ a ≫ₐ b) :
    Insert.one b (p ≫ₐ a ▷ₐ E) =
      Palet.plug p ((tAssoc ..).inv ≫ₐ m ▷ₐ Y) ≫ₐ j ▷ₐ E := by
  symm
  calc
    _ = Palet.plug p ((tAssoc ..).inv ≫ₐ m ▷ₐ Y ≫ₐ j) := by unfold Palet.plug; strings
    _ = _ := by rw [h]; unfold Palet.plug Insert.one; strings

private lemma year {i : I} {x v y r t : Tokens}
    {D E : M.N i} (u : Mor D ((M.V i v ⊗ₒ M.V i y) ⊗ₒ E))
    (m : CatWords x v r) (j : CatWords r y t) :
    act (u ≫ₐ (M.book i).mul v y (v ∪ y) ▷ₐ E) x t =
      Palet.plug u ((tAssoc ..).inv ≫ₐ (M.book i).mul x v r ▷ₐ _) ≫ₐ
        (M.book i).mul r y t ▷ₐ E := by
  have l : (M.book i).Valid t := grade_valid (M.R i) t
  have a : CatWords v y (v ∪ y) := ⟨j.disj.mono_left m.right,rfl⟩
  have b : CatWords x (v ∪ y) t :=
    ⟨Finset.disjoint_union_right.mpr ⟨m.disj,j.disj.mono_left m.left⟩,
      by rw [← Finset.union_assoc,m.eq,j.eq]⟩
  exact compose _ _ _ _ _ (l.assoc m j a b le_rfl)

open Classical in
abbrev kept (w : Festival A Z C) (π : Finpartition w.Ω) :=
  π.parts.filter (0 < w.μ ·)

lemma faithful (k : w.License) (c : w.CallOK q) (f : w.RootOK q F r)
    (g : w.Decked q n pilot F r)
    (μ : ∀ c, 0 ≤ w.μ c)
    (π : Finpartition w.Ω) :
    (clip p F (w.kept π)).Faithful (plan p F π) (A.stitch (w.R q F) (w.Y q)) where
  subset := Finset.filter_subset _ _
  run := by
    filter_upwards [f.cat, (c.pair f).cat k.slots] with i m j a _
    exact year (p.val a i) m j
  kept a _ b := g.close a b
  dropped a ha hk b := g.null a
    (le_antisymm (not_lt.mp fun hp => hk (Finset.mem_filter.mpr ⟨ha,hp⟩)) (μ a)) b

variable (hp : Powered (A.wire (w.Y q)) w.mass p.D p.E)
include hp

omit [GeneralizedBooleanAlgebra C] in
lemma unit : (source p F).unit =ᶠ[s.U.f] s.unit F.m :=
  hp.battery.one.mono fun _ hi => (congrArg (_ * ·) hi).trans (mul_one _)

omit [GeneralizedBooleanAlgebra C] in
lemma positive (F) : (source p F).Pos :=
  (unit p hp).mono fun _ hi => hi.symm ▸ Scale.unit_pos ..

lemma weighs (g : w.Decked q n pilot F r) : (source p F).Weighs (w.g.gross r) := by
  refine ⟨positive p hp F, g.ready.root.weighs.gross.congr' ?_⟩
  filter_upwards [unit p hp (F := F), hp.battery.rank] with i u d
  rw [u]
  congr 1
  exact ((A.d.g i).isRank.tensor _ _).trans
    ((congrArg (_ * ·) d).trans (mul_one _)) |>.symm

lemma transfer (F) (k : w.License) :
    TransferCost (source p F) (w.stage q F) p.E where
  source := .of_pos k.ok.instruments.ready (positive p hp F)
  goal := .of_pos k.ok.instruments.ready (.of_forall fun _ =>
    mul_pos (Scale.unit_pos ..) (Scale.unit_pos ..))
  size := hp.unit.mono fun _ hi => lt_of_lt_of_eq (one_div_pos.mpr
    (mul_pos k.positive (Scale.unit_pos ..))) hi.symm
  rank := hp.rank
  ratio := by
    refine ⟨1 / w.mass, ?_⟩
    filter_upwards [unit p hp (F := F), hp.unit] with i a b
    change (_ * _) * p.E.unit i = _
    have pos : 0 < s.unit (Slots.markers q.m w.T) i := Scale.unit_pos ..
    rw [a,b,mul_assoc,one_div,mul_inv_rev,← mul_assoc _ _ w.mass⁻¹,
      mul_inv_cancel₀ pos.ne', one_mul, one_div]
    rfl

def frames (w : Festival A Z C) (n : ℕ) (keep : Finset C) (H : I → Tokens) :
    Frames L keep H :=
  fun i c b => (w.z.panel A.D.epoch (w.target n c b)).screen.cut i (H i)

def markScore (w : Festival A Z C) (q : Call I) (F : Filament I)
    (n : ℕ) (keep : Finset C) (u : Reel M keep (q.extra w.S w.T)) :=
  (tag s F.m).score L (u.movie F.a (w.frames n keep
    (fun i => F.a i ∪ q.extra w.S w.T i)))

open scoped ENNReal

set_option backward.isDefEq.respectTransparency.types false in
lemma at_show (k : w.License) (c : w.CallOK q) (f : w.RootOK q F r)
    (g : w.Decked q n pilot F r) (μ : ∀ c, 0 ≤ w.μ c) (π : Finpartition w.Ω)
    (lands : ∀ j ∈ π.parts,
      p.Lands w.g (w.join q F) (A.mul F _ _) j)
    (ε : ℝ)
    (pay : A.d.bill (A.W * w.g.gross r - A.W*ε) <
      (source p F).loss ⊤ (p.bad w.g (w.join q F) (A.mul F _ _) π)) :
    w.markScore q F n (w.kept π) (reel p (w.kept π)) ≤ ENNReal.ofReal ε := by
  have levels : (plan p F π).Levels A.W :=
    ⟨transfer p hp F k,lands,fun j _ => g.offset j⟩
  have e : (fun i => F.a i ∪ q.extra w.S w.T i) = w.venue q F :=
    funext fun _ => (Finset.union_assoc ..).symm
  rw [markScore,e]
  exact Cutaway.limit_score (faithful p k c f g μ π) k.ok.instruments
    (unit p hp (F := F)) levels (weighs p hp g) ε pay

end Festival
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
