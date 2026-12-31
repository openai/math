module

public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesWindow
public import OAI.NumberTheory.Langlands.LatticeModifications.View

/-!
# Evaluation formula on frame overlaps

For reading compatibility of approximations. Two test spaces U,T with
lattices r,t. We insert T-variables with a jet arrow t → r. The formula
(`read_using`) computes the action at U after such insertion, by intersecting
over T with the reading at T. In a high range, for T a View, it characterizes
the action at U uniquely (`detect`, `opens` using a certificate
`View.Transparent`). Thus applies also when U singular, as in concatenation.
In the double-approximation setting we can read compatibly with operations
on both sides of the overlap (`double`).
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {T U : Space k} (t : T ⟶ latSpace p k n E) (r : U ⟶ latSpace p k n E)

namespace FrameOverlap
/-- Frame overlap space. -/
abbrev overlap (l : ℕ) := pb (ray t l) r


variable (l : ℕ)

def left : overlap t r l ⟶ T := pb.fst .. ≫ pb.snd ..
def right : overlap t r l ⟶ U := pb.snd ..

/-- For generality, use *any* comparison with jets over the overlap,
e.g. one at a higher level. -/
structure Compare (h : ℕ) where
  arr : overlap t r l ⟶ isoJet p k n E h
  src : arr ≫ isoJet.src .. = left t r l ≫ t
  tgt : arr ≫ isoJet.tgt .. = right t r l ≫ r

def standard : Compare t r l l where
  arr := pb.fst .. ≫ pb.fst ..
  src := by unfold left; rw [Category.assoc,(pb.isPullback ..).w,Category.assoc]
  tgt := (pb.isPullback (ray t l) r).w

variable {Y : Space k} (f : Y ⟶ latSpace p k n E)

/-- Output space over overlap. -/
abbrev Total := pb (pb.snd f t) (left t r l)

lemma leftSquare :
    IsPullback (pb.fst (pb.snd f t) (left t r l)) (pb.snd _ _) (pb.snd f t) (left t r l) :=
  pb.isPullback ..

namespace Compare

variable {t r l f} [Finite E] {h : ℕ} (c : Compare t r l h)
  (P : (gd p k n E h).Action f)

def swing : Total t r l f ⟶ Y :=
  P.swing ((leftSquare ..).paste_horiz (pb.isPullback ..)) c.arr c.src

lemma swingSquare : IsPullback (c.swing P) (pb.snd ..) f (right t r l ≫ r) := by
  rw [← c.tgt]
  exact P.swingSquare ..

def send : Total t r l f ⟶ pb f r :=
  pb.lift (c.swing P) (pb.snd .. ≫ right t r l) (by rw [(c.swingSquare P).w,Category.assoc])

lemma rightSquare : IsPullback (c.send P) (pb.snd ..) (pb.snd ..) (right t r l) :=
  .of_right (c.swingSquare P) rfl (pb.isPullback ..)

variable [BM (Space k)] [Biv (Space k)] [JetAcyclic p k n E]
  (pos : 0 < h) (hf : BRep f)
include pos hf

lemma agrees (α : Op f) :
    (α.base (pb.isPullback f r)).base (c.rightSquare P) =
    (α.base (pb.isPullback f t)).base (leftSquare ..) := by
  rw [Op.base_base,Op.base_base]
  have hg := (JetAcyclic.acyclic (k := k) (p := p) (n := n) (E := E) pos).src
  have e := P.base_swing ((leftSquare ..).paste_horiz (pb.isPullback ..)) c.arr c.src hf hg α
  apply Eq.trans _ e
  exact α.base_congr rfl c.tgt.symm

variable [Good T] [Good U] [Good (pb f r)] [Good (overlap t r l)]
  (ι : Op (right t r l)) (α : Op f) (y : CH U)

omit [Good T] in
lemma inserted :
    ι.act (c.rightSquare P).flip (α.act (pb.isPullback f r) y) =
      (α.base (pb.isPullback f t)).act (leftSquare ..) (ι.eval y) := by
  rw [← Op.base_eval α, ← Op.exchange _ ι (c.rightSquare P)]
  rw [← Op.base_eval, agrees c P pos hf, Op.base_eval]

/-- Compute the inserted action by intersecting with the reading at T. -/
theorem read_using {x : CH T} {d} (hx : Duality x d) :
    ι.act (c.rightSquare P).flip (α.act (pb.isPullback f r) y) =
      (Op.fromClass x (pb.snd f t) (α.act (pb.isPullback f t) x)).act
        (leftSquare ..) (ι.eval y) := by
  have := hf (pb.isPullback f t)
  rw [inserted c P pos hf]
  congr 2
  apply hx.ext
  rw [hx.fromClass_eval, Op.base_eval]

/-- Double fibration comparison. -/
theorem double [Good (pb f t)] (κ : Op (left t r l))
    {x : CH T} (comp : ι.eval y = κ.eval x) :
    ι.act (c.rightSquare P).flip (α.act (pb.isPullback f r) y) =
      κ.act (leftSquare ..).flip (α.act (pb.isPullback f t) x) := by
  rw [inserted c P pos hf, comp, Op.exchange, Op.base_eval]

end Compare
end FrameOverlap


variable [BM (Space k)] [Biv (Space k)]

/-- Detection device for View frame overlaps with the frame of any lattice. -/
def View.Transparent [Finite E] (D : View p k n E) : Prop :=
  ∀ {N}, D.r.High N → ∀ {t}, D.Lifts t → Windowed (ray t D.l) N

namespace FrameOverlap

variable {t} {l : ℕ} {N : ℤ}

theorem opens (vis : Windowed (ray t l) N) : Windowed (right t r l) N := by
  obtain ⟨_,_,e⟩ := vis
  exact ⟨_,_,e.base (pb.isPullback _ _)⟩

/-- Hence on the right leg:
overlap good (if U good) and there exists a Strong insertion. For *any*
Strong insertion the comparison equation characterizes the output class,
by the following detection. Here V can be any space over U (apply to
output space over U, with `rightSquare`). -/
theorem detect (vis : Windowed (ray t l) N)
    {ι : Op (right t r l)} {d} (ok : ι.Strong d)
    {V W : Space k} [Good V] {g : V ⟶ U} {a : W ⟶ overlap t r l} {b : W ⟶ V}
    (sq : IsPullback a b (right t r l) g)
    {B j : ℤ} (dim : DimLE V B) (high : B < j + N) :
    Set.InjOn (ι.act sq) (grade V j) := by
  obtain ⟨ξ,_,w⟩ := opens r vis
  intro x hx y hy e
  apply (w.top sq B dim j high).injOn hx hy
  have := ok.rep sq
  obtain ⟨χ,hχ,-⟩ := (ok.base sq).exists_divide (.id _) (Category.id_comp _) (ξ.base sq)
  rw [← Op.base_eval, ← hχ]
  simp only [Op.thenAs_eval _ _ _ (.id _), Op.base_eval, e]

end FrameOverlap
end OAI.NumberTheory.Langlands.LatticeModifications
