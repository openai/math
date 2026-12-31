module

public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
public import OAI.NumberTheory.Langlands.AG.Approximation
public import OAI.NumberTheory.Langlands.AG.DimensionRelative
public import OAI.NumberTheory.Langlands.AG.GD.Action.Swing


/-! # Reading via universal openings of frame space -/

@[expose] public section

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space


variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type}
variable {S Y : Space k} (t : S ⟶ latSpace p k n E)

namespace isoJet

/-- Adjoin to a lattice an arbitrary lattice with a jet from the former. -/
abbrev eye (l : ℕ) := pb (src p k n E l) t

/-- The new, universal lattice. -/
def ray (l : ℕ) : eye t l ⟶ latSpace p k n E :=
  pb.fst .. ≫ tgt ..

end isoJet
open isoJet

variable [BM (Space k)] [Biv (Space k)] {N : ℤ}

/-- Universal opening is an approximation. -/
def Window (N : ℤ) : Prop :=
  ∃ (l : ℕ) (α : Op (ray t l)) (d : ℤ), 0 < l ∧ α.Approx DimLE d N

/-- Controlled object over lattice space. -/
structure Framed [Finite E] (f : Y ⟶ latSpace p k n E) (b : ℤ) : Prop where
  rep : BRep f
  bound : RelBound DimLE f b
  action (l : ℕ) : ∃ h : ℕ, l ≤ h ∧ Nonempty ((gd p k n E h).Action f)


def Windowed {X Y : Space k} (f : Y ⟶ X) (N : ℤ) : Prop :=
  ∃ (α : Op f) (d : ℤ), α.Approx DimLE d N

lemma homo_bij [GradeLaw (Space k)] {X Y T U : Space k} [Good T] {f : Y ⟶ X}
    {α : Op f} {d} (ha : α.Homotopy d)
    {u : T ⟶ X} {v : U ⟶ Y} {p : U ⟶ T}
    (s : IsPullback v p f u) (i) :
    Set.BijOn (α.act s) (grade T i) (grade U (i-d)) := by
  refine ⟨fun x hx => ha.degree s hx,(ha.bijective s).injective.injOn,fun y hy => ?_⟩
  obtain ⟨x,rfl⟩ := (ha.bijective s).surjective y
  exact ⟨x,ha.reflect s hy,rfl⟩

lemma Windowed.comp [GradeLaw (Space k)] {X Y Z : Space k} {f : Y ⟶ X} {g : Z ⟶ Y}
    (hf : Windowed f N) (hg : BHomotopy g) : Windowed (g ≫ f) N := by
  obtain ⟨α,n,ha⟩ := hf
  obtain ⟨β,m,hb⟩ := hg
  refine ⟨_,_,ha.toStrong.thenAs hb.toStrong rfl, ?_⟩
  intro T U _ u _ _ s d hd j hj
  obtain ⟨_,_,_,t⟩ := obtain_pb f u
  obtain ⟨_,z,rfl⟩ := split_pb s t
  have := ha.rep t
  rw [sub_add_eq_sub_sub]
  exact ((homo_bij hb z _).comp (ha.top t d hd j hj)).congr fun x _ =>
    (α.thenAs_act β ha.rep hb.rep t z rfl s x).symm

variable [GradeLaw (Space k)] [JetOrientation p k n E] [JetHomotopy p k n E]

lemma Windowed.higher {l h : ℕ} (hl : 0 < l) (e : l ≤ h)
    (hw : Windowed (ray t l) N) : Windowed (ray t h) N := by
  have le : (l : ℕ∞) ≤ h := by exact_mod_cast e
  have s := pb.isPullback (src p k n E h) t
  obtain ⟨a,r,-⟩ := split_pb (show IsPullback (pb.fst _ _) (pb.snd _ _)
    (lower le ≫ src ..) t by rw [lower_src]; exact s)
    (pb.isPullback _ _)
  have eqn : a ≫ ray t l = ray t h := by
    rw [ray,← Category.assoc,← r.w,Category.assoc,lower_tgt,ray]
  exact eqn ▸ hw.comp (((JetHomotopy.lower hl le).base r).bhomotopy)

variable [Finite E] [JetAcyclic p k n E]

lemma Window.bij {t : S ⟶ latSpace p k n E} (hw : Window t N)
    (gen : TopGenerates (DimLE (k := k)))
    (smooth : TestSmooth DimLE (latSpace p k n E))
    {f : Y ⟶ latSpace p k n E} {b i : ℤ} (hf : Framed f b) (hi : i + b < N)
    {U : Space k} {v : U ⟶ Y} {p' : U ⟶ S} (s : IsPullback v p' f t) : Op.BijBase s {i} := by
  obtain ⟨l,_,_,hl,ha⟩ := hw
  obtain ⟨h,e,⟨P⟩⟩ := hf.action l
  obtain ⟨_,_,hb⟩ := Windowed.higher t hl e ⟨_,_,ha⟩
  have ac : BAcyclic (src p k n E h) := (JetAcyclic.acyclic (hl.trans_le e)).src
  have r := pb.isPullback (src p k n E h) t
  obtain ⟨_,_,_,z⟩ := obtain_pb p' (pb.snd (src p k n E h) t)
  apply ((ac.base r).bijBase (hf.rep.base s) z _).of_hcomp
  exact (hb.bijBase gen smooth hf.rep hf.bound hi (P.swingSquare (z.paste_horiz s) _ r.w)).congr
    fun α _ => P.base_swing _ _ _ hf.rep ac α

end OAI.NumberTheory.Langlands.LatticeModifications
