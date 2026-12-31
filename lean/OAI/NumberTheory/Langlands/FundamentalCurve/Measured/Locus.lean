module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Atlas

/-!
# Nonvanishing tiles

Evaluating the atlas on a principal cover. A finite subadditivity principle:
if a quantity vanishes on the empty tile, is subadditive on binary splits, and
is at most c on any tile where an element of a principal n-cover is a unit,
then it's at most nc globally.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured

open CategoryTheory

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile}

lemma Split.inf {Y : Type*} [BooleanAlgebra Y] {s l r : Y} (d : Split s l r) (t : Y) :
    Split (t ⊓ s) (t ⊓ l) (t ⊓ r) where
  disjoint := d.disjoint.mono inf_le_right inf_le_right
  sup := by rw [← inf_sup_left,d.sup]

lemma Split.sub {Y : Type*} [BooleanAlgebra Y] {s l r t : Y} (d : Split s l r) (h : t ≤ s) :
    Split t (t ⊓ l) (t ⊓ r) := by simpa [inf_eq_left.mpr h] using d.inf t

namespace Atlas
variable (A)

/-- Nonvanishing locus. -/
def locus (a : A.F s) : P.Tile := ⟨{x | ∃ hx, A.atPt x hx a ≠ 0}, by
  refine ⟨?_, ?_⟩
  · rw [← isOpen_compl_iff,isOpen_iff_forall_mem_open]
    intro x hx
    by_cases h : x ∈ s
    · obtain ⟨t,g,xt,hz⟩ := A.smaller_zero (not_not.mp (fun ne => hx ⟨h,ne⟩))
      refine ⟨t,fun y hy ⟨_,ne⟩ => ne ?_, t.isOpen,xt⟩
      rw [← A.at_res g y hy,hz,map_zero]
    · exact ⟨sᶜ,fun y hy ⟨e,_⟩ => hy e, s.isClosed.isOpen_compl,h⟩

  · rw [isOpen_iff_forall_mem_open]
    rintro x ⟨h,ne⟩
    obtain ⟨t,g,xt,hu⟩ := A.smaller_unit ne
    refine ⟨t,fun y hy => ⟨g hy,?_⟩, t.isOpen,xt⟩
    rw [← A.at_res g y hy]
    exact (hu.map _).ne_zero⟩

lemma mem_locus {a : A.F s} {x} (h : x ∈ s) :
    x ∈ A.locus a ↔ A.atPt x h a ≠ 0 :=
  ⟨fun ⟨_,ne⟩ => ne, fun ne => ⟨_,ne⟩⟩

lemma locus_le (a : A.F s) : A.locus a ≤ s := fun _ ⟨h,_⟩ => h

lemma locus_res (h : t ≤ s) (a) : A.locus (A.res h a) = t ⊓ A.locus a := by
  apply SetLike.ext; intro x
  exact
    ⟨fun ⟨e,ne⟩ => ⟨e,h e,by rwa [← A.at_res h x e]⟩,
     fun ⟨e,_,ne⟩ => ⟨e, by rwa [A.at_res]⟩⟩

lemma locus_inc (a) : A.locus (A.inc s a) = s ⊓ P.D a := by
  apply SetLike.ext; intro x
  exact
    ⟨fun ⟨e,ne⟩ => ⟨e, not_not.mp (mt (A.at_inc x e a).mpr ne)⟩,
     fun ⟨e,h⟩ => ⟨e, fun z => (A.at_inc x e a).mp z h⟩⟩

lemma res_unit (h : t ≤ s) (a) : IsUnit (A.res h a) ↔ t ≤ A.locus a := by
  simp only [A.unit_iff,A.at_res]
  exact ⟨fun g x e => ⟨_,g x e⟩,fun g _ e => (A.mem_locus (h e)).mp (g e)⟩

lemma res_off (a : A.F s) :
    A.res (split_cut (A.locus_le a)).right a = 0 := by
  apply A.ext
  intro x hx
  rw [at_res, map_zero]
  exact not_not.mp fun ne => hx.2 ⟨_,ne⟩

lemma locus_dvd {a b : A.F s} (h : a ∣ b) : A.locus b ≤ A.locus a := by
  rintro x ⟨hx,ne⟩
  exact ⟨hx, ne_zero_of_dvd_ne_zero ne (map_dvd _ h)⟩

lemma hits (f : B ⟶ A.F s) {z : Set B} (hz : Ideal.span z = ⊤) (x) (hx : x ∈ s) :
    ∃ a ∈ z, x ∈ A.locus (f a) := by
  by_contra! h
  have hker : ⊤ ≤ RingHom.ker ((A.atPt x hx).comp f.hom) := by
    rw [← hz,Ideal.span_le]
    exact fun _ ha => show A.atPt x hx _ = 0 from not_not.mp fun ne => h _ ha ⟨_,ne⟩
  have : ((A.atPt x hx).comp f.hom) 1 = 0 := hker trivial
  exact one_ne_zero ((map_one _).symm.trans this)

lemma tile_cover (Q : ∀ t, t ≤ s → Prop)
    (bot : Q ⊥ bot_le)
    (glue : ∀ t l r (h : t ≤ s) (d : Split t l r),
      Q l (d.left.trans h) → Q r (d.right.trans h) → Q t h)
    (f : B ⟶ A.F s) {z : Set B} (hz : Ideal.span z = ⊤)
    (loc : ∀ a ∈ z, ∀ t (h : t ≤ s), IsUnit ((f ≫ A.res h) a) → Q t h) :
    Q s le_rfl := by
  apply tile_induction Q bot glue
  intro x hx
  obtain ⟨a,ha,h⟩ := A.hits f hz x hx
  exact ⟨_,h,fun t g e => loc a ha t g ((A.res_unit g _).mpr e)⟩

lemma subadd_cover (w : ∀ t, t ≤ s → ℝ)
    (bot : w ⊥ bot_le ≤ 0)
    (glue : ∀ t l r (h : t ≤ s) (d : Split t l r),
      w t h ≤ w l (d.left.trans h) + w r (d.right.trans h))
    (f : B ⟶ A.F s) {ι : Type*} [Finite ι] (a : ι → B)
    (hz : Ideal.span (Set.range a) = ⊤) {c : ℝ}
    (loc : ∀ i t (h : t ≤ s), IsUnit ((f ≫ A.res h) (a i)) → w t h ≤ c) :
    w s le_rfl ≤ Nat.card ι * c := by
  suffices ∀ z : Finset ι, ∀ t (h : t ≤ s), (∀ x ∈ t, ∃ i ∈ z, x ∈ A.locus (f (a i))) →
      w t h ≤ z.card * c by
    let ft := Fintype.ofFinite ι
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]

    apply this
    intro x hx
    obtain ⟨_,⟨i,rfl⟩,g⟩ := A.hits f hz x hx
    exact ⟨i,Finset.mem_univ _,g⟩
  classical
  intro z
  induction z using Finset.induction_on with
  | empty =>
    intro t h hall
    have : t = ⊥ := le_bot_iff.mp fun x hx => by obtain ⟨_,g,_⟩ := hall x hx; simp at g
    subst t
    simpa using bot
  | insert i z hi ih =>
    intro t h hall
    let d := split_cut (show t ⊓ A.locus (f (a i)) ≤ t from inf_le_left)
    apply (glue _ _ _ h d).trans
    rw [Finset.card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_comm _ 1,add_mul,one_mul]
    refine add_le_add (loc i _ _ ((A.res_unit _ _).mpr inf_le_right)) (ih _ _ ?_)
    intro x hx
    obtain ⟨j,hj,g⟩ := hall x hx.1
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hx.2 ⟨hx.1,g⟩).elim
    · exact ⟨j,hj,g⟩

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured
