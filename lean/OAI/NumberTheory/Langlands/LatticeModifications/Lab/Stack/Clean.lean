module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.SplitAPI
public import OAI.NumberTheory.Langlands.TriCat.Stable
import OAI.NumberTheory.Langlands.BookUtil
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.TriCat.TriAPI
import OAI.NumberTheory.Langlands.DG.Exact

/-!
# The subcategory for splitting

Take representatives whose components are uniformly bounded
at **every** index. Every object admits arrows both ways to
such a clean representative, componentwise iso on a large set.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab
open DG CategoryTheory _root_.Filter

variable {ι : Type} {L : Lab ι}
  {I : Type} {U : UFrame I}
  {J : I → Type} {V : ∀ i, UFrame (J i)}
  {K : Type} {W : UFrame K}

open Limits
open scoped ZeroObject

namespace Stack

variable (s : Stack U V W L)

abbrev Fits (a b c : ℝ) (k : K) (X : (s.flat.C k).Obj) : Prop :=
  (s.flat.basePrice k).Ioc a b X ∧ (s.flat.basePrice k).mass X ≤ c

def Clean (x : s.F.pre.Obj) : Prop :=
  ∃ a b c, ∀ k, s.Fits a b c k (x.1 k)

abbrev clean := s.F.pre.full s.Clean

theorem fits_zero (a b c) (hc : 0 ≤ c) (k) {X} (x : IsZero X) :
    s.Fits a b c k X :=
  let P := s.flat.basePrice k
  ⟨⟨P.high_zero _ x, P.low_zero _ x⟩, (P.mass_of_isZero x).trans_le hc⟩

section
variable [Stable s.F.pre] {x y z : s.F.pre.Obj}

private theorem mid (t : s.F.pre.triCat.ext x y z)
    (a : s.Clean x) (b : s.Clean z) : s.Clean y := by
  obtain ⟨a,c,e,h⟩ := a
  obtain ⟨b,d,f,u⟩ := b
  refine ⟨min a b, max c d, e+f, fun k => ?_⟩
  have w := t.map (s.F.eval k).exact
  let P := s.flat.basePrice k
  exact ⟨⟨P.high_ext w (P.high_mono (h k).1.1 (min_le_left ..))
             (P.high_mono (u k).1.1 (min_le_right ..)),
          P.low_ext w (P.low_mono (h k).1.2 (le_max_left ..))
             (P.low_mono (u k).1.2 (le_max_right ..))⟩,
        (P.mass_triangle w).trans (add_le_add (h k).2 (u k).2)⟩

private theorem susp (t : s.F.pre.triCat.susp x y) : s.Clean x ↔ s.Clean y := by
  constructor
  · rintro ⟨a,b,c,h⟩
    refine ⟨a+1,b+1,c,fun k => ?_⟩
    have w := t.map (s.F.eval k).exact
    let P := s.flat.basePrice k
    exact ⟨⟨(P.high_susp w).mpr (h k).1.1, (P.low_susp w).mpr (h k).1.2⟩,
      (P.mass_susp w).trans_le (h k).2⟩
  · rintro ⟨a,b,c,h⟩
    refine ⟨a-1,b-1,c,fun k => ?_⟩
    have w := t.map (s.F.eval k).exact
    let P := s.flat.basePrice k
    exact ⟨⟨(P.high_susp w).mp (by rw [sub_add_cancel]; exact (h k).1.1),
        (P.low_susp w).mp (by rw [sub_add_cancel]; exact (h k).1.2)⟩,
      (P.mass_susp w).symm.trans_le (h k).2⟩

theorem stable_clean : s.F.pre.triCat.Stable s.Clean where
  zero := ⟨0,0,0,fun k => s.fits_zero 0 0 0 le_rfl k
    ((s.F.eval k).exact.isZero (isZero_zero _))⟩
  left {x y z} t b c := by
    obtain ⟨q,w⟩ := s.F.pre.triCat.exists_loop z
    exact s.mid (t.rot' w) ((s.susp w).mpr c) b
  mid := s.mid
  right {x y z} t a b := by
    obtain ⟨q,w⟩ := s.F.pre.triCat.exists_susp x
    exact s.mid (t.rot w) b ((s.susp w).mp a)
end

variable {s} {d : ℕ}

theorem Clean.share {x : s.F.pre.Obj} (h : s.Clean x) {i} (r : (s.row i).Stock d) :
    s.Share x i := by
  obtain ⟨a,b,c,h⟩ := h
  refine ⟨⟨a,b,.of_forall fun j => (h _).1⟩, c, ?_⟩
  filter_upwards [r.lot] with j w
  dsimp only [row]
  have b' : (s.A (s.r ⟨i,j⟩)).P.Bench d := w.bench
  erw [Catalog.bid_family, b'.fare_eq L.base_mem]
  exact (h _).2

structure Mop (s : Stack U V W L) (x : s.F.pre.Obj) where
  y : s.clean.Obj
  inc : y.1 ⟶ x
  out : x ⟶ y.1
  retract : ∀ᶠ k in W.f, s.F.speck (inc ≫ out) k = s.F.speck (𝟙 _) k
  section_eq : ∀ᶠ k in W.f, s.F.speck (out ≫ inc) k = s.F.speck (𝟙 _) k

theorem Good.mop (g : s.Good d) (x : s.F.pre.Obj) : Nonempty (s.Mop x) := by
  classical
  have h : s.flat.Bulk L.base x.1 := x.2
  obtain ⟨⟨a,b,e⟩,c,m⟩ := h
  let t k := s.Fits a b (max c 0) k (x.1 k)
  have et : ∀ᶠ k in W.f, t k := by
    filter_upwards [e,m,g.flat.lot] with k e m w
    have b' : (s.A k).P.Bench d := w.bench
    unfold Stack.flat at m
    erw [Catalog.bid_family, b'.fare_eq L.base_mem] at m
    exact ⟨e,le_max_of_le_left m⟩
  let z k := if t k then x.1 k else 0
  have ez : ∀ᶠ k in W.f, z k = x.1 k := et.mono fun _ b => ite_eq_left b
  have f (k) : s.Fits a b (max c 0) k (z k) := by
    unfold z
    split
    · assumption
    · exact s.fits_zero _ _ _ (le_max_right ..) _ (isZero_zero _)
  have bulk : s.F.Bulk z := by
    refine ⟨⟨a,b,.of_forall fun k => (f k).1⟩, c, ?_⟩
    filter_upwards [m, ez] with k m e
    rwa [e]
  let y : s.clean.Obj := ⟨⟨z,bulk⟩,a,b,_,f⟩
  refine ⟨⟨y,
    s.F.speckles _ _ (fun k => if e : y.1.1 k = x.1 k then eqToHom e else 0),
    s.F.speckles _ _ (fun k => if e : y.1.1 k = x.1 k then eqToHom e.symm else 0), ?_, ?_⟩⟩
  all_goals
    filter_upwards [ez] with k e
    change y.1.1 k = x.1 k at e
    simp only [BUP.speck_comp, BUP.speck_speckles, BUP.speck_id, dite_eq_left e,
      eqToHom_trans, eqToHom_refl]

end Stack
end OAI.NumberTheory.Langlands.LatticeModifications.Lab
