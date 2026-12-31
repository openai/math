module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Uncorks
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Stored.Active

/-! Annual pointwise criterion for CoreBeta. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter

variable {I : Type} {M : Machine I} {p q : Batch M.N} {U : UFrame I} {y : Finset ℕ}

structure Machine.Backs (M : Machine I) (i : I)
    {p q : Pkt (M.N i) Grade} (f : Mat (M.R i) (M.bench i).A p q)
    (z : Pkt (M.N i) Grade) : Prop where
  cancel {g h : Mat (M.R i) (M.bench i).A z p} : g.seq f = h.seq f → g = h
  lifts (g : Mat (M.R i) (M.bench i).A z q) :
    ∃ h : Mat (M.R i) (M.bench i).A z p, h.seq f = g
  reflects {g : Mat (M.R i) (M.bench i).A z p} {r} :
    (∀ k l, (M.bench i).s.Supports r ((g.seq f).at k l).arr) →
    ∀ k l, (M.bench i).s.Supports r (g.at k l).arr

lemma MX.CoreBeta.mk_pointwise {f : MX M p q} (uses : ∀ r, f.Uses U r)
    (h : ∀ᶠ i in U.f, ∀ j z, z.Stays y → M.Backs i (f.val i j) z) :
    f.CoreBeta U y where
  uses := uses _
  cancel hz _ _ eq := by
    filter_upwards [h, hz, eq] with i hi zi ei j
    exact (hi j _ zi).cancel (ei j)
  factor {z} hz g := by
    choose! k lift using fun i j (b : M.Backs i (f.val i j) (z i)) =>
      b.lifts (g.val i j)
    refine ⟨k, ?_⟩
    filter_upwards [h, hz] with i hi zi j
    exact lift i j (hi j _ zi)
  reflects hz _ _ u := by
    filter_upwards [h, hz, u] with i hi zi ui j
    exact (hi j _ zi).reflects (ui j)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

open scoped Ac

variable (B : Bench) {ι : Type} [Finite ι]

structure Fans (Z X : B.N) {Y : ι → B.N} (u : ∀ i, B.Arr X (Y i)) : Prop where
  cancel {f g : B.Arr Z X} : (∀ i, f ≫ₐ u i = g ≫ₐ u i) → f = g
  lifts (v : ∀ i, B.Arr Z (Y i)) : ∃ f : B.Arr Z X, ∀ i, f ≫ₐ u i = v i
  reflects {f : B.Arr Z X} {r} : (∀ i, B.s.Supports r (f ≫ₐ u i)) → B.s.Supports r f

lemma fans (Z : B.N) {X Y : ι → B.N} (P : BiproData X) (u : ∀ i, B.Arr P.obj (Y i))
    (h : ∀ i, ∃ k : IsoA (X i) (Y i), u i = B.F.map (P.proj i ≫ₐ k.hom)) :
    B.Fans Z P.obj u := by
  let := Fintype.ofFinite ι
  choose k eq using h
  have a {f g : B.Arr Z P.obj} (e : ∀ i, f ≫ₐ u i = g ≫ₐ u i) : f = g := by
    refine (B.F.mapBipro P).ext_in fun i =>
      (B.F.map_isIso (k i).hom_isIso).cancel_right.mp ?_
    change (_ ≫ₐ B.F.map _) ≫ₐ _ = (_ ≫ₐ B.F.map _) ≫ₐ _
    rw [Mor.seq_assoc, Mor.seq_assoc, ← B.F.map_seq, ← eq]
    exact e i
  let w i := (k i).inv ≫ₐ P.incl i
  have b (v : ∀ i, B.Arr Z (Y i)) (i) :
      (∑ j, v j ≫ₐ B.F.map (w j)) ≫ₐ u i = v i := by
    rw [Mor.sum_seq, eq, Finset.sum_eq_single i]
    · rw [Mor.seq_assoc, ← B.F.map_seq]
      simp [w, Mor.seq_assoc, ← Mor.seq_assoc (P.incl i), P.diag]
    · intro j _ ne
      rw [Mor.seq_assoc, ← B.F.map_seq]
      simp [w, Mor.seq_assoc, ← Mor.seq_assoc (P.incl j), P.off ne]
    · simp
  refine ⟨a, fun v => ⟨_, b v⟩, ?_⟩
  intro f r hf
  rw [← a (b (fun i => f ≫ₐ u i))]
  refine Finset.sum_induction _ _ (fun _ _ x y => x.add y)
    (B.s.supports_zero ..) fun i _ => (hf i).seq (B.s.supports_passive _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Bench
