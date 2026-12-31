module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MX
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Split

/-!
# Rowwise resolution

Resolve between packets of the same shape whose auxiliary ranks are related
by a uniform bound. The resolution is diagonal and uses a specified bank.

Uses and adapts `../../PIT/Split`, in particular its way of
producing supported matrices.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord

open CategoryTheory.Langlands

open PIT Filter
open scoped Ac

section

variable {B : Bench} (R : Graded B.N Grade) {r : B.S.Region} {n : ℕ}

/-- Pad and identify with a direct sum, then take its component maps. -/
private theorem auxiliary {X Y : B.N} (hr : B.S.Bank r)
    (h : B.rank X ≤ n * B.rank Y) :
    ∃ (f : Fin n → B.Arr X Y) (g : Fin n → B.Arr Y X),
      (∀ j, B.s.Supports r (f j)) ∧ (∀ j, B.s.Supports r (g j)) ∧
      (∑ j, f j ≫ₐ g j) = aid _ := by
  obtain ⟨Z, hZ⟩ := B.has_rank _ (sub_nonneg.mpr h)
  let ys : Fin n → B.N := fun _ => Y
  let c := (Cable.bp ys).map B.F
  have e : B.rank (bip X Z) = B.rank (bipro ys) := by
    simp [rank_bipro, hZ, ys]
  obtain ⟨i, hi⟩ := B.iso_bank hr e
  let a := B.F.map bip.inl ≫ₐ i.hom
  let b := i.inv ≫ₐ B.F.map bip.fst
  have ha : B.s.Supports r a := (B.s.supports_passive _ _).seq hi
  have hb : B.s.Supports r b := hi.inv.seq (B.s.supports_passive _ _)
  have hab : a ≫ₐ b = aid _ := by simp [a, b, ← AF.map_seq]
  refine ⟨fun j => a ≫ₐ c.proj j, fun j => c.incl j ≫ₐ b,
    fun j => ha.seq (B.s.supports_passive _ _),
    fun j => (B.s.supports_passive _ _).seq hb, ?_⟩
  conv_rhs => rw [← hab, ← Mor.aid_seq b, ← c.total, Mor.sum_seq, Mor.seq_sum]
  simp only [Mor.seq_assoc]

private theorem ent_support {x y : Atom B.N Grade} (e : x.g = y.g)
    {f : B.Arr x.aux y.aux} (hf : B.s.Supports r f) :
    B.s.Supports r (Ent.ofEq R B.A e f).arr := by
  have aux {d d' : Grade} (g : Car R B.A d x.aux y.aux)
      (h : B.s.Supports r g.arr) (t : d = d') :
      B.s.Supports r (g.regrade t).arr := by cases t; exact h
  exact aux _ (hf.seq (B.s.supports_passive _ _)) _

/-- Pure auxiliary maps turn into matrix entries between equal-grade atoms. -/
private theorem atom {x y : Atom B.N Grade} (e : x.g = y.g)
    (hr : B.S.Bank r) (h : B.rank x.aux ≤ n * B.rank y.aux) :
    ∃ (f : Fin n → Ent R B.A x y) (g : Fin n → Ent R B.A y x),
      (∀ j, B.s.Supports r (f j).arr) ∧ (∀ j, B.s.Supports r (g j).arr) ∧
      (∑ j, (f j).seq (g j)) = Ent.id _ _ _ := by
  obtain ⟨a, b, ha, hb, hab⟩ := auxiliary hr h
  refine ⟨_, _, fun j => ent_support R e (ha j), fun j => ent_support R e.symm (hb j), ?_⟩
  simp only [Ent.ofEq_seq]
  rw [← apply_sum_additive (Ent.ofEq R B.A (Eq.refl x.g))]
  · rw [hab]
    rfl
  · intro u v
    rw [Ent.ofEq, Car.pure_add, Car.regrade_add]
    rfl

private def Fine (r : B.S.Region) {p q : Pkt B.N Grade} (f : Mat R B.A p q) : Prop :=
  ∀ k l, B.s.Supports r (f.at k l).arr ∧
    ((p.term k).g ≠ (q.term l).g → f.at k l = 0)

variable {J : Fidx} {x y : J → Atom B.N Grade}

private theorem fine_rows (grade : ∀ k, (x k).g = (y k).g)
    (a : ∀ k, Ent R B.A (x k) (y k)) (ha : ∀ k, B.s.Supports r (a k).arr) :
    Fine R r (p := ⟨_, x⟩) (q := ⟨_, y⟩) (Mat.rows (fun k => k) a) := by
  intro k l
  rcases eq_or_ne k l with rfl | h
  · rw [Mat.rows_same]
    exact ⟨ha k, fun w => (w (grade k)).elim⟩
  · rw [Mat.rows_ne _ _ h]
    exact ⟨B.s.supports_zero _ _ _, fun _ => rfl⟩

private theorem year (grade : ∀ k, (x k).g = (y k).g)
    (hr : B.S.Bank r) (h : ∀ k, B.rank (x k).aux ≤ n * B.rank (y k).aux) :
    ∃ (f : Fin n → Mat R B.A ⟨_, x⟩ ⟨_, y⟩)
      (g : Fin n → Mat R B.A ⟨_, y⟩ ⟨_, x⟩),
      (∀ j, Fine R r (f j)) ∧ (∀ j, Fine R r (g j)) ∧
      (∑ j, (f j).seq (g j)) = Mat.id _ _ _ := by
  choose a b ha hb hab using fun k => atom R (grade k) hr (h k)
  refine ⟨fun j => Mat.rows (fun k => k) (fun k => a k j),
    fun j => Mat.rows (fun k => k) (fun k => b k j),
    fun j => fine_rows R grade _ (fun k => ha k j),
    fun j => fine_rows R (fun k => (grade k).symm) _ (fun k => hb k j), ?_⟩
  refine Mat.eq_id _ (fun k => ?_) (fun k l h => ?_)
  · simp only [Mat.sum_at, Mat.rows_seq_rows, Mat.rows_same]
    exact hab k
  · rw [Mat.sum_at]
    exact Finset.sum_eq_zero fun j _ => by rw [Mat.rows_seq_rows]; exact Mat.rows_ne _ _ h

end

variable {I : Type} {M : Machine I} {U : UFrame I} {r : Region M}

/-- Change only auxiliaries. -/
def withAux {N : I → Ac.{0}} (p : Batch N) (x : ∀ i, (p i).idx → N i) : Batch N :=
  fun i => ⟨_, fun k => ⟨((p i).term k).g, x i k⟩⟩

/-- Families of matrices resolving `p` through `q`, static
and supported in `r`. -/
def Resolution (U : UFrame I) (r : Region M) (p q : Batch M.N) : Prop :=
  ∃ (n : ℕ) (a : Fin n → MX M p q) (b : Fin n → MX M q p),
    (∀ j, (a j).Uses U r ∧ (a j).Static U) ∧ (∀ j, (b j).Uses U r ∧ (b j).Static U) ∧
    (∑ j, (a j).seq (b j)).Same U (MX.id _ _)

theorem diagonal (hr : ∀ᶠ i in U.f, (M.bench i).S.Bank (r i))
    (p : Batch M.N) (x y : ∀ i, (p i).idx → M.N i)
    (n : ℕ)
    (h : ∀ i k, (M.bench i).rank (x i k) ≤ n * (M.bench i).rank (y i k)) :
    Resolution U r (withAux p x) (withAux p y) := by
  choose! f g hf hg total using fun (i : I) (b : (M.bench i).S.Bank (r i)) =>
    year (x := (withAux p x i).term) (y := (withAux p y i).term)
      (M.R i) (fun _ => rfl) b (h i)
  refine ⟨n, (fun j i _ => f i j), (fun j i _ => g i j), fun j => ⟨?_, ?_⟩,
    fun j => ⟨?_, ?_⟩, ?_⟩
  · exact hr.mono fun i b _ k l => (hf i b j k l).1
  · exact hr.mono fun i b _ k l => (hf i b j k l).2
  · exact hr.mono fun i b _ k l => (hg i b j k l).1
  · exact hr.mono fun i b _ k l => (hg i b j k l).2
  · refine hr.mono fun i b mask => ?_
    rw [MX.sum_val]
    exact total i b

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Concord
