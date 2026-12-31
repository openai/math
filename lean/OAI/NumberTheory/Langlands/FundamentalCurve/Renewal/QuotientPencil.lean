module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.DomainBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.MonoDegree
import OAI.NumberTheory.Langlands.ED.PencilBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Quotient pencils

A pointwise quotient of a bundle pencil has pencil rows epic. If
rank and degree are balanced, pencil exactness then reduces to
columns being monic. We can check the latter when embedded into
one or two pencils on the same domain.

Application to a broad profile split in two pieces: take the quotient
of the tape landing in the biproduct of the slots.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections ED
open scoped Ac

variable {R : Arith}

/-- A numerical criterion for strict exactness. -/
theorem strict {X Y Z : R.C} {c : Mor X Y} {r : Mor Y Z}
    (hc : c.Monic) (hr : r.Epic) (h : c ≫ₐ r = 0)
    (hk : R.rk Y = R.rk X + R.rk Z)
    (hd : R.deg Y ≤ R.deg X + R.deg Z) :
    ShortExactA c r := by
  have he : ShortExactA r.ker.incl r := ⟨r.ker.incl_monic, r.exact_ker, hr⟩
  let i := he.exact.lift he.monic c h
  have hi : i ≫ₐ r.ker.incl = c := he.exact.lift_seq ..
  have him : i.Monic :=
    Mor.Monic.of_seq (g := r.ker.incl) (hi.symm ▸ hc)
  rw [R.rk_exact he] at hk
  rw [R.deg_exact he] at hd
  have e := R.isIso_of_deg him (by linarith) (by linarith)
  refine ⟨hc, ?_, hr⟩
  rw [← hi]
  rw [ExactA.iff_range]
  rw [e.epic.range_seq, Sb.range_incl]

variable [Division] {d : Type} [Fintype d]
variable (A : Diagram d R.B)

abbrev column (W : Width d) (i : d) :=
  bip.lift (R.obj.map (A.map (Division.s W i))) (R.obj.map (A.map (Division.t W i)))

abbrev row (W : Width d) (i : d) :=
  bip.desc (-R.obj.map (A.map (Division.t (W + axis i) i)))
    (R.obj.map (A.map (Division.s (W + axis i) i)))

variable {A} {B : Diagram d R.B}
variable {D : Set (Width d)} {W : Width d}
variable {s : Scalar R}
variable {p : ∀ W, Mor (A W) (B W)}

theorem column_row (h : IsPencil s.target D A) (hw : W ∈ D) (i : d) :
    ShortExactA (column A W i) (row A W i) :=
  h.pencil W hw i

theorem natural_obj (hp : A.Natural B D p) {V} (hw : W ∈ D) (hv : V ∈ D)
    (a : Division.Arrow W V) :
    R.obj.map (A.map a) ≫ₐ R.obj.map (p V) = R.obj.map (p W) ≫ₐ R.obj.map (B.map a) :=
  hp hw hv a

theorem column_natural (hd : IsDomain D) (hp : A.Natural B D p)
    (hw : W ∈ D) (i : d) :
    column A W i ≫ₐ bip.map (R.obj.map (p _)) (R.obj.map (p _)) =
      R.obj.map (p W) ≫ₐ column B W i := by
  apply bip.ext_in <;> simp [column, natural_obj hp hw (hd.axis hw i)]

theorem row_natural (hd : IsDomain D) (hp : A.Natural B D p)
    (hw : W ∈ D) (i : d) :
    row A W i ≫ₐ R.obj.map (p _) =
      bip.map (R.obj.map (p _)) (R.obj.map (p _)) ≫ₐ row B W i := by
  have hv := hd.axis hw i
  apply bip.ext_out <;> simp [row, natural_obj hp hv (hd.axis hv i)]

theorem row_epic (h : IsPencil s.target D A) (hp : A.Natural B D p)
    (he : ∀ W ∈ D, (R.obj.map (p W)).Epic)
    (hw : W ∈ D) (i : d) :
    (row B W i).Epic := by
  have e := (column_row h hw i).epic.seq (he _ (h.domain.axis (h.domain.axis hw i) i))
  rw [row_natural h.domain hp hw i] at e
  exact Mor.Epic.of_seq e

theorem column_monic (h : IsPencil s.target D B) (hp : A.Natural B D p)
    (hw : W ∈ D) (hm : (R.obj.map (p W)).Monic) (i : d) :
    (column A W i).Monic := by
  have e := hm.seq (column_row h hw i).monic
  rw [← column_natural h.domain hp hw] at e
  exact Mor.Monic.of_seq e

private theorem column_zero (h : IsPencil s.target D B) (hp : A.Natural B D p)
    (hw : W ∈ D) (i : d) :
    (column A W i).ker.incl ≫ₐ R.obj.map (p W) = 0 := by
  apply (column_row h hw i).monic.cancel.mp
  rw [Mor.seq_assoc, ← column_natural h.domain hp hw, ← Mor.seq_assoc,
    (column A W i).exact_ker.seq_eq_zero]; simp

theorem column_pair {C : Diagram d R.B} {q : ∀ W, Mor (A W) (C W)}
    (h : IsPencil s.target D B) (hp : A.Natural B D p)
    (h' : IsPencil s.target D C) (hq : A.Natural C D q)
    (hw : W ∈ D)
    (hm : (bip.lift (R.obj.map (p W)) (R.obj.map (q W))).Monic) (i : d) :
    (column A W i).Monic := by
  apply (column A W i).exact_ker.monic_iff.mpr
  apply hm.cancel.mp
  apply bip.ext_in <;> simp [column_zero h hp hw, column_zero h' hq hw]

/-- Balance conditions along the basic pencils. -/
structure EvenPrice (D : Set (Width d)) (S : Width d → R.B) : Prop where
  rank {W : Width d} : W ∈ D → ∀ i,
    2 * brank (S (W+axis i)) = brank (S W) + brank (S (W+axis i+axis i))
  degree {W : Width d} : W ∈ D → ∀ i,
    2 * bdeg (S (W+axis i)) = bdeg (S W) + bdeg (S (W+axis i+axis i))

theorem EvenPrice.strict (b : EvenPrice D A) (hw : W ∈ D) (i : d)
    (hc : (column A W i).Monic) (hr : (row A W i).Epic)
    (hz : column A W i ≫ₐ row A W i = 0) :
    ShortExactA (column A W i) (row A W i) := by
  apply Renewal.strict hc hr hz
  · have e (X : R.B) : R.rk (R.obj X) = brank X := R.rank_iso (X : R.Bundle).iso
    rw [R.rk_bip, e, e, e, ← two_mul]
    exact b.rank hw i
  · rw [R.deg_bip, ← two_mul]
    exact (b.degree hw i).le

/-- The pencil property descends to a balanced quotient if columns are monic. -/
theorem quotientPencil
    (ht : s.target.Effective) (h : IsPencil s.target D A)
    (hp : A.Natural B D p) (he : ∀ W ∈ D, (R.obj.map (p W)).Epic)
    (hb : EvenPrice D B) (hc : ∀ W ∈ D, ∀ i, (column B W i).Monic) :
    IsPencil s.target D B := by
  have cancel {W} (hw : W ∈ D) {Z : R.B} {f g : Mor (B W) Z}
      (h : p W ≫ₐ f = p W ≫ₐ g) : f = g :=
    show R.obj.map f = R.obj.map g from (he W hw).cancel.mp h
  refine ⟨h.domain, ?_, ?_, ?_, ?_, ?_⟩
  · intro W hw; apply cancel hw; rw [← hp hw hw, h.id W hw]; simp
  · intro W V U hw hv hu a b; apply cancel hw
    rw [← Mor.seq_assoc, ← hp hw hv, Mor.seq_assoc, ← hp hv hu, ← hp hw hu,
      h.comp hw hv hu, Mor.seq_assoc]
  · intro W V hw hv a b; apply cancel hw
    rw [Mor.seq_add, ← hp hw hv, h.add hw hv, Mor.add_seq, hp hw hv, hp hw hv]
  · intro W hw k; apply cancel hw
    rw [← hp hw hw, h.scalar W hw, ht.natural]
  · intro W hw i
    refine hb.strict hw i (hc W hw i) (row_epic h hp he hw i) ?_
    apply (he W hw).cancel.mp
    rw [← Mor.seq_assoc, ← column_natural h.domain hp hw, Mor.seq_assoc,
      ← row_natural h.domain hp hw, ← Mor.seq_assoc, (column_row h hw i).exact.seq_eq_zero]
    simp

section Desc

variable {S : Width d → R.B} (q : ∀ W, Mor (A W) (S W))

/-- Diagram on the quotients. -/
@[instance_reducible] def quot : Diagram d R.B where
  obj := S
  map {W V} a := Classical.epsilon fun f => A.map a ≫ₐ q V = q W ≫ₐ f

theorem quot_natural (hq : ∀ W ∈ D, (R.obj.map (q W)).Epic)
    (h : ∀ ⦃W V⦄, W ∈ D → V ∈ D → ∀ a : Division.Arrow W V,
      (R.obj.map (q W)).ker.incl ≫ₐ R.obj.map (A.map a) ≫ₐ R.obj.map (q V) = 0) :
    A.Natural (quot q) D q := by
  intro W V hw hv a
  apply Classical.epsilon_spec (p := fun f => A.map a ≫ₐ q V = q W ≫ₐ f)
  have ex := (R.obj.map (q W)).exact_ker
  exact ⟨ex.desc (hq W hw) _ (h hw hv a), (ex.seq_desc (hq W hw) _ (h hw hv a)).symm⟩

theorem quot_of_natural (hp : A.Natural B D p) :
    A.Natural (quot p) D p := by
  intro W V hw hv a
  exact Classical.epsilon_spec (p := fun f => A.map a ≫ₐ p V = p W ≫ₐ f)
    ⟨_, hp hw hv a⟩

theorem quot_iso (hp : A.Natural B D p) (he : ∀ W ∈ D, (R.obj.map (p W)).Epic) :
    B.IsoOn (quot p) D := by
  have same {W V} (hw : W ∈ D) (hv : V ∈ D) (a : Division.Arrow W V) :
      B.map a = (quot p).map a :=
    show R.obj.map _ = R.obj.map _ from
      (he W hw).cancel.mp ((hp hw hv a).symm.trans (quot_of_natural hp hw hv a))
  refine Diagram.IsoOn.mk (fun _ _ => .refl _) (fun W V hw hv a => ?_)
  simpa using! same hw hv a

variable {q} {r : ∀ W, Mor (S W) (B W)}

/-- Naturality through an epic. -/
theorem via_epic {X : Diagram d R.B} {q : ∀ W, Mor (A W) (X W)}
    {r : ∀ W, Mor (X W) (B W)}
    (hq : A.Natural X D q)
    (he : ∀ W ∈ D, (R.obj.map (q W)).Epic)
    (hp : A.Natural B D p)
    (h : ∀ W ∈ D, q W ≫ₐ r W = p W) :
    X.Natural B D r := by
  intro W V hw hv a
  have e : q W ≫ₐ X.map a ≫ₐ r V = q W ≫ₐ r W ≫ₐ B.map a := by
    rw [← Mor.seq_assoc, ← hq hw hv, Mor.seq_assoc, h V hv, hp hw hv, ← h W hw,
      Mor.seq_assoc]
  exact show R.obj.map _ = R.obj.map _ from (he W hw).cancel.mp e

private theorem quot_zero
    (hp : A.Natural B D p) (h : ∀ W ∈ D, q W ≫ₐ r W = p W)
    {W V} (hw : W ∈ D) (hv : V ∈ D) (a : Division.Arrow W V) :
    (R.obj.map (q W)).ker.incl ≫ₐ R.obj.map (A.map a) ≫ₐ R.obj.map (q V) ≫ₐ
      R.obj.map (r V) = 0 := by
  rw [← R.obj.map_seq, h V hv, ← R.obj.map_seq, hp hw hv, ← h W hw,
    Mor.seq_assoc, R.obj.map_seq, ← Mor.seq_assoc, (R.obj.map (q W)).exact_ker.seq_eq_zero,
    Mor.zero_seq]

/-- Glue from two quotient pencils. -/
theorem gluePencil {C : Diagram d R.B} {p' : ∀ W, Mor (A W) (C W)}
    {r' : ∀ W, Mor (S W) (C W)}
    (ht : s.target.Effective)
    (h : IsPencil s.target D A)
    (hb : IsPencil s.target D B) (hp : A.Natural B D p)
    (hc : IsPencil s.target D C) (hp' : A.Natural C D p')
    (hr : ∀ W ∈ D, q W ≫ₐ r W = p W)
    (hr' : ∀ W ∈ D, q W ≫ₐ r' W = p' W)
    (hm : ∀ W ∈ D, (bip.lift (R.obj.map (r W)) (R.obj.map (r' W))).Monic)
    (he : ∀ W ∈ D, (R.obj.map (q W)).Epic)
    (hn : EvenPrice D S) :
    IsPencil s.target D (quot q) ∧ A.Natural (quot q) D q := by
  have hq := quot_natural q he (by
    intro W V hw hv a
    apply (hm V hv).cancel.mp
    apply bip.ext_in
    · simpa using quot_zero hp hr hw hv a
    · simpa using quot_zero hp' hr' hw hv a)
  refine ⟨quotientPencil ht h hq he hn ?_, hq⟩
  exact fun W hw => column_pair hb (via_epic hq he hp hr)
    hc (via_epic hq he hp' hr') hw (hm W hw)

end Desc

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
