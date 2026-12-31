module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Cashier
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Hall.Usher

/-!
# Punching all slots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}

open scoped Classical
open Chorale Role Crystal
variable {v : Viewport U} {d : Day Z (Ax S)} {N : Stand r.v Z}
  {h : Theater N v} {c : Cast Z}

open Fare
variable {o : h.Staff} {W : Directory o d} {t : d.Turn} {q : Charge Z}

structure Prints (W : Directory o d) (t : d.Turn) (c : Cast Z) (q : Charge Z) where
  check : q ∈ d.Q.checks
  admitted : h.Admits c
  here (k) : Hall.Receipt q k t (c.lead k) (W.book k) (pitches o c k)

lemma prints (W : Directory o d) (t : d.Turn)
    (ad : h.Admits c) (compact : Compact o d.book c) (hq : q ∈ d.Q.checks) :
    Nonempty (Prints W t c q) :=
  ⟨hq, ad, fun k => (Hall.receipt q k t (W.lead k) (ad k) _
    (W.read ad compact k)).some⟩

namespace Prints

variable (M : Prints W t c q)

def run : h.Wave := fun k => {
    crowd := (M.here k).groups
    t := fun i j => q.s k - (M.here k).g i j
    g := (M.here k).g
  }

def strike (l : Z) : h.Wave := fun k =>
  { M.run k with g := fun i j => raise q k ((M.here k).g i j) l }

lemma lit : M.run.Lit d.book c (c.tint q.s) := by
  intro k
  refine ⟨q.s k, ⟨(M.here k).house (M.admitted k), ?_⟩,
    fun _ ha => c.play _ k ha⟩
  filter_upwards [(M.here k).issued] with i hi
  exact fun j _ => ⟨Repertoire.check _ M.check (hi.1 j) k,
    (Repertoire.fee _ M.check (hi.1 j)).1, sub_add_cancel ..⟩

lemma strike_lit (l) :
    (M.strike l).Lit d.book c (c.tint (q.next l)) := by
  intro k
  refine ⟨_, ⟨(M.here k).house (M.admitted k), ?_⟩,
    fun _ ha => c.play _ k ha⟩
  filter_upwards [(M.here k).issued] with i hi
  intro j _
  refine ⟨Repertoire.check _ M.check (hi.1 j) k, ?_, Fare.move ..⟩
  change raise q k ((M.here k).g i j) l ∈ _
  have := Repertoire.fee _ M.check (hi.1 j)
  unfold raise
  split
  · exact this.2
  · exact this.1

lemma playing : M.run.Playing c t.ratio := by
  intro k
  filter_upwards [(M.here k).issued] with i hi
  exact fun j hj => ⟨q.good _ (hi.1 j), hi.2.2.1 j hj⟩

lemma punchable :
    ∀ᶠ i in U.f, ∀ x, (punch q (M.run.notes i x)).Valid := by
  filter_upwards [eventually_all.mpr fun k => (M.here k).issued] with i hi
  exact fun x => Fare.valid _ _ (fun k => (hi k).1 _)

def bill (i) (x : h.Seat i) :=
  ∏ k, ticket q k (pitches o c k i (x k)) (M.run.notes i x k)

lemma budget :
    ∀ᶠ i in U.f,
      ∑ x ∈ M.run.seats i, M.bill i x ≤
        (d.α ^ Z.card * h.portion t c i) *
          ∑ l : W.roll.L i, q.rate (Fintype.card (Ax S)) (W.scale c i l) := by
  filter_upwards [eventually_all.mpr fun k => (M.here k).issued] with i hi
  have h0 := Finset.prod_le_prod₀
    (s := Finset.univ)
    (f := fun k => ∑ x ∈ ((M.here k).groups i).seats,
      ticket q k (pitches o c k i x) ((M.here k).g i x.1))
    (fun _ _ => Finset.sum_nonneg fun _ _ => ticket_nonneg ..)
    (fun k _ => (hi k).2.2.2)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_coe, Finset.prod_univ_sum, Finset.prod_univ_sum] at h0
  rw [← Finset.sum_attach
    (Fintype.piFinset fun k => ((W.book k).seats i).seats)] at h0
  simp only [charge]
  exact h0

end Prints

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Theater
