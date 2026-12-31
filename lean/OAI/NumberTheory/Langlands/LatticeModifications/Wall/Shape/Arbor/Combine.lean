module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Garland
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.FlagAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor.Bloom
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tolerance
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Tar

/-! Residual frame adaptation input to forest. -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
open Hasse AG _root_.CategoryTheory

variable {n b : ℕ}

lemma segment (s : Sig b n) (i : Fin n) : ∃ a, s.In a i := by
  let H := Finset.univ.filter fun x : s.State => i.val < s.rank x
  have ne : H.Nonempty := ⟨⊤,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    rw [s.rank_top]; exact i.isLt⟩⟩
  let x := H.min' ne
  have hi := (Finset.mem_filter.mp (show x ∈ H from H.min'_mem ne)).2
  let a : s.Jump := ⟨x,show s.rank ⊥ < s.rank x by
    rw [s.rank_bot]; exact Nat.zero_le _ |>.trans_lt hi⟩
  refine ⟨a,le_of_not_gt fun lo => a.lt.not_ge ?_,hi⟩
  exact H.min'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,lo⟩)

def stripes (R : Roster) (s : Sig b n) {D : ℕ} (hd : 0 < D) : Slats n where
  black i j := ∃ x, j.val < s.rank x ∧ s.rank x ≤ i.val
  gray i j := ∃ a, s.In a i ∧ s.In a j
  d := R.p ^ (D * s.turns)
  big := Nat.one_lt_pow (Nat.mul_pos hd s.turns_pos).ne'
    (Fact.out : R.p.Prime).one_lt
  rows i := by
    obtain ⟨a,l,r⟩ := segment s i
    exact ⟨_,_,l,r, fun _ _ u v => ⟨_,v,u⟩, fun _ _ u v => ⟨_,v,u⟩,
      fun _ _ u v x y => ⟨a,⟨u,v⟩,x,y⟩⟩

lemma agrees (R : Roster) (s : Sig b n) {D : ℕ} (hd : 0 < D)
    {A : Type} [CommRing A] (f : MatUnit n A) :
    s.Roof R.p D f ↔ (stripes R s hd).roof f.val := by
  constructor
  · intro h
    exact ⟨by rintro i j ⟨x,u,v⟩; exact h.1 _ _ _ u v,
      by rintro i j ⟨a,u,v⟩; exact h.2 _ _ _ u v⟩
  · intro h
    exact ⟨fun x i j u v => h.1 i j ⟨x,u,v⟩,
      fun a i j u v => h.2 i j ⟨a,u,v⟩⟩

def garland (R : Roster) [FlagAPI] (s : Sig b n) {D : ℕ} (hd : 0 < D) :
    Garland R D s where
  slats := stripes R s hd
  fit := Pair.Adapted D s
  map φ _ _ h := Pair.Adapted.map h _
  shift m c a := flags.adapted_arrow m c a
  coset m s _ g u := (flags.adapted_mul m s g u).trans (agrees R _ hd u)
  extend {A} _ {T} m h := by
    obtain ⟨B,_,_,_,φ,e,su,g,a⟩ := flags.adapted_exists m h hd
    let := (φ.comp (algebraMap R.k A)).toAlgebra
    let := φ.toAlgebra
    have : Algebra.Etale A B := e
    exact ⟨CommAlgCat.of R.k B,inferInstance,
      CommAlgCat.ofHom { φ with commutes' := fun _ => rfl },(inferInstance : Module.Flat A B),su,g,a⟩

public theorem passportOf (R : Roster) [FlagAPI] : Passport R :=
  @passport R (fun _ s hd => ⟨garland R s hd⟩)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

/-! Flowering knots from tether estimates. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor

open AG Cable Filter Space

variable {R : Roster} {S : Shape R} [RelPicAPI R.p R.k] [BackAPI R.p R.k] [PanelBillAPI R]

lemma knot_flowers (k : Knots S) :
    ∀ᶠ l : ℕ in atTop, ∀ hl : 1 ≤ (l:ℕ∞), (knot k).Flowers hl := by
  rcases k with ⟨i,v⟩ | ⟨i,j⟩
  · refine eventual_flowers (u:=3 * (S.profile i).word.length) (S.vertexCable i v)
      rfl (by simpa using! S.narrow_vertex i v) (S.bill_vertexCable i v) ?_
    intro A _ l D x y
    exact S.tether_vertexRoll i v D
  · refine eventual_flowers (u:=2) (S.auxCable i j) rfl
      (by simpa using! S.narrow_aux i j) (S.bill_auxCable i j) ?_
    intro A _ l D x y
    exact S.tether_auxRoll i j D

public theorem eventually_rooted (S : Shape R) [ChartDimAPI R.k] [AmpleAPI]
    [CourtyardAPI R.k] [GD.TileAPI R.k] [GD.ExtractionAPI R.k] [Pollen R]
    (pass : Passport R) :
    ∀ᶠ l in atTop, S.Rooted l := by
  have fl : ∀ᶠ l : ℕ in atTop, ∀ k : Knots S, ∀ hl : 1 ≤ (l:ℕ∞), (knot k).Flowers hl :=
    eventually_all.mpr knot_flowers
  filter_upwards [fl, eventually_ge_atTop 1] with l h pos
  exact (flush (hl := by exact_mod_cast pos) pass (fun k => h k _)).rooted

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Arbor
