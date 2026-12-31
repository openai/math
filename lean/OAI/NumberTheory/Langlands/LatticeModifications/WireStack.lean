module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.WireOffer
public import OAI.NumberTheory.Langlands.LatticeModifications.WireSum
import OAI.NumberTheory.Langlands.LatticeModifications.ViewPile

/-!
# Tracking bundled offers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Palet
open Supply.Insert
open scoped Ac

variable {K N C : Ac.{0}} [Tensor K] [Tensor N] [Abel C] [Measured C]
  (G : Palet N C) (F : TFun K N)
variable {ι : Type} [Fintype ι] {X : ι → K} {Y : ι → N}
  (p : ∀ i, Mor (F (X i)) (Y i)) {E : N}

private lemma map_right_square {N : Ac} [Tensor N] {X Y Z W : N}
    {f : Mor X Y} {g : Mor Y W} {a : Mor X Z} {b : Mor Z W}
    (E) (h : f ≫ₐ g = a ≫ₐ b) :
    f ▷ₐ E ≫ₐ g ▷ₐ E = a ▷ₐ E ≫ₐ b ▷ₐ E := by
  rw [← wr_seq, ← wr_seq, h]

private lemma stack_map (a : ∀ i, G.Cut (F (X i) ⊗ₒ E)) :
    G.map (groupMap F p ▷ₐ E) (G.compile (F.toAF.seq (tRight E)) a) =
      G.stackCut (fun i => G.map (p i ▷ₐ E) (a i)) := by
  apply Piled.unique _ (G.stackCut_piled _)
  apply (compiled (F.toAF.seq (tRight E)) a).map
  · exact fun i => map_right_square E (incl_groupMap F p i)
  · exact fun i => map_right_square E (groupMap_proj F p i)

private lemma stack_comap (a : ∀ i, G.Cut (Y i ⊗ₒ E)) :
    G.comap (groupMap F p ▷ₐ E) (G.stackCut a) =
      G.compile (F.toAF.seq (tRight E)) (fun i => G.comap (p i ▷ₐ E) (a i)) := by
  refine Piled.unique ?_ (compiled (F.toAF.seq (tRight E)) (fun i => G.comap (p i ▷ₐ E) (a i)))
  apply (G.stackCut_piled a).comap
  · exact fun i => map_right_square E (incl_groupMap F p i)
  · exact fun i => map_right_square E (groupMap_proj F p i)

end OAI.NumberTheory.Langlands.LatticeModifications.Palet

namespace OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
open Filter Topology Supply Vacuum Dust
open scoped Ac

variable {s : Stove} {M : s.Press} {E : s.N} {L : Lamp M E}
variable {ι : Type} [Fintype ι] {X Y : ι → s.Wire} {Z : s.Wire}

lemma Shines.bundle {A : ∀ i, s.G.Cut ((X i).a ⊗ₒ E)} {B : ∀ i, (X i).Flashes L}
    (h : ∀ i, (X i).Shines L (A i) (B i)) :
    (bundle X).Shines L (s.G.stackCut A) (fun k => (s.c k).stackCut fun i => B i k) := by
  have sal := fun i => (h i).1
  choose t v eq using fun i => (h i).2
  have w := Mirror.Press.Plate.View.compile (s' := fun k i => t i k) v
    (fun i => s.D.comap _ (sal i))
  erw [← s.G.stack_comap s.F (fun i => (X i).p)] at w
  refine ⟨s.D.piled (s.G.stackCut_piled A) sal, _, w, ?_⟩
  filter_upwards [eventually_all.mpr eq] with k hk
  exact ((s.c k).stack_map (s.J k) (fun i => (X i).q k) (fun i => t i k)).trans
    (congrArg _ (funext hk))

lemma TracksTwo.bundle
    {f : ∀ i, Mor ((X i).v ⊗ₒ (Y i).v) Z.v} {g : ∀ i, Mor ((X i).a ⊗ₒ (Y i).a) Z.a}
    {h : ∀ i k, Mor ((X i).b k ⊗ₒ (Y i).b k) (Z.b k)}
    (sq : ∀ i, (X i).TracksTwo (Y i) Z (f i) (g i) (h i)) :
    (bundle X).TracksTwo (bundle Y) Z
      (Insert.bundle f) (Insert.bundle g) (fun k => Insert.bundle fun i => h i k) where
  a := Insert.bundle_quotient s.F f g _ _ Z.p (fun i => (sq i).a)
  b := (eventually_all.mpr fun i => (sq i).b).mono fun k q =>
    Insert.bundle_quotient (s.J k) f (fun i => h i k) _ _ (Z.q k) q

end OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Stove.Wire
