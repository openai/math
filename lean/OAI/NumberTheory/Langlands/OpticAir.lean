module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pencil
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Grow
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TrimStrong
import OAI.NumberTheory.Langlands.AG.Op.Wind.WindProd

/-! # Through the slot -/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Op.Wind.Splice
open Space

variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]

private lemma focus {I : Type} [Fintype I] {X Y : I → Space k}
    {f : ∀ i, X i ⟶ Y i} {d : I → ℤ} (h : ∀ i, Wind (f i) (d i))
    {i : I} {P B : Space k} {p : P ⟶ B} {b : X i ⟶ B}
    (z : Splice p b (f i) (d i)) :
    Splice p (pi.π X i ≫ b) (pi.map f) (∑ i, d i) := by
  let g : Unit → (P ⟶ B) := fun _ => p
  let a : Unit → I := fun _ => i
  let bd : ∀ j, X (a j) ⟶ B := fun _ => b
  let one (S : Space k) : S ⟶ pi (fun _ : Unit => S) := pi.lift fun _ => 𝟙 _
  have (S : Space k) : IsIso (one S) :=
    ⟨pi.π _ (), rfl, rfl⟩
  have l : IsPullback (one P) p (pi.map g) (one B) :=
    .of_horiz_isIso ⟨rfl⟩
  exact replace (show Function.Injective a from fun _ _ _ => Subsingleton.elim _ _) bd ((pb.isPullback p (pi.π X i ≫ b)).paste_horiz l) h fun _ => z

private lemma port {P P' B B' X Y : Space k}
    {p : P ⟶ B} {p' : P' ⟶ B'} {b : X ⟶ B'}
    {u : P' ⟶ P} {v : B' ⟶ B} (sq : IsPullback u p' p v)
    {f : X ⟶ Y} {d : ℤ}
    (h : Splice p (b ≫ v) f d) : Splice p' b f d := by
  let s := (pb.isPullback p' b).paste_horiz sq
  let t := pb.isPullback p (b ≫ v)
  unfold Splice
  rw [← IsPullback.isoIsPullback_hom_snd _ _ s t, Category.assoc]
  exact (zero_add d) ▸ (iso _).comp h

end OAI.NumberTheory.Langlands.AG.Op.Wind.Splice

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
open AG Space

variable {R : Roster} {S : Shape R} {r : S.Rattle}
  (z : r.Hot)

private noncomputable abbrev reach : S.uArena ⟶ z.river :=
  prod.fst ≫ pi.π S.arenaSlot z.i ≫ z.well

private lemma carry (m : ℕ∞) {w : List (Step R.n R.E)}
    (h : (S.profile z.i).word = w)
    (hp : w = z.a.pre ++ ([z.a.x,z.a.y] ++ z.a.post)) :
    S.slotAs m z.i h ≫ returnLeg.path .. ≫ z.midAs hp =
      S.slot m z.i ≫ returnLeg.path .. ≫ z.midAs (h.trans hp) := by
  subst w; rfl

private lemma carry_eq (m : ℕ∞) :
    z.chute m ≫ returnLeg.path .. ≫ chain.mid .. =
    S.retreat m ≫ z.reach :=
  carry z m ((r.tip z.i).src z.h) rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [GrassChowAPI R.k] [FlatAPI R.k] [ChowModelAPI R.k]
  [ChainOrientation R.p R.k R.n R.E] [ChainOrientationLaws R.p R.k R.n R.E]
  [CrossWind R.p R.k R.n R.E]

private lemma air : Op.Wind.Splice z.inlet z.reach S.footing (S.dim : ℤ) := by
  have s (i : R.I) := (chain.orient_strong R.p R.k (S.profile i).word).wind.base
    (pb.isPullback _ (latSpace.F R.p R.k R.n 1 R.σ))
  have t := (z.slotWind ((r.tip z.i).src z.h)).base (pb.isPullback _
    (latSpace.F R.p R.k R.n 1 R.σ))
  have aux := S.auxStrong
  rw [Finset.sum_neg_distrib] at aux
  rw [S.dim_word_sum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum,add_comm]
  exact (t.focus s).pre (aux.wind.base (prod.isPullback ..).flip)

public lemma draft [JetOrientation R.p R.k R.n R.E] [ArenaLaws R] (m : ℕ) :
    Op.Wind (pb.snd (z.pane m) (z.chute m) ≫ S.foot m)
      ((R.jetDimens m : ℤ) + S.dim) := by
  refine Op.Wind.Splice.port (uGear.core_isPullback ..) ?_
  rw [z.carry_eq]
  exact z.air.pre (ArenaLaws.retreat S m).wind

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
