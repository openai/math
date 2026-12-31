module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Rear
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Circuit.Heard.CircuitStep
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.RankCheck
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Realizing sensors -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K J : Type} [Fintype K] [Fintype J]


/-- Transport a layout on the right wire to any balcony. -/
def Layout.map {B : R.D} (M : Layout B) (d : Balcony P D) : Layout (d.right B) where
  Λ := M.Λ
  D := d.right M.D
  r := d.right.map M.r
  e j := d.right.map (M.e j)

lemma Layout.map_valid {B : R.D} {M : Layout B} {k}
    (h : M.Valid k) (d : Balcony P D) : (M.map d).Valid k :=
  ⟨h.1, fun j => by unfold map; dsimp; erw [← AF.map_seq,h.2.1],fun i j ne => by
    unfold map; dsimp; rw [← AF.map_seq,h.2.2 _ _ ne,AF.map_zero]⟩

namespace Receiver

variable (r : Receiver F D)

private lemma aligns (a : Note E U) (ok : band R (E.S.obj U)) :
    r.rear a ok ≫ₐ (r.b.on r.σ).map ((R.Q 0).Hiso R.f ⟨_,ok⟩).hom =
    (F.cast r.b r.σ a.A (r.pos a.A)).hom ≫ₐ (r.b.on r.σ).map ((R.Q 0).Hmap R.f a.span) := by
  let L : R.D := ⟨_,r.pos a.A⟩
  let U' : R.D := ⟨_,ok⟩
  let f : Mor L U' := Mor.heart a.span
  let g : Mor (r.slot a.A) (r.b.on r.σ L) := Mor.heart (F.iso r.σ a.A).hom
  let φ := r.b.on r.σ
  let h' := (R.Q 0).Hiso R.f
  change (g ≫ₐ φ.map f) ≫ₐ φ.map (h' U').hom =
    (g ≫ₐ φ.map (h' L).hom) ≫ₐ φ.map ((R.Q 0).Hmap R.f f.unheart)
  rw [Mor.seq_assoc,Mor.seq_assoc,←AF.map_seq,Cuts.Hiso_nat,AF.map_seq]

private def post (ok : band R (E.S.obj U)) :
    IsoA (r.d.flat (r.b.on r.σ ⟨_,ok⟩)) (r.hit (E.S.obj U)) :=
  r.G.iso ((R.Q 0).Hiso R.f ⟨_,ok⟩)

private abbrev pre (A) := (r.d.openUp (F.A r.σ A) F.B).inv

private lemma echo_align (a : Note E U) (ok : band R (E.S.obj U)) :
    r.echo a = r.pre a.A ≫ₐ r.d.flat.map (r.rear a ok) ≫ₐ (r.post ok).hom := by
  change (_ ≫ₐ _) ≫ₐ _ =
    r.pre _ ≫ₐ r.d.flat.map _ ≫ₐ
    r.d.flat.map ((r.b.on r.σ).map ((R.Q 0).Hiso R.f ⟨_,ok⟩).hom)
  rw [Mor.seq_assoc,←r.d.flat.map_seq,r.aligns,AF.map_seq]
  rfl

private lemma tap_align
    (M : Layout F.B) {A : Blend R} {C : P.Left} (l : M.Λ → Mor (F.A r.σ A) C) :
    tap (M.map r.d) (fun i => r.d.left.map (l i)) =
      r.pre A ≫ₐ r.d.flat.map (r.key M l) ≫ₐ (r.d.openUp _ _).hom := by
  rw [key,tap,AF.map_sum,Mor.sum_seq,Mor.seq_sum]
  change (∑ i : M.Λ, r.d.left.map (l i) ⊗ₐ
    (r.d.right.map M.r ≫ₐ r.d.right.map (M.e i))) = _
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← AF.map_seq,r.d.natural,← Mor.seq_assoc,IsoA.inv_hom,Mor.aid_seq]

open Circuit

lemma tuned {M : Layout F.B} {cold : Cooled R.G (R.X 1) U}
    (ok : band R (E.S.obj U)) {tests} {δ p : ℝ}
    (locality : F.Local) (see : Sees F M cold r.σ tests δ p)
    (a : K → Note E U) (use : ∀ i, tests (a i).m) :
    Heard (M.map r.d) (r.test a) p δ := by
  obtain ⟨C,l,bd,h⟩ := r.calibrated ok locality see a use
  refine Heard.immediate (fun i j => r.d.left.map (l i j))
    ((P.rank.nonneg _).trans bd) ((r.d.left_len _).trans_le bd) ?_
  intro U' x
  let y i := x i ≫ₐ r.pre (a i).A
  have e : r.sound a x =
      (∑ i, y i ≫ₐ r.d.flat.map (r.rear (a i) ok)) ≫ₐ (r.post ok).hom := by
    rw [Mor.sum_seq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [echo_align r _ ok]
    simp only [y,Mor.seq_assoc]
  have t :
      (∑ i, x i ≫ₐ tap (M.map r.d) (fun j => r.d.left.map (l i j))) =
      (∑ i, y i ≫ₐ r.d.flat.map (r.key M (l i))) ≫ₐ (r.d.openUp _ _).hom := by
    rw [Mor.sum_seq]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [tap_align]
    simp only [y,Mor.seq_assoc]
    rfl
  erw [test,e,t,(len D).rk_seq_monic _ (r.post ok).hom_monic,
    (len D).rk_seq_monic _ (r.d.openUp C M.D).hom_monic]
  exact RankCheck.via (lengthR R) (len D) r.d.flat r.d.exact r.d.amount _ _ h y

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
