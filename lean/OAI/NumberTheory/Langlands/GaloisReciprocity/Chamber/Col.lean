module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rig.Foot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rates

/-!
# Column readout and interaction
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι] [DecidableEq ι]
  {b : Rig U R ι}

namespace Rig

variable (b) (k : ι) (q : b.Kick)

/-- Column pick. -/
def well : b.Pick :=
  ⟨_, fun i a => ((b.coord k).port i a).trans ((b i).kick k (q i a)).port⟩

lemma hot_well : (b.well k q).tag 1 = (b.coord k).tag 1 :=
  Pick.hot (fun _ _ _ _ => Iff.rfl)

lemma cold_well : (b.well k q).tag (-1) = b.col k q := by
  funext i a
  unfold col Bank.col
  have e := congrFun (congrFun (b.tag_coord k (-1)) i) a
  unfold axis at e
  rw [← e]
  exact ((b i).T.run_tag ..).symm

lemma put_well (i a x) (y : (b i).g.S) :
    ((b.well k q).port i a).put x y =
      ((q i a y).symm (q i a (x.2 k) x.1), Function.update x.2 k y) := by
  change ((q i a (Function.update x.2 k y k)).symm _, _) = _
  rw [Function.update_self]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma sub_well :
    (b.well k q).Sub (b.peak {k}) := by
  apply b.sub_peak
  · intro i a x y j h
    rw [b.put_well]
    exact Function.update_of_ne h _ _
  intro i a x y z e
  rw [b.same_peak] at e ⊢
  rw [b.put_well, b.put_well, e.2 k rfl, e.1]
  simp

lemma sub_coord {s} (hk : k ∈ s) : (b.coord k).Sub (b.axes s) := by
  intro i a
  obtain ⟨u,h⟩ := Port.inside_coord (a:=fun _ => (b i).g.Solo) hk
  exact ⟨u, by simp only [coord, axes, front, DigitPack.coord_eq, h, DigitPack.axes,
    Port.trans_assoc]⟩

lemma apart_coord_well {j} (hne : j ≠ k) :
    (b.coord j).Apart (b.well k q) :=
  (b.sub_coord j (show j ∈ ({k} : Set ι)ᶜ from hne)).apart
    ((b.sub_well k q).apart (b.apart_peak disjoint_compl_right)).symm

end Rig

namespace Voice.Tuned

variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}
variable [Finite R] {r : ℝ} (h : V.Tuned r) {j k : ι} {u : b.Sensor} {q : b.Kick}
include h

lemma well (c : V.Column k q) : V.Sworn (b.well k q) 1 where
  rate := h.rates.marker
  ok_hot := by rw [b.hot_well]; exact (h.coord k).ok_hot
  ok_cold := by rw [b.cold_well]; exact c.ok
  opp := by
    unfold read
    rw [b.hot_well, b.tag_coord, b.cold_well]
    exact congrArg Score2.toScore c.opp

/-- The row measurement splits the column endpoint, as soon as we have
the physical pairing bound against its hot pole. No opposition required
of column. -/
lemma respects_col (o : V.Row j u) (v : b.Line j) (hne : j ≠ k)
    (ok : V.ok (b.col k q)) (p : b.PairLower (v.endpoint u) (b.col k q) 0) :
    (h.pick o v).key.Respects (V.out (b.col k q)) := by
  rw [← v.hot] at p
  apply (h.pick o v).respects ⟨ok, h.rates.gauss_col ..⟩ p
  rw [v.cold, ← b.cold_well, neg_zero]
  intro d hd
  exact .of_forall fun i a => hd.le.trans_eq
    ((b i).T.pair_tag_apart (b.apart_coord_well k q hne i a) _ _).symm

lemma respects_coord (o : V.Row j u) (v : b.Line j) (hne : j ≠ k) :
    (h.pick o v).key.Respects (V.read (b.coord k) 1) := by
  rw [← V.read_axes_singleton]
  exact (h.pick o v).respects_off (h.axes _) (v.axes_off u hne)

end Voice.Tuned

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
