module

public import OAI.NumberTheory.Langlands.Low.Hide
public import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpControl
public import OAI.NumberTheory.Langlands.Wires.Ticks
import OAI.NumberTheory.Langlands.GraphSquare

/-! Dynamics at every width of a passive vat. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Low.Vat

open CategoryTheory.Langlands

open scoped Ac
noncomputable section

variable {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] [TauDepth C] [LocalCore C]
    [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
    {F : TFun N (FB C)} {S : Store.{0}} {B : ChartBook S}
    {K : PackOn B N} (M : Vat F K) {c d : ℝ} {X Y : N}

abbrev ctrl (hd : 0 < d) := (M.full hd).controller (quiet F hd)

def ops (d : ℝ) : (a : Active (M.W.eval d)) × Stored S a :=
  if hd : 0 < d then ⟨_, (M.ctrl hd).stored⟩ else
    let h {X Y} (f g : Mor (M.W.eval d X) (M.W.eval d Y)) : f = g := by
      have z := M.zero (not_lt.mp hd) Y
      exact (z.eq_to _).trans (z.eq_to _).symm
    let a : Active (M.W.eval d) := {
      wr _ _ := 0
      wr_seq _ _ _ := h ..
      wr_add _ _ _ := h ..
      wr_passive _ _ := h ..
      wr_natural _ _ := h ..
      wr_unit _ := h ..
      wr_assoc _ _ _ := h ..
    }
    ⟨a,{
      move _ _ _ f := f
      move_one _ := rfl
      move_mul _ _ _ _ _ := rfl
      move_passive _ _ _ _ := rfl
      move_seq _ _ _ _ _ _ := rfl
      move_add _ _ _ _ _ := rfl
      move_wr _ _ _ _ _ := rfl
      exists_tiny' _ := ⟨⊥, S.tiny_bot, fun _ => rfl⟩
      commute_move _ _ _ _ _ _ _ := h ..
      inner' _ _ _ := ⟨.refl _, fun _ => rfl, fun _ => h ..⟩
    }⟩

theorem ops_eq (hd : 0 < d) :
    M.ops d = ⟨_, (M.ctrl hd).stored⟩ := dite_eq_left hd

variable (hd : 0 < d)
include hd

lemma opened (p : Sb (M.W.eval d X)) :
    ∃ i q, M.close hd i q = p :=
  M.full hd p

lemma cyl_close (i) (p : Sb (win d (F (K.bat i ⊗ₒ X)))) (Y : N) :
    (M.tap hd).cyl Y (M.close hd i p) = M.close hd i
      (((win d).map (F.map (tAssoc ..).hom)).push ((port F hd).cyl Y p)) :=
  ((M.amp hd).close_cyl12 i Y p).symm

lemma move_close {m i j} (h : B.Sends m i j) (p : Sb (win d (F (K.bat i ⊗ₒ X)))) :
    ((M.ctrl hd).run m).wireSb (M.close hd i p) =
      M.close hd j (((win d).map (F.map ((K.ren h).hom ▷ₐ X))).push p) :=
  ((M.full hd).controller_dances (quiet F hd)).equiv h p

lemma down_cyl (hc : 0 < c) (le : c ≤ d) (p : Sb (M.W.eval d X)) (Y : N) :
    (M.W.down le _).push ((M.tap hd).cyl Y p) =
      (M.tap hc).cyl Y ((M.W.down le _).push p) := by
  obtain ⟨i, q, rfl⟩ := M.opened hd p
  rw [M.cyl_close, ← M.close_push hc, ← M.close_push hc, M.cyl_close, cyl_push F hd,
    ← Mor.seq_push, ← Mor.seq_push, down_nat]

lemma down_move (hc : 0 < c) (le : c ≤ d) (p : Sb (M.W.eval d X)) (m : S.Move) :
    (M.W.down le _).push (((M.ctrl hd).run m).wireSb p) =
      ((M.ctrl hc).run m).wireSb ((M.W.down le _).push p) := by
  obtain ⟨i, q, rfl⟩ := M.opened hd p
  obtain ⟨j, h⟩ := B.exists_sends m i
  rw [M.move_close hd h, ← M.close_push hc, ← M.close_push hc, M.move_close hc h,
    ← Mor.seq_push, ← Mor.seq_push, down_nat]

omit hd

private lemma graph_down (le : c ≤ d) (f : M.W.Mat X Y) :
    (M.W.down le _).push ((M.W.eval d).graphSb (M.W.coeff f d)) ≤
      (M.W.eval c).graphSb (M.W.coeff f c) := by
  let a : AT (M.W.eval d) (M.W.eval c) := ⟨_, fun g => M.W.down_nat le g⟩
  exact (a.graphSb_inc ..).mpr (M.W.coeff_down f le).symm

lemma wr_ok (f : M.W.Mat X Y) (Z : N) :
    M.W.Compatible fun d => (M.ops d).1.wr (M.W.coeff f d) Z := by
  intro d c le
  rcases le_or_gt c 0 with hc|hc
  · have h := M.zero hc (Y ⊗ₒ Z)
    exact (h.eq_to _).trans (h.eq_to _).symm
  let hd := hc.trans_le le
  dsimp only
  rw [M.ops_eq hc,M.ops_eq hd]
  let a : AT ((tRight Z).seq (M.W.eval d)) ((tRight Z).seq (M.W.eval c)) :=
    ⟨fun _ => M.W.down le _, fun g => M.W.down_nat le _⟩
  refine ((a.graphSb_inc ((M.tap hd).ten.active.wr (M.W.coeff f d) Z)
      ((M.tap hc).ten.active.wr (M.W.coeff f c) Z)).mp ?_).symm
  rw [← TensorPP.cyl_graph, ← TensorPP.cyl_graph]
  apply le_of_eq_of_le (M.down_cyl hd hc le _ Z)
  exact (M.tap hc).ten.cyl_mono _ (M.graph_down le f)

lemma move_ok (m : S.Move) (f : M.W.Mat X Y) :
    M.W.Compatible fun d => (M.ops d).2.move m (M.W.coeff f d) := by
  intro d c le
  rcases le_or_gt c 0 with hc|hc
  · have h := M.zero hc Y
    exact (h.eq_to _).trans (h.eq_to _).symm
  let hd := hc.trans_le le
  dsimp only
  rw [M.ops_eq hc,M.ops_eq hd]
  let a : AT (M.W.eval d) (M.W.eval c) := ⟨_, fun g => M.W.down_nat le g⟩
  refine ((a.graphSb_inc (((M.ctrl hd).run m).mapWire (M.W.coeff f d))
    (((M.ctrl hc).run m).mapWire (M.W.coeff f c))).mp ?_).symm
  rw [← RawPP.Hom.wireSb_graph, ← RawPP.Hom.wireSb_graph]
  apply le_of_eq_of_le (M.down_move hd hc le _ m)
  exact ((M.ctrl hc).run m).wireSb_mono (M.graph_down le f)

def ticks : M.W.Ticks S where
  activeAt d := (M.ops d).1
  storedAt d := (M.ops d).2
  rank_unit := rank_unit F
  rank_tensor := (isRank F).tensor
  rk_wr {d X Y} f Z := by
    rcases le_or_gt d 0 with hd|hd
    · rw [(M.zero hd _).eq_to ((M.ops d).1.wr f Z), (M.zero hd _).eq_to f,
        Length.rk_zero, Length.rk_zero, zero_mul]
    · rw [M.ops_eq hd]
      exact ((M.tap hd).rk_wr f Z).trans (congrArg _ (M.weight hd Z))
  wr_ok := M.wr_ok
  move_ok m _ _ := M.move_ok m

end
end OAI.NumberTheory.Langlands.Low.Vat
