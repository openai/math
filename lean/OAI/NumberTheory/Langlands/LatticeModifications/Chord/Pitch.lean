module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chord.Readout
public import OAI.NumberTheory.Langlands.DG.StableDiag
import OAI.NumberTheory.Langlands.DG.Control
import OAI.NumberTheory.Langlands.DG.SeqTri
import OAI.NumberTheory.Langlands.DG.Exact
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Negative degrees for quivers and sealing
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chord
set_option backward.isDefEq.lazyProjDelta false

open CategoryTheory DG

variable {D : DGCat.{0}} [Stable D]

omit [Stable D] in
private lemma toThin {X Y Z : D.Obj} (h : Subsingleton (X ⟶ Y)) (e : Z ≅ Y) :
    Subsingleton (X ⟶ Z) :=
  ⟨fun _ _ => (cancel_mono e.hom).mp (h.elim ..)⟩

lemma neg_sketch {G : Graph} {x y : Diag G.shape D}
    (h : ∀ a b, D.NoNeg (x.ob a) (y.ob b)) : (G.shape ⤇ D).NoNeg x y := by
  let T := (G.shape ⤇ D).triCat
  rw [DGCat.noNeg_shift]
  intro n hn
  let z : Diag G.shape D := T.shift y n
  let s (b) : z.ob b ≅ D.triCat.shift (y.ob b) n :=
    ((vert D (K := G.shape) b).exact.shift y n).some
  have k (a b) : D.NoNeg (x.ob a) (z.ob b) := by
    rw [DGCat.noNeg_shift]
    intro m hm
    exact toThin (D.noNeg_shift.mp (h a b) (n+m) (by omega))
      ((TriCat.shift_iso (s b) m).some ≪≫ (D.triCat.shift_add (y.ob b) n m).some.symm)
  change Subsingleton (x ⟶ z)
  refine ⟨fun f g => (double_sketch k).1 (Graph.Rep.hom_ext fun a => ?_)⟩
  exact (toThin (D.noNeg_shift.mp (h a a) n hn) (s a)).elim ..

private lemma stableShift {T : TriCat} {P : T → Prop} (h : T.Stable P) {x} (p : P x) (n) :
    P (T.shift x n) :=
  TriCat.shift_ind (by rwa [T.shift_zero]) (fun i => (h.susp (T.susp_shift x i)).symm) n

private lemma lowShift {T : TriCat.{0}} {P : Cuts T} {c x} (low : P.Low c x) (n : ℤ)
    (hn : n ≤ 0) : P.Low c (T.shift x n) := by
  induction n using Int.induction_on with
  | zero => rwa [T.shift_zero]
  | succ => omega
  | pred i ih => exact P.low_shift (T.susp_shift' x _) (ih (by omega)) (by linarith)

variable {B : SealBase} {s : Seal B} {m : Seal.Mode} {F H : Enh s.S D}

private lemma echoShift (h : s.Echo m H) (n : ℤ) :
    s.Echo m ((s.S ⇉ D).triCat.shift H n) where
  up a i x u v :=
    stableShift (seq.stable_isNull.comap (x.pre _).exact) (x := H) (h.up a i x u v) n
  down a i x u v :=
    stableShift (twr.stable_isNull.comap (x.pre _).exact) (x := H) (h.down a i x u v) n

private lemma orthShift (o : s.Orth F H) {n : ℤ} (hn : n ≤ 0) :
    s.Orth F ((s.S ⇉ D).triCat.shift H n) := by
  intro i p x y high low f
  let e := ((vert D (K := s.S.bar) y).exact.shift H n).some ≪≫
    (H.exact.shift y n).some.symm
  exact (cancel_mono e.hom).mp ((o i high (lowShift low n hn) _).trans (Limits.zero_comp ..).symm)

lemma neg_seal (spec : s.Spec m) (e : s.Echo m F) (f : s.Echo m H) (o : s.Orth F H)
    (h : (B.K ⤇ D).NoNeg (F.comp s.gen) (H.comp s.gen)) :
    (s.S ⇉ D).NoNeg F H := by
  rw [DGCat.noNeg_shift]
  intro n hn
  rw [DGCat.noNeg_shift] at h
  exact ⟨fun a b => (spec.bijective e (echoShift f n) (orthShift o hn.le)).1
    ((toThin (h n hn) (((s.gen.pre D).exact.shift H n).some)).elim ..)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chord
