module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.LiftAmp
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.PackOn.Install
import OAI.NumberTheory.Langlands.RankPP.Transport
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-! # Replica descent in a full amplifier -/

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys.Amplifier

open scoped Ac

variable {N : Ac} [Tensor N] {P Q : WireSys N} {S : Store} {B : ChartBook S}
    {K : PackOn B N} (A : P.Amplifier K Q) {X Y Z : N} {i j k : B.Chart}

private theorem install₂ (h : B.Split i j k)
    (a : IsoA Y (K.bat i)) (b : IsoA Z (K.bat j))
    (p : P.pred (X ⊗ₒ Y)) (q : P.pred (X ⊗ₒ Z)) :
    ∃ e : IsoA (X ⊗ₒ Y ⊗ₒ Z) (K.bat k ⊗ₒ X),
      K.install P h.symm (P.map (a.hom ▷ₐ X) (P.map (tBraid X Y).hom p)) =
        P.map e.hom (P.ten.cyl12 _ p) ∧
      K.install P h (P.map (b.hom ▷ₐ X) (P.map (tBraid X Z).hom q)) =
        P.map e.hom (P.ten.cyl13 _ q) := by
  let e := (tBraid X (Y ⊗ₒ Z)).trans
    ((tRight X).iso ((a.tensor b).trans (K.join h)))
  have E : e.hom = (tBraid ..).hom ≫ₐ
      (a.hom ⊗ₐ b.hom ≫ₐ (K.join h).hom) ▷ₐ X := rfl
  refine ⟨e, ?_, ?_⟩
  · rw [PackOn.install, TensorPP.lcyl, P.ten.cyl_map, P.ten.cyl_map,
      ← P.ten.cyl_iso b p]
    simp only [TensorPP.cyl12, ← P.toPP.map_seq, PackOn.prepend_hom, E]
    rw [← K.join_braid h]
    congr 1
    strings
  · rw [PackOn.install, TensorPP.lcyl, P.ten.cyl_map, P.ten.cyl_map,
      ← P.ten.cyl_iso a q]
    simp only [TensorPP.cyl13, TensorPP.cyl12, ← P.toPP.map_seq, PackOn.prepend_hom, E]
    congr 1
    strings

public theorem dist_close (i) (p q : P.pred (K.bat i ⊗ₒ X)) :
    dist (A.close i p) (A.close i q) = dist p q :=
  (A.hide i).dist_app p q

public theorem replica (d : Disjoint (B.loc i) (B.loc j))
    (a : IsoA Y (K.bat i)) (b : IsoA Z (K.bat j))
    (p : P.pred (X ⊗ₒ Y)) (q : P.pred (X ⊗ₒ Z)) :
    dist (A.close i (P.map (a.hom ▷ₐ X) (P.map (tBraid X Y).hom p)))
         (A.close j (P.map (b.hom ▷ₐ X) (P.map (tBraid X Z).hom q))) =
      P.replicaDist p q := by
  obtain ⟨k, h⟩ := B.exists_split d
  obtain ⟨e, ea, eb⟩ := install₂ h a b p q
  rw [← A.close_install h.symm, ← A.close_install h, ea, eb, A.dist_close, P.dist_map_hom]
  rfl

variable {A}

public theorem Dances.descend [P.Attained] {V : ∀ X, Storage S (Q.pred X)}
    (d : A.Dances (.id S) V) (full : A.Full)
    {m n} (h : Disjoint (S.act m ⊤) (S.act n ⊤)) (q : Q.pred X) :
    ∃ p : P.pred X, dist q (A.base p) ≤ dist ((V X).move m q) ((V X).move n q) := by
  obtain ⟨i, p, rfl⟩ := full q
  obtain ⟨j, hj⟩ := B.exists_sends m i
  obtain ⟨k, hk⟩ := B.exists_sends n i
  have dis : Disjoint (B.loc j) (B.loc k) := by
    rw [← hj, ← hk]
    exact h.mono (S.act_mono m le_top) (S.act_mono n le_top)
  have e (m) (j) (g : B.Sends m i j) :
      (V X).move m (A.close i p) = A.close j (P.map ((K.ren g).hom ▷ₐ X) p) :=
    d.equiv g p
  let w := tBraid X (K.bat i)
  let r := P.map w.inv p
  obtain ⟨x, h⟩ := P.descend (by rw [A.small i]; exact zero_lt_one) r
  rw [A.small i, mul_one] at h
  refine ⟨x, ?_⟩
  have E : P.map (tBraid ..).hom r = p := P.map_hom_inv w p
  rw [dist_comm _ (A.base x), ← A.close_lcyl i, A.dist_close,
    e m j hj, e n k hk, ← E, A.replica dis, TensorPP.lcyl, P.dist_map_hom]
  exact h

end OAI.NumberTheory.Langlands.WireSys.Amplifier
