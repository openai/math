module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spin
public import OAI.NumberTheory.Langlands.LatticeModifications.KeyAct

/-!
# Alignment after rotation and change of gauge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.uBranch

open Set _root_.CategoryTheory AG Space SlotLevel isoJet

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E}

lemma turn_spin
    {u v : List (Step n E)}
    {L : SlotLevel (v.map (Step.map σ) ++ u)} {H : SlotLevel (u++v)}
    (ea : v.length + L.a ≤ H.a)
    (et : (L.t : ℕ∞) ≤ H.t) (el : uAtlas.Room v L.l H.l)
    (es : uAtlas.Room v L.s H.s)
    {A : CommAlgCat.{0} k} (e : (L.world p k σ).arr A)
    {x : H.page p k σ A} {y : L.page p k σ A}
    (src : (L.world p k σ).src.app e =
      (uAtlas.rotate p k σ u v el).app ((atlas ..).app x))
    (tgt : (L.world p k σ).tgt.app e = (atlas ..).app y)
    (rot : (marked.rotate p k σ u v).app ((result ..).app x) = (result ..).app y)
    {i j} (ki : (key ..).app x = keyOf H.t i) (kj : (key ..).app y = keyOf L.t j)
    {M} (he : e.val.1 = ofGauge L.s M (j⁻¹ * i)) (z h) :
    stemPage.app ((L.ribbon p k σ).act e z h) = y ↔
      (turnTransfer p k σ L H ea et el es).Aligned (stemPage.app z) x := by
  let r := turnTransfer p k σ L H ea et el es
  have back : r.back.app ((result ..).app y) = (result ..).app x := by
    rw [← rot]
    exact congrArg (·.app ((result ..).app x)) (IsIso.hom_inv_id (marked.rotate p k σ u v))
  have kr : r.keyFn x = keyOf L.t i := by
    change (isoJet.lower et).app ((key ..).app x) = _
    rw [ki]
    exact lower_ofGauge ..
  have q := key_iff L.range L.room e he z h
  constructor
  · rintro rfl
    exact ⟨h.symm.trans src, back, (q.mp kj).trans kr.symm⟩
  · rintro ⟨-,resultEq,keyEq⟩
    exact uBranch.ext (((L.ribbon ..).app_act e z h).trans tgt)
      ((Space.mono_iff_injective _).mp r.mono A (resultEq.trans back.symm))
      ((q.mpr (keyEq.trans kr)).trans kj.symm)

end OAI.NumberTheory.Langlands.LatticeModifications.uBranch
