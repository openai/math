module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Replica
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SageTurn
public import OAI.NumberTheory.Langlands.LatticeModifications.KeyAct

/-!
# Pole rotation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set _root_.CategoryTheory AG Space isoJet

namespace uBranch
variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k]
  [ZeroCast k p] [PerfectRing k p] {n : ℕ} {E : Type} [Finite E]
  {σ : E ≃ E} {u v : List (Step n E)}
  {A : CommAlgCat.{0} k}

lemma full_travel
    (H : uAtlas.Room (v.map (Step.map σ) ++ u) ⊤ ⊤)
    (t : uAtlas.Room v ⊤ ⊤)
    (d : uBranch p k σ (u ++ v) ⊤ ⊤ A)
    (d' : uBranch p k σ (v.map (Step.map σ) ++ u) ⊤ ⊤ A)
    (e : (uAtlas.action p k σ H).gd.arr A)
    (src : (uAtlas.action p k σ H).gd.src.app e =
      (uAtlas.rotate p k σ u v t).app ((atlas ..).app d))
    (tgt : (uAtlas.action p k σ H).gd.tgt.app e = (atlas ..).app d')
    {x y} (hx : (key ..).app d = keyOf ⊤ x) (hy : (key ..).app d' = keyOf ⊤ y)
    {L} (he : e.val.1 = ofGauge ⊤ L (y⁻¹ * x)) :
    (marked.rotate p k σ u v).app ((result ..).app d) = (result ..).app d' := by
  obtain ⟨a,ha⟩ := marked.piece_covers ((result ..).app d)
  let w := v.map (Step.map σ) ++ u
  let d₀ : uBranch p k σ w ⊤ ⊤ A :=
    ⟨turnData t d.val, mem_turnData t MarkRange.top ha d.property⟩
  obtain ⟨b,hb⟩ := marked.piece_covers ((result ..).app d₀)
  let z : piece p k σ w b ⊤ ⊤ A := ⟨(d₀,⟨_,hb⟩),rfl⟩
  have r : MarkRange w b ⊤ ⊤ := MarkRange.top
  let z' := (pieceRel p k σ r H).act e z src
  have kk : stemKey z' = (key ..).app d' :=
    (key_fwd r H e he (z := z) hx src).trans hy.symm
  have : z'.val.1 = d' := by
    apply full_ext
    · exact ((pieceRel p _ σ r H).app_act e z src).trans tgt
    · exact congrArg Inv.inv (congrArg (fullGauge ..).app kk)
  exact congrArg (result ..).app this

end uBranch

namespace Wall

variable {R : Roster} {S T : Shape R} {i : R.I}
  {A : R.Alg} [PerfectRing A R.p] {b : Badge S A}

abbrev Badge.motor (b : Badge S A) (i : R.I) : ghostGauge R.p R.k R.n R.E A :=
  ghostGauge.rat (b.g i)

lemma Badge.motor_ratio (b : Badge S A) (c : Badge T A) (j : R.JAll) (i : R.I) :
    ((j • c).motor i)⁻¹ * (j • b).motor i = ghostGauge.rat ((c.g i)⁻¹ * b.g i) := by
  simp [motor, smul_g, mul_assoc]

omit [PerfectRing A R.p] in
lemma Badge.high (b : Badge S A) : b.low ⊤ = b.data := by
  simp [low, Shape.forget_refl]

namespace Shape.Rotor
open uBranch
variable [SageRotor R] {r : S.Rotor} {c : Badge r.dst A} {u v : List (Step R.n R.E)}

lemma pole_turn (hc : r.Halo c b) (h : (r.wheel i).Ahead u v) (j : R.JAll) :
    (marked.rotate R.p R.k R.σ u v).app ((j • b).stemEnd i h.src) =
      (j • c).stemEnd i h.dst := by
  have er : uAtlas.Room v ⊤ ⊤ := le_top
  obtain ⟨D,k⟩ := (SageRotor.nimble (r.payload_matrix ⊤)).turn h S.fits_max r.dst.fits_max
    (by simp [Shape.throttle]) (by simp [Shape.throttle]) er er
  obtain ⟨L,kl⟩ := k b.data b.high hc
  have hh : uAtlas.Room (v.map (Step.map R.σ) ++ u) ⊤ ⊤ := le_top
  rw [← (j • b).leaf_result i h.src ⊤ ⊤, ← (j • c).leaf_result i h.dst ⊤ ⊤]
  refine full_travel hh er _ _ (D.obj.app b.data) ?_ ?_
    (x := (j • b).motor i) (y := (j • c).motor i)
    ((j • b).leaf_key ..) ((j • c).leaf_key ..) (L := L) ?_
  · rw [Badge.leaf_atlas _ _ _ S.fits_max, Badge.high]
    exact (D.edge b.data).src
  · rw [Badge.leaf_atlas _ _ _ r.dst.fits_max, Badge.high]
    exact (D.edge b.data).tgt.trans (congrArg (r.dst.voyage _ i h.dst).app hc.matrix.symm)
  · rw [Badge.motor_ratio]; exact kl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rotor
