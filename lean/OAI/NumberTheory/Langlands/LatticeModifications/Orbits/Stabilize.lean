module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Precision
public import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsMotion
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Lifts
import OAI.NumberTheory.Langlands.LatticeModifications.FullRational
import OAI.NumberTheory.Langlands.LatticeModifications.JetFil
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsBase

/-! # Stabilizer equation and finite image at low level -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace Orbits
open uAtlas Gauge

variable [Finite E] [PerfectRing A p]
    (hu : Room w l u) (pos : 0 < u) {x : std p k σ w l A}
    {b : Gauge n E (Laurent p A)}

private lemma of_trunc (g : Gauge n E (WittVector p A)) :
    (jetPerf.arrow _ _ _ _ pos).app (jetPerf.trunc u g) =
      isoJet.ofGauge u (latSpace.std p n E A) (ghostGauge.rat (laurent g)) := by
  rw [jetPerf.arrow_trunc, ← inGhost_laurent, ← isoJet.ofGauge_pt, Lats.pt_std]; rfl

lemma Represents.act (h : Represents x b) (g : Gauge n E (WittVector p A)) :
    Represents ((actStd _ _ _ _ hu pos).act (jetPerf.trunc u g) x)
      (F σ (laurent g) * b * (laurent g)⁻¹) := by
  have hc : x.val.1.clutch = isoJet.ofGauge l (latSpace.std p n E A) (ghostGauge.rat b) := by
    rw [h, ← isoJet.ofGauge_pt, Lats.pt_std]; rfl
  rw [Represents, val_actStd, clutch_move_ofGauge _ _ _ (of_trunc pos g) hc,
    jetPerf.tgt_arrow, ← isoJet.ofGauge_pt, Lats.pt_std]
  congr 1
  change _ = ghostGauge.rat _
  rw [map_mul, map_mul, map_inv, ghostGauge.rat_F]

lemma path_act (x : std p k σ w l A) (g : Gauge n E (WittVector p A)) :
    ((actStd _ _ _ _ hu pos).act (jetPerf.trunc u g) x).val.1.path =
      (chain.ghostAc ..).act
        (ghostGauge.pt (inGhost (F σ (laurent g)))) x.val.1.path := by
  rw [val_actStd, path_move_ofGauge _ _ _ (of_trunc pos g)]
  exact congrArg (fun a => (chain.ghostAc ..).act a x.val.1.path) (ghostGauge.rat_F ..).symm

omit [PerfectRing A p] in
lemma path_act_trivial (x : std p k σ w l A) {m : ℕ∞} (hm : 0 < m)
    (h : Room w 0 m) (le : m ≤ u) (g : jetPerf p k n E u A)
    (hg : (jetPerf.lower le).app g = 1) :
    ((actStd _ _ _ _ hu pos).act g x).val.1.path = x.val.1.path := by
  have e := lowerStd_act hu pos h bot_le le hm g x
  rw [hg, Gr.Ac.one_act] at e
  exact congrArg (fun y => y.val.1.path) e
section
variable {l : ℕ} (hu : Room w l u) (pos : 0 < u) {x : std p k σ w l A}

omit [PerfectRing k p] [Finite E] in
private lemma near_lang (σ : E ≃ E) (b : Gauge n E (Laurent p A)) (a : Gauge n E (Laurent p A))
    (ha : a.Bounded 0) (l : ℕ) :
    (b⁻¹ * (F σ a * b * a⁻¹)).Near l ↔ (L σ b⁻¹ (matrix a)).Fil l := by
  have ha₁ : (matrix a).Fil 0 := by simpa using ha.1
  have ha₂ : (matrix a⁻¹).Fil 0 := by simpa using ha.2
  change _ ↔ (matrix a - T σ b⁻¹ b⁻¹ (matrix a)).Fil _
  rw [T_matrix, inv_inv, ← mul_assoc, ← mul_assoc]
  generalize b⁻¹ * F σ a * b = v
  constructor
  · intro h
    have hv := (show (matrix (v*a⁻¹) - 1).Fil l from h).mul ha₁
    rw [sub_mul, one_mul, ← map_mul, inv_mul_cancel_right, add_zero] at hv
    exact hv.symm
  · intro h
    have hv := h.symm.mul ha₂
    rw [sub_mul, ← map_mul, matrix_mul_matrix_inv, add_zero] at hv
    exact hv

lemma Represents.stabilize (h : Represents x b) (hl : 0 < l)
    (g : Gauge n E (WittVector p A)) :
    let y := (actStd _ _ _ _ hu pos).act (jetPerf.trunc u g) x
    y = x ↔ y.val.1.path = x.val.1.path ∧ (L σ b⁻¹ (matrix (laurent g))).Fil l := by
  intro y
  have hy := h.act hu pos g
  change Represents y _ at hy
  rw [← near_lang _ _ _ (bounded_laurent _), ← h.iff hl]
  constructor
  · intro e
    exact ⟨congrArg (fun z => z.val.1.path) e, by rwa [e] at hy⟩
  · rintro ⟨hp,hr⟩
    exact std_ext (returnLeg.ext ((std_base y).trans (std_base x).symm)
      hp (Eq.trans hy (Eq.symm hr)))

end
end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications

namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG Space _root_.OAI.NumberTheory.Langlands.Witt uAtlas Gauge

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {u : ℕ∞}
    {A B : CommAlgCat.{0} k}

variable {D l : ℕ} (s : Safe p σ w D) (hu : Room w l u) (pos : 0 < u)
    {x : std p k σ w l (CommAlgCat.of k k)}
    {b : Gauge n E (Laurent p k)}

include s

lemma Safe.finite_stabilizer_image (hl : 0 < l) {m : ℕ} (le : (m : ℕ∞) ≤ u)
    (hm : m + 6*D ≤ l) (x : std p k σ w l (CommAlgCat.of k k)) :
    ((jetPerf.lower le).app '' {g | (actStd _ _ _ _ hu pos).act g x = x}).Finite := by
  obtain ⟨b,h⟩ := exists_represents (by exact_mod_cast hl) x
  obtain ⟨S,hS,c⟩ := (h.estimates s).finite_cover 0 m
  let I : MatFamily n E (Laurent p k) → Set (jetPerf p k n E m (CommAlgCat.of k k)) :=
    fun Y => jetPerf.trunc m '' {g | (matrix (laurent g) - Y).Fil m}
  refine Set.Finite.subset (s := ⋃ Y ∈ S, I Y) ?_ ?_
  · refine hS.biUnion fun Y _ => Set.Subsingleton.finite ?_
    rintro _ ⟨g,hg,rfl⟩ _ ⟨g',hg',rfl⟩
    apply jetPerf.raw.injective
    rw [jetPerf.raw_trunc, jetPerf.raw_trunc, Gauge.trunc_eq_iff]
    exact MatFamily.Fil.trans hg (MatFamily.Fil.symm hg')
  · rintro _ ⟨g,hg,rfl⟩
    obtain ⟨g,rfl⟩ := jetPerf.trunc_surj pos g
    have f := ((h.stabilize hu pos hl g).mp hg).2
    obtain ⟨Y,hy,hf⟩ := c (matrix (laurent g)) (MatFamily.fil_laurent (matrix g)) (f.weaken (by exact_mod_cast hm))
    rw [jetPerf.lower_trunc]
    exact Set.mem_biUnion hy ⟨g,hf,rfl⟩

lemma Represents.invariant (h : Represents x b) (hl : 4*D < l)
    (a : jetPerf p k n E u (CommAlgCat.of k k))
    {b' : Gauge n E (Laurent p k)}
    (h' : Represents ((actStd _ _ _ _ hu pos).act a x) b') {q : Slopes n E}
    (hq : HasSlopes σ b⁻¹ q) : HasSlopes σ b'⁻¹ q := by
  obtain ⟨g,rfl⟩ := jetPerf.trunc_surj pos a
  refine (h.act hu pos g).precision s hl h' (hq.conjugate (H := laurent g) ?_)
  simp [mul_assoc]

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits
