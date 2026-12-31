module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.GhostGauge
public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.RelPicGauge
import OAI.NumberTheory.Langlands.LatticeModifications.MarkedFil

/-! # Pass fee: pull, inversion and additivity -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt
open scoped TensorProduct

variable {k : Type} [CommRing k] {p : ℕ} [Fact p.Prime] [ZeroCast k p]
  {X Y : Space k} {G : GD X} {H : GD Y} {f : Y ⟶ X}
  {n : ℕ} {E : Type} {σ : Equiv.Perm E} {D : ℕ}

namespace Pass

variable {a b c : Socket p G n E} {v : Pass a b} {w : Pass b c} {i j : ℕ}

@[expose] noncomputable def reGauge (v : Pass a b) (e : E) :
    (b.system e).ReGauge (a.system e) where
  mat x := Gauge.im e (v.T x)
  map _ _ := by rw [Gauge.map_im, v.map]
  comm g := by
    dsimp only [Socket.system]
    rw [← map_mul, ← map_mul, v.act]

lemma Narrow.near (hv : v.Narrow i) (e : E) :
    (v.rel e).Near (a.std e) := by
  refine ⟨i, fun A _ x => ?_⟩
  have h := (Lats.within_ghost_iff _ _).mpr (hv x)
  exact ⟨h.1 e, h.2 e⟩

lemma rel_of_integral (v : Pass a b) (e : E)
    (h : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A),
      ∃ g : MatUnit n (WittVector p A), MatUnit.map Laurent.of g = v.T x e) :
    v.rel e = a.std e := by
  apply GhostSystem.Lat.ext
  intro A _ x
  obtain ⟨g, hg⟩ := h x
  have ht := Gauge.Bounded.gauge_im (Gauge.bounded_laurent (fun _ : E => g)) e
  show Lat.gauge (MatUnit.map (algebraMap _ _) (v.T x e)) (Lat.std ..) = _
  rw [← hg]
  exact ht


lemma rel_comp (v : Pass a b) (w : Pass b c) (e : E) :
    (v.comp w).rel e = (w.rel e).gauge (v.reGauge e) := by
  apply GhostSystem.Lat.ext
  intro A _ x
  show Lat.gauge (MatUnit.map _ (v.T x e * w.T x e)) (Lat.std ..) = _
  rw [map_mul, Lat.gauge_mul]
  rfl

lemma comp_symm (v : Pass a b) :
    v.comp v.symm = refl a :=
  ext fun _ => mul_inv_cancel _

lemma post_cast {a' b' : Socket p G n E} (v : Pass a b)
    (ha : a = a') (hb : b = b') (e : E) :
    (v.cast ha hb).post e = v.post e := by subst a' b'; rfl

lemma fee_cast [Fintype E] {a' b' : Socket p G n E} (v : Pass a b)
    (ha : a = a') (hb : b = b') :
    (v.cast ha hb).fee = v.fee := by subst a' b'; rfl

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]

lemma Narrow.post_pull [PerfectLocal p Y] [PerfectLocal p H.arr]
    (hv : v.Narrow i) (u : H.Map G f) (e : E) :
    (v.pull u).post e = EPic.pullQ u (v.post e) :=
  ((hv.near e).pull_relPic u).symm

lemma Narrow.post_zero (hv : v.Narrow 0) (e : E) :
    v.post e = 0 := by
  rw [post, v.rel_eq hv, GhostSystem.Lat.relPic_self]

lemma Narrow.post_comp (hv : v.Narrow i) (hw : w.Narrow j) (e : E) :
    (v.comp w).post e = v.post e + w.post e := by
  rw [post, rel_comp, add_comm, post, post, ← (hw.near e).relPic_gauge (v.reGauge e)]
  exact (((hw.near e).gauge (v.reGauge e)).relPic_add (hv.near e)).symm

lemma Narrow.post_symm (hv : v.Narrow i) (e : E) :
    v.symm.post e = -v.post e := by
  have h := hv.post_comp hv.symm e
  rw [comp_symm, narrow_refl.post_zero] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm ..).trans h.symm)

variable [Fintype E]

lemma Narrow.fee_pull [PerfectLocal p Y] [PerfectLocal p H.arr]
    (hv : v.Narrow i) (u : H.Map G f) :
    (v.pull u).fee = EPic.pullQ u v.fee := by simp only [fee, map_sum, hv.post_pull]

lemma Narrow.fee_zero (hv : v.Narrow 0) : v.fee = 0 := by simp [fee, hv.post_zero]

lemma fee_refl (a : Socket p G n E) : (refl a).fee = 0 :=
  narrow_refl.fee_zero

lemma Narrow.fee_comp (hv : v.Narrow i) (hw : w.Narrow j) :
    (v.comp w).fee = v.fee + w.fee := by simp only [fee, hv.post_comp hw, Finset.sum_add_distrib]

lemma Narrow.fee_symm (hv : v.Narrow i) : v.symm.fee = -v.fee := by simp [fee, hv.post_symm]

end Pass
end OAI.NumberTheory.Langlands.LatticeModifications.Cable
