module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk
public import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Bill
import OAI.NumberTheory.Langlands.LatticeModifications.Cable.Pass.BillBasic
import OAI.NumberTheory.Langlands.LatticeModifications.GhostSystem.Lat.Stripe

/-!
# Gain fee

In the new socket, the old lattice has shrunk one coordinate. The
quotient read thereon carries exactly the specified residue character.
This gives soundness for the clerk's certificates used in `Wall.Shape.Shop`.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cable

open CategoryTheory AG _root_.OAI.NumberTheory.Langlands.Witt GhostSystem.Lat Matrix
open scoped TensorProduct

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
  {X : Space k} {G : GD X} {n : ℕ} {E : Type} {a : Socket p G n E}

private lemma price_rule
    [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]
    {s : GhostSystem p G n} {L M : s.Lat} {c : ELine G}
    (f : L.Rule c.sheaf)
    (hf : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A),
      Function.Surjective (f.app x))
    (hle : M ≤ L)
    (hk : ∀ (A : CommAlgCat.{0} k) [PerfectRing A p] (x : X A) (v : (L.atPt x).sub),
      v.val ∈ (M.atPt x).sub ↔ f.app x v = 0) :
    L.relPic M = 1 ⊗ₜ[ℤ] c.cls := by
  obtain ⟨N, hd, hn⟩ := f.exists_door hf c.isLine
  have e : M = N := by
    apply le_antisymm
    · intro A _ x v hv
      let z : (L.atPt x).sub := ⟨v, hle x hv⟩
      exact (hn A x z).mpr ((hk A x z).mp hv)
    · intro A _ x v hv
      let z : (L.atPt x).sub := ⟨v, hd.le x hv⟩
      exact (hk A x z).mpr ((hn A x z).mp hv)
  subst N
  obtain ⟨u, -⟩ := f.exists_doorIso hf c.isLine M hd (fun _ _ _ _ => (hk ..).mp)
  rw [hd.relPic, EQC.det_congr u _ c.isLine, EQC.det_one]
  rfl

namespace Socket.Gain

variable {e : E} {j : Fin n} (w : Gain a e j)

private lemma rel_raise (e' : E) :
    w.pass.symm.rel e' = w.raise.pass.symm.rel e' := by
  have wn : w.normalize.pass.Narrow 0 := fun _ _ x => Gauge.bounded_laurent _
  have he : w.pass.symm = w.raise.pass.symm.comp w.normalize.pass.symm :=
    Pass.ext fun _ => mul_inv_rev ..
  rw [he]
  change (w.raise.pass.symm.comp w.normalize.pass.symm).rel e' = _
  rw [Pass.rel_comp, Pass.rel_eq _ wn.symm]
  rfl

private lemma other {e' : E} (ne : e' ≠ e) :
    w.pass.symm.rel e' = w.socket.std e' := by
  rw [rel_raise]
  apply Pass.rel_of_integral
  intro A _ x
  refine ⟨1, ?_⟩
  rw [map_one]
  show 1 = (Gauge.bias p A (Gauge.bump e j))⁻¹ e'
  rw [Gauge.inv_bias]
  refine Units.ext ?_
  show 1 = diagonal _
  simp [Gauge.bump, ne]

private lemma std : Standard (w.socket.std e) := fun _ _ _ => rfl

private lemma stripe : Stripe (· = j) (w.socket.std e) (w.pass.symm.rel e) := by
  rw [rel_raise]
  intro A _ x
  refine ⟨Gauge.im e ((Gauge.bias p A (Gauge.bump e j))⁻¹), ?_, rfl⟩
  rw [Gauge.inv_bias]
  show Matrix.map (diagonal _) (algebraMap (Laurent p A) (Ghost p A)) = _
  ext i l
  obtain rfl|ne := eq_or_ne i l
  · by_cases h : i = j <;> simp [Gauge.bump, h]
  · simp [ne]

private noncomputable def slot : Rule (w.socket.std e) w.c.eqc where
  app {A} _ x := show _ →ₛₗ[_] A from {
    toFun := fun v => WittVector.constantCoeff (w.std.coord x v j)
    map_add' := fun u v => by rw [map_add]; exact map_add _ _ _
    map_smul' := fun t v => by rw [map_smul]; exact map_mul _ _ _ }
  map {A B} _ _ {x y} φ h v := by
    have hh : WittVector.map φ.hom.toRingHom (w.std.coord x v j) =
        w.std.coord y ((w.socket.std e).base φ h v) j := by
      apply Ghost.witt_injective
      rw [← Ghost.map_witt, w.std.val, w.std.val, base_val]
    exact congrArg WittVector.constantCoeff hh
  act {A} _ {x y g} h v := by
    obtain ⟨u, hu⟩ := Gauge.bounded_zero_iff.mp (w.socket.integral g)
    let M := Gauge.matrix u e
    have hm : M.map (algebraMap (WittVector p A) (Ghost p A)) =
        ((w.socket.system e).mat g).val := by
      change _ = (Gauge.im e (w.socket.wire g)).val
      rw [← hu, Gauge.im_laurent]
      rfl
    have eq : (M *ᵥ w.std.coord x v) j =
        w.std.coord y ((w.socket.std e).changeBasis h v) j := by
      apply Ghost.witt_injective
      rw [RingHom.map_mulVec, w.std.val, changeBasis_val, hm]
      rw [show algebraMap (WittVector p A) (Ghost p A) ∘ w.std.coord x v = v.val
        from funext (w.std.val x v)]
      rfl
    show w.c.fn g * WittVector.constantCoeff (w.std.coord x v j) =
      WittVector.constantCoeff (w.std.coord y ((w.socket.std e).changeBasis h v) j)
    have row i : WittVector.constantCoeff (M j i) = if i = j then w.c.fn g else 0 :=
      w.row g u hu i
    rw [← eq]
    simp only [mulVec, dotProduct, map_sum, map_mul, row]
    simp [ite_mul]

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]

lemma fee [Fintype E] :
    w.pass.fee = 1 ⊗ₜ[ℤ] w.c.line.cls := by
  rw [Pass.fee, Finset.sum_eq_single e _ (by simp)]
  · rw [← neg_neg (w.pass.post e), ← w.narrow.post_symm, Pass.post,
        (w.narrow.symm.near e).relPic_neg]
    refine price_rule w.slot ?_ (w.stripe.le w.std) ?_
    · intro A _ x z
      change A at z
      let a := WittVector.teichmuller p (z : A)
      refine ⟨(w.std.coord x).symm (fun _ => a), ?_⟩
      show WittVector.constantCoeff (w.std.coord x _ j) = (z : A)
      rw [LinearEquiv.apply_symm_apply]
      exact WittVector.teichmuller_coeff_zero p (z : A)
    · intro A _ x v
      rw [w.stripe.member w.std]
      simp only [forall_eq]
      rfl
  · intro e' _ ne
    rw [← neg_neg (w.pass.post e'), ← w.narrow.post_symm, Pass.post,
        w.other ne, GhostSystem.Lat.relPic_self, neg_zero]

end Socket.Gain

namespace Pass.Clerk

variable {b : Socket p G n E} {v : Pass a b} {q : ℚ ⊗[ℤ] EPic G}

lemma narrow (h : v.Clerk q) : ∃ m, v.Narrow m := by
  induction h with
  | integral h => exact ⟨_, h⟩
  | gain w => exact ⟨_, w.narrow⟩
  | comp _ _ ih jh => exact ⟨_, ih.choose_spec.comp jh.choose_spec⟩
  | symm _ ih => exact ⟨_, ih.choose_spec.symm⟩

variable [PerfectRing k p] [PerfectLocal p X] [PerfectLocal p G.arr] [RelPicAPI p k]

lemma sound [Fintype E] (h : v.Clerk q) : v.fee = q := by
  induction h with
  | integral h => exact h.fee_zero
  | gain w => exact w.fee
  | comp i j ih jh => rw [i.narrow.choose_spec.fee_comp j.narrow.choose_spec, ih, jh]
  | symm i ih => rw [i.narrow.choose_spec.fee_symm, ih]

end Pass.Clerk
end OAI.NumberTheory.Langlands.LatticeModifications.Cable
