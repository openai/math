module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Permit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Crewed.Soil

/-!
# Rescaling and transfer criterion
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG Space Crewed

variable {R : Roster} {S : Shape R} {O P : Layer S}

namespace Crewed

section
variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {t : Parameter G} (A : ValEnv k) (x : X A.R) (hx : t.val x ≠ 0)
  {c : ℝ} (hc : 0 < c)

def spin : ValEnv k :=
  { A with val := fun x => c * A.val x
           val_mul := fun hx hy => by rw [A.val_mul hx hy, mul_add]
           mem := fun hx => by rw [mul_nonneg_iff_of_pos_left hc, A.mem hx] }

lemma eval_spin (d) :
    VDivR.eval (spin A hc) x hx d = c * VDivR.eval A x hx d := by
  induction d using RealCoeff.inductionOn with
  | add a b i j => rw [map_add,map_add,i,j,mul_add]
  | smul r a i => rw [map_smul,map_smul,i,smul_eq_mul,smul_eq_mul,mul_left_comm]
  | of' a =>
    erw [VDivR.eval_of,VDivR.eval_of]
    induction a using Quotient.inductionOn with
    | _ L => rfl

lemma turning (hc : 0 < c) (e : c * VDivR.eval A x hx (VDivR.scalar t) = 1) :
    ∃ a : t.Touch, ∀ d, a.eval d = c * VDivR.eval A x hx d := by
  refine ⟨⟨spin A hc, x, hx, ?_⟩, eval_spin A x hx hc⟩
  rw [VDivR.eval_scalar] at e
  exact e

lemma extend_touch (a : t.Touch) (B : ValEnv k) (g : a.A.Ext B) :
    ∃ (z : X B.R) (hz : t.val z ≠ 0), ∀ d, a.eval d = VDivR.eval B z hz d := by
  have hz : t.val (X.map g.r a.x) ≠ 0 := by
    rw [← t.map, Ne, ← B.ι_eq_zero, g.comm]
    exact (map_ne_zero g.j.hom).mpr (a.A.ι_eq_zero.not.mpr a.hx)
  exact ⟨_, hz, fun d => (VHeight.regular_ofDivR d).ext g _ a.hx hz⟩

end

section

variable {M : Farm O} {N : Farm P} (f : N.Map M)
  {r s : ℝ} (eqn : r = (f.layer.e : ℕ) * s)

include eqn

lemma down (y : N.param.Touch) : ∃ x, f.transplant.Match r s x y := by
  have p : (0:ℝ) < (f.layer.e : ℕ) := Nat.cast_pos.mpr f.layer.e.pos
  have e (d) : VDivR.eval y.A _ (f.away.ne y.A y.hx) d = y.eval (f.transplant.fee d) :=
    (VDivR.eval_pull ..).symm
  obtain ⟨x,hx⟩ := turning y.A _ (f.away.ne y.A y.hx) (inv_pos.mpr p)
    (by rw [e,f.fee_scalar,map_nsmul,y.eval_scalar,nsmul_eq_mul,mul_one,inv_mul_cancel₀ p.ne'])
  refine ⟨x, fun d => ?_⟩
  rw [hx,e,eqn,mul_comm _ s,mul_assoc,← mul_assoc (↑(f.layer.e : ℕ) : ℝ),
    mul_inv_cancel₀ p.ne',one_mul]

lemma up
    (ext : ∀ A : ValEnv R.k, ∃ B, Nonempty (A.Ext B) ∧ IsAlgClosed B.K)
    (l : f.LiftsVal) (x : M.param.Touch) : ∃ y, f.transplant.Match r s x y := by
  obtain ⟨A,⟨g⟩,ha⟩ := ext x.A
  obtain ⟨z,hz,h⟩ := extend_touch x A g
  obtain ⟨w,rfl⟩ := l A ha z hz
  have hw : N.param.val w ≠ 0 := fun e =>
    hz (by rw [f.param_eq,e,zero_pow f.layer.e.pos.ne'])
  have e (d) : x.eval d = VDivR.eval A w hw (f.transplant.fee d) :=
    (h d).trans (VDivR.eval_pull ..).symm
  have p : (0:ℝ) < (f.layer.e : ℕ) := Nat.cast_pos.mpr f.layer.e.pos
  obtain ⟨y,hy⟩ := turning A w hw p
    (by simpa only [x.eval_scalar,f.fee_scalar,map_nsmul,nsmul_eq_mul]
        using (e (VDivR.scalar _)).symm)
  refine ⟨y, fun d => ?_⟩
  rw [hy,e,eqn,mul_comm _ s,mul_assoc]

end

lemma provePermitAPI [ChartedAPI R.k] [AmpleAPI] [GD.TileAPI R.k] [ClimateAPI S]
    (ext : ∀ A : ValEnv R.k, ∃ B, Nonempty (A.Ext B) ∧ IsAlgClosed B.K) :
    PermitAPI S where
  cultivate m _ _ v _ _ _ hx air t i _ a := cultivate m v hx air t i a
  transfer {O P M N f} l m n w hw _ _ e :=
    { toOK := f.ok n.good.toRegular m.good.toRegular
      ratio := ⟨(f.layer.e : ℕ), by rw [Rat.cast_natCast,e],
        by rw [f.fee_scalar,Nat.cast_smul_eq_nsmul]⟩
      down := down f e
      up := up f e ext l
      relative := f.transplant.relative_of_charged n.rows.some hw }

end Crewed
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
