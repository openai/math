module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Lode.Pith
public import OAI.NumberTheory.RankCircuits.XL.Gal.Twist

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Gal.Lode

open North Filter
open scoped Matrix

open Topology

variable {p q : Nat.Primes}

structure Spin (V W : GRep p) (z : QB) : Prop where
  ne : z ≠ 0
  rat : ∃ d : ℚ, z^2 = d
  acts (g : GQ) : (g z = z ∧ W.rho g = V.rho g) ∨ (g z = -z ∧ W.rho g = -V.rho g)

def Spun (V W : GRep p) := ∃ z, Spin V W z

variable {U V W : GRep p} {z : QB}

lemma self (V : GRep p) : Spun V V :=
  ⟨1,one_ne_zero,⟨1,by simp⟩,fun g => .inl ⟨map_one g,rfl⟩⟩

lemma Spun.trans (h : Spun U V) (k : Spun V W) : Spun U W := by
  obtain ⟨x,h⟩ := h
  obtain ⟨y,k⟩ := k
  obtain ⟨a,ha⟩ := h.rat
  obtain ⟨b,hb⟩ := k.rat
  refine ⟨x*y,mul_ne_zero h.ne k.ne,⟨a*b,by rw [mul_pow,ha,hb,Rat.cast_mul]⟩,fun g => ?_⟩
  rcases h.acts g with ⟨hx,hv⟩|⟨hx,hv⟩ <;> rcases k.acts g with ⟨hy,hw⟩|⟨hy,hw⟩ <;>
    simp [hx,hy,hv,hw]

lemma spun_of (h : Spin V W z) : Spun V W := ⟨_,h⟩

lemma spin (V : GRep p) {d : ℚ} (hd : d ≠ 0) :
    ∃ W z, z^2 = (d : QB) ∧ Spin V W z := by
  classical
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (d : QB) (by decide : 0 < 2)
  have hn : z ≠ 0 := mt (sq_eq_zero_iff.mpr) (hz.trans_ne (by exact_mod_cast hd))
  have dist := neg_ne_self.mpr hn
  have acts (g : GQ) : g z = z ∨ g z = -z :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow,hz,map_ratCast])
  let f (g : GQ) : ℤ_[p] := if g z = z then 1 else -1
  have fm (g l) : f (g*l) = f g * f l := by
    rcases acts g with h|h <;> rcases acts l with k|k <;> simp [f,h,k,dist]
  have c : IsLocallyConstant f :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun g => (eventually_eval _ g z).mono
      (fun _ e => by simp [f,e])
  let W : GRep p :=
    { rho := {
        toFun := fun g => f g • V.rho g
        map_one' := by simp [f]
        map_mul' := fun g l => by rw [fm,map_mul,smul_mul_assoc,mul_smul_comm,mul_smul] }
      continuous := c.continuous.smul V.continuous
      det := fun g => by
        change (f g • V.rho g).det = _
        rw [Matrix.det_smul,V.det,Fintype.card_fin]
        unfold f
        split <;> simp }
  refine ⟨W,z,hz,hn,⟨d,hz⟩,fun g => ?_⟩
  rcases acts g with h|h <;> simp [W,f,h,dist]

namespace Spin

variable (h : Spin V W z)
include h

lemma rule (g : GQ) : (g z = z → W.rho g = V.rho g) ∧ (g z = -z → W.rho g = -V.rho g) := by
  have hn := neg_ne_self.mpr h.ne
  rcases h.acts g with ⟨hx,hw⟩|⟨hx,hw⟩
  · exact ⟨fun _ => hw,fun hn' => (hn (hn'.symm.trans hx)).elim⟩
  · exact ⟨fun hn' => (hn (hx.symm.trans hn')).elim, fun _ => hw⟩

lemma rule' {y} (hy : y^2 = z^2) (g : GQ) :
    (g y = y → W.rho g = V.rho g) ∧ (g y = -y → W.rho g = -V.rho g) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy with rfl|rfl
  · exact h.rule g
  · rw [map_neg, neg_inj, neg_inj]; exact h.rule g

lemma adequate (hv : V.Adequate) : W.Adequate := by
  rw [GRep.Adequate,GRes.Adequate]
  refine top_unique (hv.ge.trans (Submodule.span_le.mpr ?_))
  rintro _ ⟨g,hg,rfl⟩
  have hh : W.bar.rho g ∈ Submodule.span (ZMod p) (W.bar.rho '' {g | cycl₁ p g = 1}) :=
    Submodule.subset_span ⟨g,hg,rfl⟩
  rw [GRep.bar_rho] at hh ⊢
  rcases h.acts g with e|e
  · rwa [← e.2]
  · rwa [e.2,map_neg,Submodule.neg_mem_iff] at hh

lemma local_ne : via q z ≠ 0 := (map_ne_zero _).mpr h.ne

lemma sign (g : GLoc q) : g (via q z) = via q z ∨ g (via q z) = -via q z := by
  rw [← via_loc, ← map_neg]
  exact (h.acts _).imp (fun e => congrArg _ e.1) (fun e => congrArg _ e.1)

lemma plus {g : GLoc q} (e : g (via q z) = via q z) :
    (W.bar.here q).rho g = (V.bar.here q).rho g := by
  rw [← via_loc] at e
  rw [GRes.here_rho,GRes.here_rho,GRep.bar_rho,GRep.bar_rho,
    (h.rule _).1 ((via q).injective e)]

lemma minus {g : GLoc q} (e : g (via q z) = -via q z) :
    (W.bar.here q).rho g = -(V.bar.here q).rho g := by
  rw [← via_loc, ← map_neg] at e
  rw [GRes.here_rho,GRes.here_rho,GRep.bar_rho,GRep.bar_rho,
    (h.rule _).2 ((via q).injective e),map_neg]
