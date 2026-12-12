module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.FromSP
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Scan
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.Cup
import OAI.NumberTheory.Transcendence.MixedTate.Andre.Rf
import OAI.NumberTheory.Transcendence.Geo.Betti.Torus

/-!
# Invariant cycles for abelian schemes

Encode a monodromy-invariant tensor by a fiber class on a suitable
power of the family. It is invariant, hence lifts to a global class
(by edge lifting in the doubling eigenspace), which we can even
take from a smooth projective by weight theory. Apply the operation
there to transport the action on the invariant.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Matrix

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre

open Betti AGp Theta

section

variable {n : Type} [Fintype n] {d : ℕ}

lemma double_codegree (i : ℤ) (x : cohom ℂ (Model n d) i) :
    (pull ℂ ((2:ℤ) • ContinuousMap.id (Model n d))).H i x =
      ((2:ℤ) ^ i.toNat) • x := by
  have h : DegreeOneGenerated ℂ (Model n d) :=
    .pi (fun _ => .torus) (fun _ => .torus)
  rw [← pullH_apply, h.pull_zsmul, pullH_id]
  rfl

lemma double_sep (hd : 0 < d) (i : ℤ) (hi : i < d) :
    Function.Bijective (fun x =>
      (pull ℂ ((2:ℤ) • ContinuousMap.id (Model n d))).H i x - ((2:ℤ) ^ d) • x) := by
  have nz : (((2 ^ i.toNat - 2 ^ d : ℤ) : ℂ)) ≠ 0 :=
    Int.cast_ne_zero.mpr (sub_ne_zero.mpr
      (pow_right_strictMono₀ (by decide : (1:ℤ)<2) (by omega : i.toNat < d)).ne)
  simp_rw [double_codegree, ← sub_smul, ← Int.cast_smul_eq_zsmul ℂ]
  exact ⟨smul_right_injective _ nz, fun x => ⟨_ , smul_inv_smul₀ nz x⟩⟩

def token (b : Mark.TBody n) (v : (Fin d → n) → ℂ) : cohom ℂ (Model n d) d :=
  powerCode (finEval _) b v

lemma token_injective (b : Mark.TBody n) :
    Function.Injective (token (d := d) b) :=
  powerCode_injective .torus b

variable [ExpTheory] [DecidableEq n] {S : SchFT qbar} {A : AGp S.X}
  {x : S.pt qc} {m m' : A.Mark (base S x) n}
  {b : Mark.TBody n} {v : (Fin d → n) → ℂ}

lemma token_transition (av : A.AbVar)
    (h : Mark.Reach (base S) m m')
    (hb : Mark.IsTorusBasis b) (hv : Mark.Fixed (base S) m v) :
    ∃ e : C(Model n d, Model n d),
      (∀ z, stamp d av x m h.symm.integral (e z) = stamp d av x m' h.integral z) ∧
      pullH ℂ e d (token b v) = token b v := by
  obtain ⟨M,rfl⟩ := m.exists_changeZ m' h.symm.integral h.integral
  let r := m.torusHomeo av h.symm.integral
  let r' := (m.changeZ M).torusHomeo av h.integral
  let δ : C(Mark.Torus n, Mark.Torus n) := r'.trans r.symm
  have hδ (z) : r (δ z) = r' z := r.apply_symm_apply _
  let e : C(Model n d, Model n d) := .piMap (fun _ => δ)
  refine ⟨e, stamp_change av x δ hδ, ?_⟩
  rw [token, pull_powerCode (q := finEval _) δ e (fun _ => rfl) b b,
    m.transition_matrix av h.symm.integral hb M δ hδ, hv M h]

lemma stamp_lift [Smooth S.π] [ConnectedSpace (S.pt qc)] [AnRegular] [FamilyTheory]
    (av : A.AbVar) (hi : m.Integral) (hd : 0 < d)
    (hb : Mark.IsTorusBasis b) (hv : Mark.Fixed (base S) m v) :
    ∃ y, pullH ℂ (stamp d av x m hi) d y = token b v := by
  have hr : BettiRegular (Model n d) :=
    ((A.alg.power d).bettiRegular _).homeomorph (tour d av m hi).symm
  let P (p) (t) := ∃ (m' : A.Mark (base S p) n) (h : Mark.Reach (base S) m m'),
    t = stamp d av p m' h.integral
  have hr' := (total A d).bettiRegular qc
  have := hr'.t2
  refine (eigen_lift hr' (S.bettiRegular qc) hr
    (familyMap A d) (familyMap_proper av)
    _ (family_scale 2) _ (2 ^ d) (double_sep hd)
    (token b v) (by rw [double_codegree, Int.toNat_natCast]) P ?_ ?_ ?_ ?_).elim
    fun y hy => ⟨y, hy x _ ⟨m, .refl m hi, rfl⟩⟩
  · rintro p t ⟨m', h, rfl⟩
    exact fiber_cart_of_bijOn (stamp_fiber ..)
  · rintro p t ⟨m', h, rfl⟩
    exact stamp_scale 2 av p m' h.integral
  · rintro p t t' ⟨m₁,h₁,rfl⟩ ⟨m₂,h₂,rfl⟩
    exact token_transition av (h₁.symm.trans h₂) hb (hv.transport h₁)
  · intro p
    have c : Mark.Covers A (base S) n := Mark.covers av m
    obtain ⟨m',h⟩ := c.exists_reach hi p
    obtain ⟨u, hp, hc, rfl⟩ := c.through h.integral
    exact ⟨u.U, u.isOpen, hp, _, fun q =>
      ⟨_,h.trans (.patch u hc _ q), rfl⟩, stamp_joint d av u⟩

variable {av : A.AbVar}

namespace Slice

def cardClass (a : Slice av m) (v : (Fin d → n) → ℂ) : (a.fiberSP d).H ℂ d :=
  powerCode (fun i => (a.proj i).an qc) (a.mark.bettiAlg a.bv ℂ) v

lemma pull_cardClass (a : Slice av m) (hb : Mark.IsTorusBasis b) :
    pullH ℂ (a.view d) d (a.cardClass v) = token b v := by
  unfold cardClass token
  let t : C(Mark.Torus n, a.B.alg.pt qc) := a.mark.torusHomeo a.bv a.hi
  apply pull_powerCode_same t
  · exact fun i => ContinuousMap.ext (a.proj_view i)
  · exact a.mark.pull_torus_basis a.bv a.hi hb

lemma op_cardClass (g : Op) (a : Slice av m) :
    g.act (a.fiberSP d) d (a.cardClass v) =
      a.cardClass (tp d (g.h1 a.bv a.mark).val *ᵥ v) :=
  map_powerCode (g.act (SP.av a.bv) 1).toLinearMap
    (fun i => (g.act (a.fiberSP d) i).toLinearMap)
    (g.cup _) (g.unit _) (fun i => g.pull _ _ (a.proj i)) _ _ v

lemma act_stamp (g : Op) (a : Slice av m) (hb : Mark.IsTorusBasis b)
    (Z : SP) (j : total A d ⟶ Z.alg) (z : Z.H ℂ d)
    (hz : pullH ℂ (stamp d av x m a.integral) d (pullH ℂ (j.an qc) d z) =
      token b v) :
    pullH ℂ (stamp d av x m a.integral) d (pullH ℂ (j.an qc) d (g.act Z d z)) =
      token b (tp d (g.h1 a.bv a.mark).val *ᵥ v) := by
  obtain ⟨f, hf⟩ := a.model d
  have key (y) :
      pullH ℂ (stamp d av x m a.integral) d (pullH ℂ (j.an qc) d y) =
      pullH ℂ (a.view d) d (pullH ℂ ((f ≫ j).an qc) d y) := by
    rw [← hf, SFT.comp_an, pullH_comp_apply, pullH_comp_apply]
  have hz' : pullH ℂ ((f ≫ j).an qc) d z = a.cardClass v := by
    apply (pullH_bijective ℂ (a.view d) (a.ticket d).isHomeomorph _).injective
    rw [← key, hz, a.pull_cardClass hb]
  rw [key, ← g.pull (a.fiberSP d), hz', op_cardClass, a.pull_cardClass hb]

end Slice

end

theorem FixedVectors.assemblyStep [Analytic.Connectivity] [AnRegular] [FamilyTheory]
    (weight : FromSP) : FixedVectors := by
  intro _ g S _ _ _ A av n _ _ x y m m' h a a' d v hv
  rcases Nat.eq_zero_or_pos d with e | hd
  · subst d
    suffices he : tp 0 (g.h1 a.bv a.mark).val = tp 0 (g.h1 a'.bv a'.mark).val by rw [he]
    ext
    simp only [tp_apply, Fin.prod_univ_zero]
  obtain ⟨b,hb⟩ := m.exists_torusBasis av a.integral
  obtain ⟨w,hw⟩ := stamp_lift av a.integral hd hb hv
  have := total_smooth (d := d) av
  have := total_qp (d := d) av
  have := total_connected (d := d) av
  obtain ⟨f,hf⟩ := a.model d
  obtain ⟨Z,j,z,e⟩ := weight _ (a.fiberSP d) f d w
  have hz : pullH ℂ (stamp d av x m a.integral) d (pullH ℂ (j.an qc) d z) =
      token b v := by
    rw [← hf, pullH_comp_apply, e, ← pullH_comp_apply, hf, hw]
  have al := along (stamp d av) (stamp_joint d av) h d
  apply token_injective b
  rw [← a.act_stamp g hb Z j z hz, al]
  exact a'.act_stamp g hb Z j z (by rw [← al, hz])

end OAI.NumberTheory.Transcendence.MixedTate.Andre
