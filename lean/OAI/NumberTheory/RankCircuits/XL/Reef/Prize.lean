module
public import OAI.NumberTheory.RankCircuits.XL.Reef.Token

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Reef

open North Gal
open scoped Matrix
namespace Jet

variable {p : Nat.Primes} {k : ℕ}

variable {E : WeierstrassCurve ℚ} [E.IsElliptic] {W : GRep p}
variable {L : Type} [Field L] [CharZero L] [IsAlgClosed L]
variable [Geometry] (i : QB →+* L) (r : Realization E W)

abbrev Harbor (E : WeierstrassCurve ℚ) (L : Type) [Field L] [CharZero L] :=
  Pt (spread E L)

def lines : Mesh p (Harbor E L) :=
  r.toMesh.push (Geometry.fibrous _) (Geometry.fibrous _) (Pt.act i) (Pt.act_injective i)

lemma lines_map (g : GQ) (σ : L →+* L) (hg : ∀ x, σ (i x) = i (g x)) (k w) :
    Pt.act σ ((lines i r).node k w) = (lines i r).node k (W.rho g *ᵥ w) := by
  change Pt.act σ (Pt.act i _) = Pt.act i (r.node k _)
  rw [← r.action,Pt.act_act,Pt.act_act]
  exact congrArg (fun f => Pt.act f (r.node k w)) (RingHom.ext hg)

lemma lines_fixed (σ : L →+* L) (hσ : ∀ x, σ (i x) = i x) (k w) :
    Pt.act σ ((lines i r).node k w) = (lines i r).node k w := by
  simpa using lines_map i r 1 σ hσ k w

variable {P : Harbor E L}
abbrev Fleet (p : Nat.Primes) (k : ℕ) (P : Harbor E L) := Pull (p.val^k) P

lemma fleet_nonempty (p : Nat.Primes) (k : ℕ) (P : Harbor E L) :
    Nonempty (Fleet p k P) := by
  obtain ⟨Q,hQ⟩ := (Geometry.fibrous _).divide (NeZero.ne (p.val^k)) P
  exact ⟨⟨Q,hQ⟩⟩

lemma gap (R Q : Fleet p k P) : ∃ w, (lines i r).node k w = R.val - Q.val :=
  (lines i r).full k _ (by rw [smul_sub,R.prop,Q.prop,sub_self])

def Shift (P : Harbor E L) (k : ℕ) (σ : L →+* L) (w : Lane p) : Prop :=
  ∃ Q : Fleet p k P, Pt.act σ Q.val - Q.val = (lines i r).node k w

lemma shift_ex (k : ℕ) (σ : L →+* L) (h : Pt.act σ P = P) :
    ∃ w, Shift i r P k σ w := by
  obtain ⟨Q⟩ := fleet_nonempty p k P
  have : (p.val^k : ℕ) • Pt.act σ Q.val = P := by rw [← map_nsmul,Q.prop,h]
  obtain ⟨w,hw⟩ := gap i r ⟨_,this⟩ Q
  exact ⟨w,Q,hw.symm⟩

/-- An eigen-radical attached to the p^k-division torsor of P. -/
structure Prize (P : Harbor E L) (k : ℕ) (v : Lane p) (U : L) : Prop where
  ne : U ≠ 0
  rule (σ : L →+* L) (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P)
    (w) (hw : Shift i r P k σ w) : σ U = i (token k v w) * U

variable {i r} {σ : L →+* L} {v v' w : Lane p} {U V : L}

lemma Shift.apply (h : Shift i r P k σ w) (hσ : ∀ x, σ (i x) = i x) (Q : Fleet p k P) :
    Pt.act σ Q.val - Q.val = (lines i r).node k w := by
  obtain ⟨R,hR⟩ := h
  obtain ⟨u,hu⟩ := gap i r Q R
  rw [← hR, sub_eq_sub_iff_sub_eq_sub, ← map_sub, ← hu, lines_fixed i r σ hσ]

lemma Shift.prev (h : Shift i r P (k+1) σ w) : Shift i r P k σ w := by
  obtain ⟨Q,hQ⟩ := h
  have hn : (p.val^k : ℕ) • p.val • Q.val = P := by rw [← mul_smul,← pow_succ,Q.prop]
  exact ⟨⟨_,hn⟩, by dsimp; rw [map_nsmul,← smul_sub,hQ, ← Mesh.compat]⟩

namespace Prize

lemma power (h : Prize i r P k v U) (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P) :
    σ (U ^ (p.val^k)) = U ^ (p.val^k) := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  rw [map_pow,h.rule σ hσ hp w hw,mul_pow,← map_pow,token_pow,map_one,one_mul]

lemma ratio (h : Prize i r P k v U) (h' : Prize i r P k v V)
    (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P) : σ (U/V) = U/V := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  rw [map_div₀,h.rule σ hσ hp w hw,h'.rule σ hσ hp w hw,mul_div_mul_left]
  exact (map_ne_zero _).mpr (token_ne _ _ _)

lemma mul (h : Prize i r P k v U) (h' : Prize i r P k v' V) : Prize i r P k (v+v') (U*V) :=
  ⟨mul_ne_zero h.ne h'.ne,fun σ hσ hp w hw => by
    rw [map_mul,h.rule σ hσ hp w hw,h'.rule σ hσ hp w hw,token_add_left,map_mul,mul_mul_mul_comm]⟩

lemma nextLevel (h : Prize i r P k v U) : Prize i r P (k+1) (p.val • v) U :=
  ⟨h.ne,fun σ hσ hp w hw => by rw [h.rule σ hσ hp w hw.prev,token_lift]⟩

lemma transport (h : Prize i r P k v U) (g : GQ) (a : L ≃+* L)
    (ha : ∀ x, a (i x) = i (g x)) :
    Prize i r (Pt.act a.toRingHom P) k (W.rho g *ᵥ v) (a U) := by
  refine ⟨(map_ne_zero a).mpr h.ne, fun σ hσ hp w hw => ?_⟩
  let τ := a.symm.toRingHom.comp (σ.comp a.toRingHom)
  have sq (x) : a (τ x) = σ (a x) := a.apply_symm_apply _
  have ht (x) : τ (i x) = i x := a.injective (by rw [sq,ha,hσ])
  have sq' (Q : Harbor E L) :
      Pt.act a.toRingHom (Pt.act τ Q) = Pt.act σ (Pt.act a.toRingHom Q) := by
    rw [Pt.act_act,Pt.act_act]
    congr 2
    exact RingHom.ext sq
  have hb := (Pt.act_injective a.toRingHom) ((sq' P).trans hp)
  obtain ⟨z,hz⟩ := shift_ex i r k τ hb
  obtain ⟨Q⟩ := fleet_nonempty p k P
  have he : (lines i r).node k (W.rho g *ᵥ z) = (lines i r).node k w := by
    rw [← lines_map i r g a.toRingHom ha,← hz.apply ht Q,map_sub,sq']
    exact hw.apply hσ ⟨Pt.act a.toRingHom Q.val, by rw [← map_nsmul,Q.prop]⟩
  rw [← sq,h.rule τ ht hb z hz,map_mul,ha,token_action W,
      token_congr (((lines i r).node_eq ..).mp he)]

lemma detect (hσ : ∀ x, σ (i x) = i x) (hp : Pt.act σ P = P)
    (h : ∀ v, ∃ U, Prize i r P k v U ∧ σ U = U) (Q : Fleet p k P) :
    Pt.act σ Q.val = Q.val := by
  obtain ⟨w,hw⟩ := shift_ex i r k σ hp
  have hm : mask p k w = 0 := token_detect (fun v => by
    obtain ⟨U,hU,he⟩ := h v
    exact i.injective (mul_right_cancel₀ hU.ne (by rw [← hU.rule σ hσ hp w hw,he,map_one,one_mul])))
  rw [← sub_eq_zero,hw.apply hσ Q,(lines i r).kernel, ← mask_eq_zero]
  exact hm
