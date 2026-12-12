module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketPreface
import OAI.NumberTheory.Transcendence.MumfordTate.B.PacketSharpen
import OAI.NumberTheory.Transcendence.Groups.RSys.Rational

/-!
# Extracting a discrepant measurement
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.MumfordTate.B
open Matrix Groups L M Arith.Local

variable {p : Nat.Primes} {T : Type} [Fintype T] [DecidableEq T]

namespace Begin

def set (i : T) : Windows → T ⊕ Unit :=
  Sum.elim (fun _ => .inl i) Sum.inr

def pick (i : T) : Matrix Windows (T ⊕ Unit) ℂ :=
  (1 : Matrix (T ⊕ Unit) (T ⊕ Unit) ℂ).submatrix (set i) id

lemma pick_rat (i : T) : IsRationalPoint ℚ (pick i) :=
  isRationalPoint_one.submatrix _ _

lemma pick_mul (i : T) (v : T ⊕ Unit → ℂ) : pick i *ᵥ v = v ∘ set i :=
  funext fun j => congrFun (one_mulVec v) (set i j)

lemma pick_surj (i : T) : Function.Surjective (pick i).mulVec := by
  intro v
  refine ⟨Sum.elim (fun _ => v (.inl ())) (v ∘ Sum.inr), ?_⟩
  rw [pick_mul]
  ext (_|_) <;> rfl

def push (v : T → ℂ) : T ⊕ Unit → ℂ :=
  Sum.elim v (fun _ => 1)

omit [Fintype T] [DecidableEq T] in
lemma push_rat {v : T → ℂ} (hv : IsRationalPoint ℚ v) :
    IsRationalPoint ℚ (push v) := by
  intro σ hσ
  funext j
  cases j with
  | inl i => exact congrFun (hv σ hσ) i
  | inr _ => exact map_one σ

lemma pick_push (i : T) (v : T → ℂ) : pick i *ᵥ push v = readings (v i) := by
  rw [pick_mul]
  ext (_|_) <;> rfl

lemma tw (v : T → ℂ) (g : GL T ℂ) (h : GL Unit ℂ) (r : ℕ) :
    ((gl1 h ^ (r:ℤ)) • glSum (g,1)).val *ᵥ push v =
      h.val () () ^ r • push (g.val *ᵥ v) := by
  rw [zpow_natCast, gl_smul_val, glSum_val, smul_mulVec, Units.val_pow_eq_pow_val,
    fromBlocks_mulVec]
  simp only [zero_mulVec, Units.val_one, one_mulVec, add_zero, zero_add]
  rfl

def char (p : Nat.Primes) (σ : GK ⊥) : ℂ :=
  stdEmbInt p (cycQ p σ.val).val

variable {e : Scope p} {t : Sys ⊥ Unit}

lemma seed {r : ℕ} (hr : 0 < r) (he : Even r) (ht : t.EtTate) (ha : e.Accepts t)
    (X : Sys ⊥ T) (v : T → ℂ)
    (hv : IsRationalPoint ℚ v)
    (hfix : ∀ σ, (X.rho p σ).val *ᵥ v = v)
    (i : T) (c : ℤ_[p])
    (hc : ∀ ι, ((X.pp p ι).val *ᵥ v) i = e.j ι c)
    (apart : ¬∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = (X.P.val *ᵥ v) i) :
    Nonempty (Raw e (char p) ((X.sum (RSys.unit ..)).tateTwist t r)) := by
  refine ⟨r,hr,he,push v,0,pick i,_,pow_ne_zero r (gl1 t.P).ne_zero,_,c,apart,
     push_rat hv,isRationalPoint_zero,pick_rat i,pick_surj i,?_,Matrix.mul_zero _,?_,?_⟩
  · rw [RSys.tateTwist_P, RSys.sum_P, RSys.unit_P, tw, mulVec_smul, pick_push]
    rfl
  · intro ι
    have : (t.pp p ι).val () () ^ r = e.t ι ^ r := by
      obtain ⟨k,hk⟩ := he
      rw [hk, ← two_mul, pow_mul, pow_mul, ha]
    rw [RSys.tateTwist_pp, RSys.sum_pp, RSys.unit_pp, tw, mulVec_smul, pick_push, this, hc]
  · intro σ
    have : (t.rho p σ).val () () = char p σ := ht p σ
    rw [RSys.tateTwist_rho, RSys.sum_rho, RSys.unit_rho, tw, hfix, this, sub_self, mulVec_zero]

variable {extra : Append}

lemma ban {F : Type} [Fintype F] [DecidableEq F] (X : Sys ⊥ T)
    (C : Core T F) (ρ : GQ →* GL T ZHat)
    (h : Excludes e extra) (hr : Realizes X C ρ) (he : extra p X C ρ)
    (u : Raw e (char p) X) : False := by
  obtain ⟨n,s,ha,hp,hc⟩ := u.sharpen
  refine h s X C ρ hr he ⟨hr.period ▸ ha,hp, fun σ => ?_⟩
  let σ' : GK ⊥ := ⟨σ, by simp⟩
  apply hc σ' _ _ _ rfl
  rw [hr.rho]
  rfl

variable {geo : GeoPred}

open Filter

lemma common_int (ht : t.EtTate) (ha : e.Accepts t)
    (h : Excludes e extra) (hg : GeoClosed geo) (hm : Measures geo t extra)
    (X : Sys ⊥ T) (hx : geo ⊥ X) (v : T → ℂ)
    (hv : IsRationalPoint ℚ v)
    (hfix : ∀ σ, (X.rho p σ).val *ᵥ v = v)
    (i : T) (c : ℤ_[p])
    (hc : ∀ ι, ((X.pp p ι).val *ᵥ v) i = e.j ι c) :
    ∃ q : ℚ, (q:ℚ_[p]) = c ∧ (q:ℂ) = (X.P.val *ᵥ v) i := by
  by_contra apart
  have hg := hg.tens ⊥
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hm p _ (hg.sum hx hg.unit))
  let r := (m+1)+(m+1)
  obtain ⟨u⟩ := seed (r := r) (by omega) ⟨_,rfl⟩ ht ha X v hv hfix i c hc apart
  obtain ⟨_,_,_,_,_,_,Y,C,ρ,_,hr,he,hsub⟩ := hm r (by omega)
  obtain ⟨u'⟩ := u.lift hsub
  exact ban Y C ρ h hr he u'

lemma shrink (c : ℚ_[p]) : ∃ d : ℚ, d ≠ 0 ∧ ‖d * c‖ ≤ 1 := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    Padic.norm_p_lt_one).mul_const c).norm
  rw [zero_mul, norm_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (ge_mem_nhds zero_lt_one)).exists
  exact ⟨p.val ^ n, pow_ne_zero _ (by exact_mod_cast p.2.ne_zero), by push_cast; exact hn⟩

end Begin

public theorem Preface.assemblyStep : Preface := by
  intro geo t extra scope hg ht hm ha hag hex T _ _ X hx p v hv hfix
  obtain ⟨c,hc⟩ := hag p X hx v hv hfix
  have common (i : T) : ∃ q : ℚ, (q:ℚ_[p]) = c i ∧ (q:ℂ) = (X.P.val *ᵥ v) i := by
    obtain ⟨d,hd,hsmall⟩ := Begin.shrink (c i)
    obtain ⟨q,hq,kq⟩ := Begin.common_int ht (ha p) (hex p) hg hm X hx ((d:ℂ) • v)
      (.csmul (fun σ _ => map_ratCast σ d) hv)
      (fun σ => by rw [mulVec_smul, hfix])
      i ⟨d * c i,hsmall⟩
      (fun ι => by rw [mulVec_smul,hc]; simp)
    rw [mulVec_smul, Pi.smul_apply, smul_eq_mul] at kq
    exact ⟨d⁻¹ * q, by push_cast; rw [hq]; exact inv_mul_cancel_left₀ (by exact_mod_cast hd) _,
      by push_cast; rw [kq, inv_mul_cancel_left₀ (by exact_mod_cast hd)]⟩
  choose q a b using common
  constructor
  · intro σ _
    funext i
    change σ ((X.P.val *ᵥ v) i) = _
    rw [← b,map_ratCast]
  · intro ι
    rw [hc]
    funext i
    rw [Function.comp_apply, ← a,map_ratCast,b]

end OAI.NumberTheory.Transcendence.MumfordTate.B
