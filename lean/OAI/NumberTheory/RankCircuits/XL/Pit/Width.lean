module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tip
public import OAI.NumberTheory.RankCircuits.XL.Pit.Count
import Mathlib.FieldTheory.Finite.Basic

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

variable {σ : G p →* F p}

open Filter Topology

lemma char_wild (hc : Continuous σ) {g} (hg : g ∈ wild p) : σ g = 1 := by
  obtain ⟨k,hk⟩ := (wild_tendsto hg).eventually
    (hc.continuousAt (isOpen_discrete {1} |>.mem_nhds (map_one σ))) |>.exists
  change σ (g ^ (p : ℕ)^k) = 1 at hk
  rw [map_pow] at hk
  induction k with
  | zero => simpa using hk
  | succ k ih => rw [pow_succ',pow_mul,ZMod.pow_card] at hk; exact ih hk

private def All (σ : G p →* F p) (x : G p → F p) :=
  Continuous x ∧ ∀ g h, x (g*h) = x g + σ g * x h

private lemma lc {x : G p → F p} (h : Continuous x) : IsLocallyConstant x :=
  fun S => (isOpen_discrete S).preimage h

private lemma all_thin (hc : Continuous σ) (n : ℕ) (hn : σ = ω p → 1 ≤ n) :
    Thin p (n+2) (Subtype (All σ)) := by
  let s := (algebraMap (F p) (Module.End (F p) (F p))).toMonoidHom
  obtain ⟨D,hD⟩ := Dust.find (s.comp σ) (fun _ => lc (hc.mul continuous_const))
    (fun g hg => by rw [MonoidHom.comp_apply,char_wild hc hg,map_one])
  have top : Thin p n (Subtype D.Top) := by
    by_cases he : σ = ω p
    · exact thin_mono ((thin_F p).inj _ Subtype.val_injective) (hn he)
    have hz (v : Subtype D.Top) : v.val = 0 := by
      by_contra ne
      exact he (MonoidHom.ext fun g => mul_right_cancel₀ ne (by
        have e := v.property g; rw [hD] at e; exact e))
    have : Subsingleton (Subtype D.Top) := ⟨fun u v => Subtype.ext ((hz u).trans (hz v).symm)⟩
    exact thin_mono (thin_zero ..) (Nat.zero_le _)
  have hd := D.count top
  rw [Module.finrank_self,mul_one] at hd
  exact thin_sub hd fun x hx => ⟨lc hx.1,fun g h => by rw [hD]; exact hx.2 g h⟩

lemma thin_horiz (hp : 2 < (p : ℕ)) : Thin p 2 (tips (1 : G p →* F p)) :=
  thin_sub (all_thin (σ := 1) continuous_const 0
    (fun h => ((ω_tau hp) (DFunLike.congr_fun h.symm _)).elim))
    (fun _ (hx : Tip _ _) => ⟨hx.cont,hx.law⟩)

private lemma thin_pin (hc : Continuous σ) (ht : σ (tau p) ≠ 1)
    (n : ℕ) (hn : σ = ω p → 1 ≤ n) : Thin p (n+1) (tips σ) := by
  let u (x : tips σ) (a : F p) g := x.val g + (σ g - 1) * a
  have all (x : tips σ) (a : F p) : All σ (u x a) := by
    refine ⟨(isTip x).cont.add ((hc.sub continuous_const).mul continuous_const), fun g h => ?_⟩
    unfold u
    rw [(isTip x).law,map_mul]
    ring
  have more : Thin p (n+2) (tips σ × F p) := by
    refine (all_thin hc n hn).inj (fun z => ⟨_,all z.1 z.2⟩) ?_
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    have eq : u x a = u y b := congrArg Subtype.val h
    unfold u at eq
    have e := congrFun eq (tau p)
    rw [(isTip x).pinned ht,(isTip y).pinned ht,add_right_inj] at e
    obtain rfl := mul_left_cancel₀ (sub_ne_zero.mpr ht) e
    exact Prod.ext (Subtype.ext (funext fun g => add_right_cancel (congrFun eq g))) rfl
  exact more.cancel (m := 1) (by rw [Thin.card_p,pow_one]) le_rfl

lemma thin_vert (hp : 2 < (p : ℕ)) : Thin p 2 (tips (ω p)) :=
  thin_pin (ω_cont p) (ω_tau hp) 1 (fun _ => le_rfl)

lemma probes_short (hc : Continuous σ) (ht : σ (tau p) ≠ 1) (he : σ ≠ ω p) :
    ∃ q, Probes σ q ∧ q 1 = 1 := by
  have thin : Thin p 1 (tips σ) := thin_pin hc ht 0 (fun h => (he h).elim)
  obtain ⟨g,hg⟩ := thin.detect (hitTip σ) (fun _ h => Subtype.ext (funext h))
  refine ⟨fun i => if i = 0 then g 0 else 1, fun x hx h => ?_, rfl⟩
  exact congrArg Subtype.val (hg ⟨x,hx⟩ (Fin.forall_fin_one.mpr (h 0)))

end OAI.NumberTheory.RankCircuits.XL.Pit
