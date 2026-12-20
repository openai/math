module
public import OAI.NumberTheory.RankCircuits.LT.Theta.Recital.Resolve
public import OAI.NumberTheory.RankCircuits.LT.Theta.Shawm.Peal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology XL Seed North Auto GL2
open Nat (Primes)
open scoped Classical ComplexOrder

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
variable {r : Row} {p : Primes}

namespace Theta.Duet.Baton

variable {t : Duet K L} (b : t.Baton)
variable [CFT.Post]


omit [CFT.Post] in
lemma gain_post (v : Spot K r) (u : (t.J v)ˣ) :
    b.gain (t.postU v u) =
      Real.sqrt (v.mass (t.qU v u)) * b.χ (t.postU v u) := by
  rw [gain_def,(t.hit_norm _).mass,NAU_postU,Ade.mass_spot]

private lemma together_slot (v : Spot K r) (k : GL2 v.F) (u : (t.J v)ˣ)
    (d : t.qU v u = det k)
    (cov : ∀ g x, b.gain (t.postU v u) * (b.note v).play (g*k) (u.val * x) =
      (b.note v).play g x) (g : GL2 (Ade K)) :
    b.theta (g * v.place.postG k) = b.theta g := by
  refine b.together_packet (u:=t.postU v u) ?_ (fun x => ?_)
  · rw [map_mul,NAU_postU,d,Place.det_postG]
  · rw [show (t.postU v u).val = t.post v u by rfl,b.packet_right,b.packet_at v,
        mul_left_comm,cov]

variable {b}

lemma Clean.fixed (h : b.Clean p) (v : Spot K (some p))
    (g : GL2 (Ade K)) (k : GL2 v.F) (m : k ∈ v.ballG) :
    b.theta (g * v.place.postG k) = b.theta g := by
  have n := (Spot.mem_ballG.mp m).2.2.2.2
  obtain ⟨u,d,z⟩ := t.lift_unit v h.good _ n
  refine b.together_slot v k u d (fun j x => ?_) g
  rw [h.note,t.clang_right v h.good k m u d z,gain_post,h.postU v u z,d]
  simp [Spot.mass,n]

private lemma scalar_pi (h : b.Clean p) (v : Spot K (some p))
    (g : GL2 (Ade K)) :
    b.theta (g * scalar (v.place.postU v.pi)) = b.theta g := by
  let u := t.ιU v v.pi
  have d : t.qU v u = v.pi^2 := Units.ext (t.q_ι v _)
  rw [← Place.postG_scalar]
  refine b.together_slot v _ u (by rw [d,det_scalar]) (fun j x => ?_) g
  have e : b.gain (t.postU v u) * t.swell v v.pi = 1 := by
    have p0 : 0 < v.mass v.pi := by
      rw [← Ade.mass_spot]
      exact Ade.mass_pos _
    have vp : v.mass (v.pi^2 : v.Fˣ).val = (v.mass v.pi)^2 := by
      rw [← Ade.mass_spot,map_pow,sq,Ade.mass_mul,Ade.mass_spot,sq]
    have pu : t.postU v u = Ade.mapU t.i v.P := Units.ext (t.post_ι v _)
    rw [gain_post,d,vp,Real.sqrt_sq p0.le,pu,h.res,swell_unit,t.hueSign_pi v h.good]
    split <;> field_simp
  rw [h.note,clang, show u.val = t.ι v v.pi by rfl, wail_scalar (t.reed_bell v),
      ← mul_assoc,e,one_mul]

variable (b)

private def balance : Subgroup (Ade K)ˣ where
  carrier := {z | ∀ g, b.theta (g * scalar z) = b.theta g}
  one_mem' g := by simp
  mul_mem' {x y} hx hy g := by rw [map_mul,← mul_assoc,hy,hx]
  inv_mem' {x} hx g := by rw [← hx (g * _),mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

private lemma balance_late :
    ∀ᶠ r in cofinite, ∀ (v : Spot K r) u, v.place.postU u ∈ b.balance := by
  rw [cofinite_row]
  filter_upwards [b.clean] with p h v a
  obtain ⟨n,u,m,rfl⟩ := (h.good.under t.i).factor v a
  rw [map_mul,map_zpow]
  refine b.balance.mul_mem (b.balance.zpow_mem (scalar_pi h v) n) (fun g => ?_)
  rw [← Place.postG_scalar]
  exact h.fixed v g _ (Spot.scalar_mem_ballG.mpr m)

omit [CFT.Post] in
private lemma weak (H : Subgroup (Ade K)ˣ)
    (c : IsClosed (H : Set (Ade K)ˣ))
    (d : ∀ a, Ade.diagU a ∈ H)
    (late : ∀ᶠ r in cofinite, ∀ (v : Spot K r) u, v.place.postU u ∈ H)
    (z : (Ade K)ˣ) : z ∈ H := by
  let S := {r | ∀ (v : Spot K r) u, v.place.postU u ∈ H}
  let bank := Ade.rowU K
  have tail (x) : bank.clip S x ∈ H := by
    refine (Ade.placeU K).induct_at (P:=fun a => a ∈ H) H.one_mem
      (fun _ _ => H.mul_mem) c _ ?_
    rintro ⟨r,v⟩
    by_cases hr : r ∈ S
    · exact hr v _
    change v.place.postU (v.readU (bank.get r _)) ∈ H
    rw [bank.get_clip_of_notMem hr,map_one,map_one]
    exact H.one_mem
  rw [← bank.clip_mul_compl S z]
  apply H.mul_mem (tail _)
  let l := comap (fun a : Kˣ => fun r => B.diagU r a)
    (𝓝 (fun r => bank.get r z))
  have : l.NeBot := comap_neBot fun _ h => (Ade.weakU K).mem_nhds h
  have ap (r) : Tendsto (fun a => bank.get r (Ade.diagU a)) l (𝓝 (bank.get r z)) := by
    have e (a) : bank.get r (Ade.diagU a) = B.diagU r a :=
      Units.ext (Ade.diag_apply ..)
    simp_rw [e]
    exact tendsto_pi_nhds.mp
      (show Tendsto (fun a => fun r => B.diagU r a) l _ from tendsto_comap) r
  have tnd : Tendsto (fun a => bank.clip Sᶜ (Ade.diagU a)) l (𝓝 (bank.clip Sᶜ z)) := by
    refine bank.tendsto.mpr ⟨fun r => ?_,?_⟩
    · by_cases hr : r ∈ Sᶜ
      · simpa only [bank.get_clip_of_mem hr] using ap r
      simp only [bank.get_clip_of_notMem hr]
      exact tendsto_const_nhds
    · filter_upwards [tendsto_snd.eventually late] with x hx
      rw [bank.get_clip_of_notMem (show x.2 ∉ Sᶜ from fun h => h hx)]
      exact one_mem _
  refine c.mem_of_tendsto tnd (.of_forall fun a => ?_)
  have h := H.mul_mem (H.inv_mem (tail (Ade.diagU a)))
    (show bank.clip S (Ade.diagU a) * bank.clip Sᶜ (Ade.diagU a) ∈ H from
      by rw [bank.clip_mul_compl]; exact d a)
  rw [inv_mul_cancel_left] at h
  exact h

lemma center [CFT.Global] (z : (Ade K)ˣ) (g : GL2 (Ade K)) :
    b.theta (g * scalar z) = b.theta g := by
  refine weak b.balance ?_ ?_ b.balance_late z g
  · change IsClosed {x | ∀ g, b.theta (g * scalar x) = b.theta g}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const
  · intro a j
    rw [← (scalar_commute j _).eq]
    simpa only [map_scalar] using! b.rational (scalar a) j

end Theta.Duet.Baton
end OAI.NumberTheory.RankCircuits.LT
