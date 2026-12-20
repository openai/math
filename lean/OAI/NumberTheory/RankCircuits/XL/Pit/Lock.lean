module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Width
public import OAI.NumberTheory.RankCircuits.XL.Pit.Probe
public import OAI.NumberTheory.RankCircuits.XL.Pit.Breaker
import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open North Gal Function

variable {p : Nat.Primes}

structure Lock (p : Nat.Primes) where
  A : Idx → Line p
  B : Idx → Line p
  ah (i) : Tip 1 (A i)
  bh (i) : Tip (ω p) (B i)
  readout : Sheet p →ₗ[F p] F p
  kills : basin p ≤ readout.ker
  orth (i j) : readout (cup (B i) (A j)) = if i = j then 1 else 0
  flat : Idx → G p
  high : Idx → G p
  flat_ok : Probes 1 flat
  high_ok : Probes (ω p) high
  flat_val (i j) : A i (flat j) = if i = j then 1 else 0
  high_val (i j) : B i (high j) = if i = j then 1 else 0

namespace Lock

lemma opposite (L : Lock p) (i j) :
    L.readout (cap (L.A j) (L.B i)) = -(if i = j then 1 else 0) := by
  have h := LinearMap.mem_ker.mp (L.kills (cup_cap (L.bh i) (L.ah j)))
  rw [map_add,L.orth] at h
  exact eq_neg_of_add_eq_zero_right h

private lemma read_two {x y : Sheet p} (hx : x ∉ basin p) (hy : y ∉ basin p) :
    ∃ r : Sheet p →ₗ[F p] F p, basin p ≤ r.ker ∧ r x ≠ 0 ∧ r y ≠ 0 := by
  let Q := Sheet p ⧸ basin p
  let i : Sheet p →ₗ[F p] Q := (basin p).mkQ
  have iz (z) : i z = 0 ↔ z ∈ basin p := Submodule.Quotient.mk_eq_zero _
  have sep (z) (hz : z ∉ basin p) : ∃ f : Q →ₗ[F p] F p, f (i z) ≠ 0 := by
    by_contra! h
    exact hz ((iz _).mp ((Module.forall_dual_apply_eq_zero_iff _ _).mp h))
  obtain ⟨f,hf⟩ := sep x hx
  obtain ⟨g,hg⟩ := sep y hy
  obtain ⟨r,hx',hy'⟩ : ∃ r : Q →ₗ[F p] F p, r (i x) ≠ 0 ∧ r (i y) ≠ 0 := by
    by_cases h : f (i y) ≠ 0
    · exact ⟨f,hf,h⟩
    by_cases h' : g (i x) ≠ 0
    · exact ⟨g,h',hg⟩
    exact ⟨f+g,by simpa [not_ne_iff.mp h'],by simpa [not_ne_iff.mp h]⟩
  refine ⟨r.comp i, fun z hz => LinearMap.mem_ker.mpr ?_, hx', hy'⟩
  rw [LinearMap.comp_apply,(iz _).mpr hz,map_zero]

private def Goal (D z : Line p) : Prop :=
  ∃ L : Lock p, L.A 0 = D ∧
    (Tip (ω p) z → z (L.high 0) = 0 ∨ z (L.high 1) = 0)

private lemma pack (hp : 2 < (p : ℕ)) (z : Line p) (A B : Idx → Line p)
    (ha : ∀ i, Tip 1 (A i)) (hb : ∀ i, Tip (ω p) (B i))
    (r : Sheet p →ₗ[F p] F p) (kills : basin p ≤ r.ker)
    (orth : ∀ i j, r (cup (B i) (A j)) = if i = j then 1 else 0)
    (hz : r (cup z (A 0)) = 0 ∨ r (cup z (A 1)) = 0) : Goal (A 0) z := by
  have := (thin_horiz hp).1
  have := (thin_vert hp).1
  choose q hq using fun j => surj_hit (Or.inl rfl)
    (r.comp ((cup (B j)).comp (tips 1).subtype))
  choose s hs using fun j => surj_hit (Or.inr (ω_tau hp))
    (r.comp ((cup.flip (A j)).comp (tips (ω p)).subtype))
  have ss (x) (hx : Tip (ω p) x) (j) : x (s j) = r (cup x (A j)) :=
    DFunLike.congr_fun (hs j) ⟨_,hx⟩
  have aq (i j) : A i (q j) = if i = j then 1 else 0 := by
    have e : A i (q j) = r (cup (B j) (A i)) := DFunLike.congr_fun (hq j) ⟨_,ha i⟩
    simp only [e,orth,eq_comm]
  have bs (i j) : B i (s j) = if i = j then 1 else 0 :=
    (ss _ (hb i) j).trans (orth i j)
  refine ⟨⟨A,B,ha,hb,r,kills,orth,q,s,
    probes_of_inverse (thin_horiz hp) (fun i => ⟨_,ha i⟩) q aq,
    probes_of_inverse (thin_vert hp) (fun i => ⟨_,hb i⟩) s bs,aq,bs⟩,
    rfl, fun h => ?_⟩
  change z (s 0) = 0 ∨ z (s 1) = 0
  rwa [ss z h,ss z h]

private lemma shear (hp : 2 < (p : ℕ)) (z : Line p) {D E U V : Line p}
    (hd : Tip 1 D) (he : Tip 1 E) (hu : Tip (ω p) U) (hv : Tip (ω p) V)
    (r : Sheet p →ₗ[F p] F p) (kills : basin p ≤ r.ker)
    (ud : r (cup U D) = 1) (ue : r (cup U E) = 0)
    (vd : r (cup V D) = 0) (ve : r (cup V E) = 1) : Goal D z := by
  let a := -r (cup z E) / r (cup z D)
  refine pack hp z ![D,E+a • D] ![U+(-a) • V,V]
    (Fin.forall_fin_two.mpr ⟨hd,he.add (hd.smul a)⟩)
    (Fin.forall_fin_two.mpr ⟨hu.add (hv.smul (-a)),hv⟩) r kills ?_ ?_
  · simp [Fin.forall_fin_two,map_add,map_smul,ud,ue,vd,ve]
  · by_cases h : r (cup z D) = 0
    · exact Or.inl h
    · right
      change r (cup z (E+a • D)) = 0
      rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
      unfold a
      rw [div_mul_cancel₀ _ h,add_neg_cancel]

lemma make (hp : 2 < (p : ℕ)) {D : Line p} (hd : Wave D) (z : Line p) :
    ∃ L : Lock p, L.A 0 = D ∧
      (Tip (ω p) z → z (L.high 0) = 0 ∨ z (L.high 1) = 0) := by
  obtain ⟨C,hc,hs⟩ := finds_still p
  have he := hd.withStill hc hs
  obtain ⟨U,su,hu,eu⟩ := he.swell
  obtain ⟨V,sv,hv,ev⟩ := hd.swell
  obtain ⟨r,kills,nu,nv⟩ := read_two (su.against hs) (sv.against hs)
  let u := r (cup U D)
  let v := r (cup V (D+C))
  have ue := LinearMap.mem_ker.mp (kills eu)
  have vd := LinearMap.mem_ker.mp (kills ev)
  have un : u ≠ 0 := by
    intro e
    unfold u at e
    rw [map_add,map_add,e,zero_add] at ue
    exact nu ue
  have vn : v ≠ 0 := by unfold v; rwa [map_add,map_add,vd,zero_add]
  apply shear hp z hd.1 he.1 (hu.smul u⁻¹) (hv.smul v⁻¹) r kills <;>
    rw [map_smul,LinearMap.smul_apply,map_smul,smul_eq_mul]
  · exact inv_mul_cancel₀ un
  · rw [ue,mul_zero]
  · rw [vd,mul_zero]
  · exact inv_mul_cancel₀ vn

end Lock
end OAI.NumberTheory.RankCircuits.XL.Pit
