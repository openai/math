module

public import OAI.NumberTheory.ShaFiniteness.Spec.Events
public import OAI.NumberTheory.ShaFiniteness.Spec.Terms
import OAI.NumberTheory.ShaFiniteness.Pad.Iso

/-!
# Reduction stamps at the working prime
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec


open OAI.NumberTheory.RankCircuits EC Seed

variable {E : Geo} {u : Param} {p : Nat.Primes} {e : Pad p}
variable {T : Twist E} {P : Pt} {x : u.Γ}

lemma Stamp.scale (h : Stamp e T P x) (n : ℤ) :
    Stamp e (T.scale n) (n • P) (n • x) := by
  rw [Stamp] at h
  rw [Stamp, Twist.scale_ctr, ← smul_sub, map_zsmul, h, map_zsmul, map_zsmul]

lemma Stamp.offset (h : Stamp e T P x) (y : u.Γ) :
    Stamp e T (P + mark y) (x + y) := by
  rw [Stamp] at h
  rw [Stamp, add_sub_right_comm, map_add, h, map_add, map_add]

variable {K : Amb} [NumberField K]

private lemma Stamp.move (h : Stamp e T P x) (hd : T.Defined K P) (hx : mark x ∈ Defined E K)
    {e' : Pad p} (h' : VPlace.mk (padRes K e) = VPlace.mk (padRes K e')) :
    Stamp e' T P x := by
  obtain ⟨g,hg,hi⟩ := Pad.absTransport K e e' fun z hz => VPlace.mk_eq_mk.mp h' ⟨z,hz⟩
  rw [Stamp,red_eq] at h ⊢
  rwa [← PadIso.rho hi, map_sub, hx g hg, ← T.sub_twist, hd g hg, T.twist_ctr_eq hi] at h

private lemma place_choice (hd : T.Defined K P) (hg : grid u.D ≤ Defined E K) (v : VPlace K p) :
    ∃ x : u.Γ, ∀ e : Pad p, v = VPlace.mk (padRes K e) →
      (∃ y : u.Γ, Stamp e T P y) → Stamp e T P x := by
  by_cases h : ∃ (e : Pad p), v = VPlace.mk (padRes K e) ∧ ∃ x : u.Γ, Stamp e T P x
  · obtain ⟨e,rfl,x,hx⟩ := h
    exact ⟨x,fun e' he' _ => hx.move hd (hg (mark_grid _)) he'⟩
  · exact ⟨0,fun e he h' => (h ⟨e,he,h'⟩).elim⟩

namespace Catalog

variable (C : Catalog E u)

def Success (e : Pad p) (q : Fin u.d → u.Γ) : Prop :=
  ∀ i, Stamp e (C.twist (.inl i)) (C.point (.inl i)) (q i)

def Flash (j : Job u) (ℓ : Bool) (e : Pad p) : Prop :=
  Stamp e (C.twist (.inr j)) (C.point (.inr j)) (j.shift ℓ)

variable {C} {q : Fin u.d → u.Γ}

lemma Success.ver (h : C.Success e q) (j : Job u) (k) :
    Stamp e (C.terms j k).T (C.terms j k).ver (C.code.ver j q k) := by
  cases k with
  | none =>
    simp only [terms, fekete, twist, Encoding.ver, Stamp, Twist.scale_ctr, scale,
      Sum.elim_inr, Job.weight, Finset.sum_smul, mul_smul,
      ← Finset.sum_sub_distrib, ← smul_sub, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    exact congrArg _ (h i)
  | some k => exact ((h (C.code.row k).i).scale _).offset _

lemma Success.hor (h : C.Success e q) {j : Job u} {ℓ : Bool} (hf : C.Flash j ℓ e) (k) :
    Stamp e (C.terms j k).T (C.terms j k).hor (C.code.hor j q ℓ k) := by
  cases k with
  | none => exact hf
  | some k => exact (h (C.code.row k).i).scale _

lemma Rated.flash (r : C.Rated p) (h : ∀ i, C.L i ≤ K) (j : Job u) (ℓ : Bool) :
    Often K (u.X ^ 40)⁻¹ (C.Flash j ℓ (p:=p)) :=
  (r (.inr j) ℓ).mono (h _)

lemma Rated.success (r : C.Rated p) (h : ∀ i, C.L i ≤ K) (hg : grid u.D ≤ Defined E K) :
    ∃ q : VPlace K p → Fin u.d → u.Γ,
      Often K (1 - (u.P ^ 100)⁻¹) (fun e => C.Success e (q (VPlace.mk (padRes K e)))) := by
  choose q hq using fun (v : VPlace K p) i =>
    place_choice ((C.defined (.inl i)).mono (h _)) hg v
  have f (i) : Often K (1 - (u.P ^ 200)⁻¹)
      (fun e : Pad p => ∃ y : u.Γ, Stamp e (C.twist (.inl i)) (C.point (.inl i)) y) :=
    Often.mono (r (.inl i)) (h _)
  refine ⟨q, (every f).imp (sub_le_sub le_rfl ?_) (fun e he i => hq _ i e rfl (he i))⟩
  rw [Fintype.card_fin]
  money only

end Catalog
end OAI.NumberTheory.ShaFiniteness.Spec
