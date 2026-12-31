module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Challenge.TokenPocket
public import OAI.NumberTheory.Langlands.WeightMonodromy.PackLaw

import OAI.NumberTheory.Langlands.WeightMonodromy.Helpers
import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.MeshBasic
import OAI.NumberTheory.Langlands.FinPlace.PrimeWeight
import OAI.NumberTheory.Langlands.Layout.Align

/-!
# Mooring at a pier

Fix the restriction request, broad board and layouts in a diagram.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier

open Restr Sparse Incidence

variable {c : Challenge} {t : ℕ} (p : Pier c t)

/-- Request ordinary comparisons far enough and one visible chamber. -/
def req : Request p.K p.K where
  le := le_rfl
  primes := insert p.place.p (need p.K p.T)
  coords := ∅
  anchor := p.anchor

def v : p.req.V :=
  ⟨p.place, (Request.mem_places ..).mpr (Finset.mem_insert_self ..)⟩

lemma addr : p.req.world.addr p.v = none := by
  simp [Request.world, Request.addr, req]

lemma req_place : p.req.place p.v = p.place :=
  p.K.below_visible _ _ le_rfl

lemma Ok.setup {p : Pier c t} (h : p.Ok) : Setup p.req p.T p.bad :=
  ⟨⟨h.large, h.unram_anchor⟩, h.anchor, Finset.subset_insert ..,
    h.unram, h.bad_anchor, h.bad_card⟩

open Classical in
def post : Station p.req.A := ⟨p.H, Pi.single none p.H, 0⟩

lemma width_post : width p.post.x = p.H := by
  classical
  simp [post, width]

lemma height_pos : 0 < p.req.height p.v := p.req.height_pos p.v

def W₀ : PosReal := ⟨p.req.height p.v, p.height_pos⟩

lemma divide : ∃ n : ℕ, p.W₀.val = p.W₁.val * n := by
  refine ⟨p.denom.val * (FinPlace.placesOver p.K p.place.p).card, ?_⟩
  change p.place.toPlace.weight⁻¹ = (p.denom.val : ℝ)⁻¹ * _
  rw [FinPlace.weight_eq_inv_card, inv_inv, Nat.cast_mul,
    inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr p.denom.property.ne')]

lemma W₁_le : p.W₁.val ≤ p.W₀.val := by
  obtain ⟨n, hn⟩ := p.divide
  have h0 := p.W₀.property
  rw [hn] at h0 ⊢
  cases n
  · simp at h0
  · exact le_mul_of_one_le_right p.W₁.2.le (Nat.one_le_cast.mpr (by omega))

/-- The low layout label at an axis. -/
abbrev numeraire (c : Challenge) (k : c.C.Ax) : AbsGal c.P.F :=
  (c.redSide.basis k)⁻¹

abbrev Key (k : c.C.Ax) : Type := Label p.le (p.coarse (numeraire c k))

variable {p} (hp : p.Ok)

/-- Choose for this layout the hidden-token plans on each low label. -/
def Ok.coin (hp : p.Ok) {k} (a : p.Key k) : c.Coin k where
  u := p.low (numeraire c k) a
  prim i := by
    rw [hp.low]
    simp [Sheet.low, numeraire, Sheet.a_basis, Pi.single_apply]

variable {C : Ac.{0}} (p) (D : Diagram C p.req.V p.req.A p.K.G)

abbrev host (w : PosReal) : C :=
  (D.loc p.v).slab p.post.x (p.req.base p.v) (p.req.base p.v + w)

variable [Abel C] [Measured C]

def high (w : PosReal) (θ : Harbor c.P) : Layout (p.host D w) p.B :=
  ((D.loc p.v).slotLayout p.post (p.mesh θ) _ _).map (p.slot θ).symm

structure Moored : Prop extends p.Ok where
  tick : 0 < t
  valid : D.Valid p.req.world
  wild : (D.loc p.v).Wild p.req.world p.v (p.req.place p.v).phaseData (p.req.world.n p.v)
  service : Service p.req D p.T p.bad p.v

variable {p D}

namespace Moored

variable (h : p.Moored D)

include h

lemma one_T : 1 ≤ p.T := (Nat.one_le_cast.mpr h.tick).trans h.T

lemma H_pos : 0 < p.H := zero_lt_one.trans_le (h.size.one_le_H h.one_T)

lemma post_ok : p.post.Ok p.req.world p.v :=
  ⟨h.H_pos.le, p.width_post, by rw [World.hub, p.addr]; rfl⟩

lemma total : p.B.total = 1 := by
  obtain ⟨_, _, hs⟩ := h.sheet default
  rw [← mul_right_inj' h.H_pos.ne', Shares.total, Finset.mul_sum]
  simp_rw [← (h.tracks default).mass]
  rw [Equiv.sum_comp, hs.good.sum_highMass, mul_one]

lemma host_len (w) :
    len C (p.host D w) = p.req.world.n p.v * (w : ℝ) * p.H := by
  rw [host, ((h.valid.basic _).slab (p.width_post.symm ▸ h.H_pos.le)).len
    (le_add_of_nonneg_right w.property.le), add_sub_cancel_left, width_post]
  ring

lemma host_pos (w) : 0 < len C (p.host D w) := by
  rw [h.host_len]
  exact mul_pos (mul_pos p.v.val.toPlace.weight_pos w.property) h.H_pos

lemma host_len₀ : len C (p.host D p.W₀) = p.H :=
  (h.valid.len_board p.v (p.width_post.symm ▸ h.H_pos.le)).trans p.width_post

lemma pack [PackingAPI] (θ : Harbor c.P) (w : PosReal) :
    (D.loc p.v).Packs (p.req.world.n p.v) p.post (p.mesh θ) p.place.phaseData
      (p.req.base p.v) (p.req.base p.v + w) := by
  have hall := PackingAPI.packsAll (h.valid.sheetBase h.wild) h.post_ok
  rw [p.req_place] at hall
  obtain ⟨_, _, hs⟩ := h.sheet θ
  exact hall.packs hs (le_add_of_nonneg_right w.property.le)

lemma high_defect [PackingAPI] (θ : Harbor c.P) (w : PosReal)
    (hw : p.W₁.val ≤ w.val * (2 ^ (t ^ 30) * (c.P.Q : ℝ) ^ θ.j)) :
    (p.high D w θ).defect (len C) ≤ len C (p.host D w) / t := by
  rw [high, Layout.defect_map]
  apply ((h.pack θ w).slot_defect (h.contact θ)).trans
  rw [div_eq_mul_one_div _ (t : ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.fee θ w hw) (h.host_pos _).le)
  apply le_of_eq
  rw [h.host_len, show p.post.H = p.H from rfl]
  have := w.property
  field_simp

lemma works {θ : Harbor c.P} (hθ : θ.j ≤ c.J t) :
    Works p.req D p.bad p.v p.T p.M p.le le_rfl p.post (p.mesh θ) := by
  obtain ⟨_, _, hs⟩ := h.sheet θ
  exact h.service p.le le_rfl h.lowOrder h.cost h.post_ok h.size
    (by rw [p.req_place]; exact hs) (h.fits θ hθ)
    (by rw [p.req_place]; exact fun g hg => (h.contact θ g hg).trans h.budget) (saturated_refl _)

/-- Each axis uses one low layout, common to all harbors. -/
lemma low_exists (k : c.C.Ax) :
    ∃ L : Layout (p.host D p.W₀) (p.Key k),
      L.defect (len C) ≤ len C (p.host D p.W₀) / t ∧
      ∀ θ : Harbor c.P, θ.j ≤ c.J t →
      L.Stitch (len C) (p.high D p.W₀ θ)
        (fun a m => c.Reach t θ.j (h.toOk.coin a).u (p.label θ m))
        (len C (p.host D p.W₀) / t) := by
  rw [h.host_len₀]
  obtain ⟨L, hL⟩ := (h.works (θ := ⟨1,0,1⟩) (Nat.zero_le _)).low (p.coarse (numeraire c k))
  have ht : 0 < (t : ℝ) := Nat.cast_pos.mpr h.tick
  have het : p.H / p.T ≤ p.H / t := div_le_div_of_nonneg_left h.H_pos.le ht h.T
  refine ⟨L, ?_, fun θ hθ => ?_⟩
  · apply hL.defect.trans
    rw [p.width_post]
    exact div_le_div_of_nonneg_left h.H_pos.le ht (h.T.trans (le_self_pow₀ h.one_T (by decide)))
  · have gr : Groups (K₁ := p.K) le_rfl (p.mesh θ) (p.slot θ).symm :=
      fun _ _ hs he => congrArg _ (groups_refl _ _ _ hs he)
    have st := (h.works hθ).stitch hL gr ∅
    rw [fee_empty] at st
    obtain ⟨E,e,a,m,N,hE,hd,h₁,h₂⟩ := st
    refine ⟨E,e,a,m,N, fun i => ?_, hd.trans het, h₁.mono het, h₂.mono het⟩
    obtain ⟨j,hj,hj'⟩ := hE i
    exact h.reach θ _ _ _ (by rw [← hj, Equiv.apply_symm_apply]; exact hj')

end Moored

end OAI.NumberTheory.Langlands.WeightMonodromy.Period.Pier
