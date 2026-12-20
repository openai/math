/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Vault
public import OAI.NumberTheory.RankCircuits.Lens.PaintVL

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
set_option synthInstance.maxSize 4096


/-- Context to work through g precision with vertical lengths. -/
@[trop_unfold] def Room (z : Station) (g : Scale) (s : Slot) (p : HPrime) (e : ℕˢ) :=
  g ≤ z.u ∧ s.Mod g ∧ z.Has p ∧ g.Mod p.log ∧ g.Mod (z.fare p e) ∧ BelowHorizon z.n

namespace Room

variable {z : Station} {g : Scale} {s : Slot} {p : HPrime} {e : ℕˢ}
  (h : z.Room g s p e)
include h

lemma gu : g ≤ z.u := h.1
lemma gd : g ≤ z.d := by trop
lemma sm : s.Mod g := h.2.1
lemma hp : z.Has p := h.2.2.1
lemma mp : g.Mod p.log := h.2.2.2.1
lemma mf : g.Mod (z.fare p e) := h.2.2.2.2.1
lemma live : z.Live s := by trop


lemma atDepth {i : ℕˢ} (m : g.Mod (z.fare p i)) :
    z.Room g s p i := ⟨h.gu,h.sm,h.hp,h.mp,m,h.2.2.2.2.2⟩


lemma model : VLModel z s p (s.t * p.log * Mode.canon.flag)
    (z.rad s) (z.ver s) (z.paint s p .canon) (z.radY s p .canon)
    (z.powY s p .canon) :=
  z.vlModel h.live h.hp z.valid_canon

variable {U V : (z.X s).Sub}

lemma dim_etch (u : z.Stable s g U) :
    (z.etch s p e U).dim =ₐ[z.G.res g.v]
      z.G.res (z.fare p e) * (z.rad s).hl s U := by
  rw [dim_etch_eq]
  have m : g.Mod U.dim.val := by
    rtrop only [h,(z.rad_sized h.live).dim,U.dim_nonneg,U.dim_le]
  have l := h.model.fee_stable h.gd h.sm (by unfold Mode.flag; split <;> trop) h.mf m u
  rtrop only [l,h.gd]


lemma leak_etch (u : z.Stable s g U) (v : z.Stable s g V) :
    (z.etch s p e U).leak (z.etch s p e V) ≤ₐ[z.G.res g.v]
      z.G.res (z.fare p e) * ((z.rad s).hl s (U ⊔ V) - (z.rad s).hl s V) := by
  rw [mul_sub]
  trop only [z.leak_etch_le s e h.hp U V, h.dim_etch (u.sup v), h.dim_etch v]

lemma dim_vault :
    (z.vault s p e).dim =ₐ[z.G.res g.v] z.G.res (z.fare p e) * z.G.res s.nu := by
  rw [← Sub.dim_top, ← z.etch_top s e h.hp]
  refine (h.dim_etch StableFor.top).trans ?_
  have w := (z.rad_sized h.live).hl_top (show s.Warm g z.G by trop)
  refine AlmostEq.mul_left ?_ (by rtrop only [h])
  rtrop only [w,h]


attribute [local trop_trigger hintCast] hintCast_hnatCast
lemma leak_contract (u : z.Stable s g U) (v : z.Stable s g V) :
    (z.etch s p e U).leak (z.etch s p e V) ≤ₐ[z.G.res g.v]
      (z.G.res (z.fare p e) * z.G.res s.a⁻¹) * U.leak V := by
  refine (h.leak_etch u v).trans (AlmostLE.of_le ?_)
  rw [mul_assoc, Sub.leak_eq]
  exact mul_le_mul_of_nonneg_left
    (h.model.cold.hl_slope_upper h.live.inRange le_sup_right) (by rtrop)

lemma gap_lower (u : z.Stable s g U) (v : z.Stable s g V) (le : U ≤ V) :
    (z.G.res (z.fare p e) * z.G.res s.b⁻¹) * (V.dim - U.dim) ≤ₐ[z.G.res g.v]
      (z.etch s p e V).dim - (z.etch s p e U).dim := by
  rw [mul_assoc]
  have a := mul_le_mul_of_nonneg_left (h.model.cold.hl_slope_lower h.live.inRange le)
    (show 0 ≤ z.G.res (z.fare p e) by rtrop)
  rw [mul_sub _ ((z.rad s).hl s V)] at a
  trop only [a,h.dim_etch u,h.dim_etch v]


lemma leak_coarse (U V : (z.X s).Sub) :
    (z.etch s p e U).leak (z.etch s p e V) ≤
      ((z.G.res (z.fare p e) + z.G.res (s.t * p.log * Mode.canon.flag)) * s.hrate z.G)
        * U.leak V := by
  refine (z.leak_etch_le s e h.hp U V).trans ?_
  rw [dim_etch_eq,dim_etch_eq]
  have f := h.model.fee_lipschitz (h.mf.mono h.gd) (U ⊔ V) V
  rwa [Sub.leak_eq (U ⊔ V), sup_assoc, sup_idem, ← Sub.leak_eq] at f

lemma inclusion (uv : U ⊆ₐ[g] V) :
    z.etch s p e U ⊆ₐ[g] z.etch s p e V := by
  rw [Sub.leAt_eye]
  have a := h.leak_coarse U V
  have f : g.Mod Mode.canon.flag := by unfold Mode.flag; split <;> trop
  rtrop only [h,a,f,uv.tiny, Sub.leak_nonneg (z.etch s p e U) (z.etch s p e V)]


lemma agree (uv : U ≡ₐ[g] V) : z.etch s p e U ≡ₐ[g] z.etch s p e V :=
  ⟨h.inclusion uv.1,h.inclusion uv.2⟩

end Room
end OAI.NumberTheory.RankCircuits.Square.Station
