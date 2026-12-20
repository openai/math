/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
import OAI.NumberTheory.RankCircuits.NSA.Range
public import OAI.NumberTheory.RankCircuits.Pas.Delta.Measure

/-!
# Convex VL leakage

Private invariant. For stable cuts, the unnormalized leakage of
VL projection is midpoint-convex in depth through working precision.
Thus relative leakage rises. Uses legal selection on an interval,
like HX/BarDepth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Pas
set_option synthInstance.maxSize 4096


namespace Room

variable {z : Station} {g : Scale} {s : Slot} {p : HPrime} {e i : ℕˢ}
  (h : z.Room g s p e)

attribute [local trop_trigger hintCast] hintCast_hnatCast

include h

lemma mono (ie : i ≤ e) : z.Room g s p i :=
  h.atDepth (by trop [(z.fare_mono p i e).mpr (by standardize with ie; omega)])

lemma fare_nonneg : 0 ≤ z.G.res (z.fare p e) := by rtrop
lemma fare_mod : z.G.res (z.fare p e) ≼ₐ[z.G.res g.v] 1 := by rtrop


lemma fare_add (hi : z.Room g s p i) :
    z.G.res (z.fare p (e+i : ℕˢ)) = z.G.res (z.fare p e) + z.G.res (z.fare p i) := by
  rw [show ((e+i : ℕˢ) : ℤˢ) = e+i by standardize; omega, z.fare_add]
  exact Scale.res_add (h.mf.mono (by trop)) (hi.mf.mono (by trop))

omit h in
/-- Maximum principle for legal midpoint convex discrepancies. -/
private lemma maximum {G : Scale} (K : G.R) (f : ℕˢ → G.R) (lf : Legal f)
    (size : (e : ℝˢ) ≼ₐ[horizonH] 1)
    (mid : ∀ a d : ℕˢ, d+(d+a) ≤ e →
      f (d+a) + f (d+a) ≤ₐ[K] f a + f (d+(d+a)))
    (l : f 0 ≤ₐ[K] 0) (r : f e ≤ₐ[K] 0) (ie : i ≤ e) :
    f i ≤ₐ[K] 0 := by
  obtain ⟨x,hx,h⟩ := lf.maxNat size
  apply (AlmostLE.of_le (h i ie)).trans
  by_cases a : x+x ≤ e
  · have t := mid 0 x (by rwa [add_zero])
    rw [add_zero] at t
    trop only [l,t,h _ a]
  · obtain ⟨b,d,bx,u,v⟩ : ∃ b d, b ≤ e ∧ d+b=x ∧ d+x=e := by
      standardize with hx a; exact ⟨x+x-e,e-x, by omega⟩
    have t := mid b d (by rw [u,v])
    rw [u,v] at t
    trop only [t,r,h b bx]

lemma ratio (f : ℕˢ → z.G.R) (lf : Legal f)
    (mid : ∀ a d : ℕˢ, d+(d+a) ≤ e →
      f (d+a) + f (d+a) ≤ₐ[z.G.res g.v] f a + f (d+(d+a)))
    (l : f 0 = 0) (ie : i ≤ e) :
    z.G.res (z.fare p e) * f i ≤ₐ[z.G.res g.v] z.G.res (z.fare p i) * f e := by
  let t (x : ℕˢ) := z.G.res (z.fare p x)
  let F (x : ℕˢ) :=
    t e * f x - z.G.res' (z.fare p (min x e : ℕˢ)) ((h.mono (min_le_right x e)).mf.mono (by trop)) * f e
  have eq (x) (xe : x ≤ e) : F x = t e * f x - t x * f e := by
    simp [F,t,Scale.res',min_eq_left xe]
  suffices F i ≤ₐ[z.G.res g.v] 0 by
    rw [eq i ie] at this
    unfold t at this
    trop only [this]
  refine maximum _ F (by unfold F; legal) (by trop) ?_ ?_ ?_ ie
  · intro a d ade
    obtain ⟨ae,de,me⟩ : a ≤ e ∧ d ≤ e ∧ d+a ≤ e := by standardize with ade; omega
    rw [eq _ me,eq _ ae,eq _ ade]

    have b := (mid a d ade).mul_left_nonneg h.fare_nonneg h.fare_mod
    unfold t
    rw [(h.mono de).fare_add (h.mono me), (h.mono de).fare_add (h.mono ae)]
    simp only [add_mul]
    rw [mul_add,mul_add] at b
    trop only [b]
  · have k : t 0 = 0 := by
      have r : z.fare p (0 : ℕˢ) = 0 := by standardize; simp
      simp only [t,r,Scale.res_zero]
    rw [eq _ (by standardize; omega),l,k,mul_zero,zero_mul,sub_self]
    trop only
  · rw [eq _ le_rfl,sub_self]; trop only

variable {U V : (z.X s).Sub}

local notation "P" => z.paint s p Mode.canon
local notation "φ" => z.powY s p Mode.canon
local notation "K(" x ")" => Hom.range (z.powY s p Mode.canon x)
local notation "τ(" x ")" => z.G.res (z.fare p (x : ℕˢ))
local notation "expG" => z.G.res g.v

private lemma shift (hi : z.Room g s p i) (u : z.Stable s g U) :
    ((φ i).image (P U)).leak (P U ⊔ K(e)) ≤ₐ[expG] 0 := by
  apply AlmostLE.trans (AlmostLE.of_le (Sub.leak_mono_left
    (hi.model.power (hi.mf.mono hi.gd) U) _))
  have l := (h.inclusion (u.scalar.pow hi.mf)).tiny
  rw [etch,etch,Hom.leak_image,Hom.preimage_image,vl_ker,sup_comm] at l
  rtrop only [l,h.gd]


local notation "H" => (z.Y s p Mode.canon)
local notation "etch_" => z.etch s p

private lemma chart (v : z.Stable s g V) :
    ((P U ⊔ P V) ⊔ K(e)).dim =ₐ[expG]
      (etch_ e U).leak (etch_ e V) +
      (H).dim - τ(e) * (z.G.res s.nu - (z.rad s).hl s V) := by
  have k := h.dim_etch v
  rw [dim_etch_eq] at k
  have t := h.dim_vault
  rw [← Sub.dim_top,← (z.vl_surjective s p e).range,Hom.range,
    Depth.dim_image_eq_leak,vl_ker,Sub.leak_eq,top_sup_eq,Sub.dim_top] at t
  rw [etch,etch,Depth.leak_image_split,vl_ker,
    (P U ⊔ P V).leak_eq,mul_sub]
  trop only [k,t]


lemma leak_ratio (ie : i ≤ e) (u : z.Stable s g U) (v : z.Stable s g V) :
    τ(e) * (etch_ i U).leak (etch_ i V) ≤ₐ[expG] τ(i) * (etch_ e U).leak (etch_ e V) := by
  refine h.ratio (fun i => (etch_ i U).leak (etch_ i V)) (by legal) ?_ ?_ ie
  · intro a d ade
    obtain ⟨ae,de,me⟩ : a ≤ e ∧ d ≤ e ∧ d+a ≤ e := by standardize with ade; omega
    have add b : (φ d).image K(b) = K(d+b) := by
      rw [h.model.add]
      exact (Hom.image_comp ..).symm
    have ma : K(d+a) ≤ K(a) := by
      rw [add_comm,h.model.add]
      simpa only [Hom.range,Hom.image_comp] using (φ a).image_le_range K(d)
    have k := Depth.dim_convex (φ d) _ _ _ ma (add a) (add (d+a)) (P U ⊔ P V)
    rw [Hom.image_sup] at k
    have r := h.mono ade
    have j := Sub.leak_sup_le ((φ d).image (P U)) ((φ d).image (P V))
      (P U ⊔ K(d+(d+a))) (P V ⊔ K(d+(d+a)))

    rw [sup_sup_sup_comm (P U),sup_idem] at j
    have m := (h.mono me).chart (U:=U) v
    have n := r.chart (U:=U) v
    rw [(h.mono de).fare_add (h.mono me), (h.mono de).fare_add (h.mono ae),add_mul,add_mul] at n
    rw [(h.mono de).fare_add (h.mono ae),add_mul] at m
    trop only [k,j,m,n,(h.mono ae).chart (U:=U) v,
      r.shift (h.mono de) u,r.shift (h.mono de) v]
  · have q : K(0) = ⊤ := by rw [h.model.zero]; ext; simp [hx_mem]
    rw [etch,etch,Depth.leak_image_split,vl_ker,q]
    simp

end Room
end OAI.NumberTheory.RankCircuits.Square.Station
