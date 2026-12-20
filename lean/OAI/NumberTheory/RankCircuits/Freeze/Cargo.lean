/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.Wind
public import OAI.NumberTheory.RankCircuits.Freeze.Freight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square HX

set_option synthInstance.maxSize 4096

variable {z : Archive} {s : Slot} {r : ℝˢ}

theorem Signal.nonnegative {u : Swarm z} (h : Signal r u) : 0 ≤ r := by
  have k : Nonempty z.k.Gal := by standardize; exact ⟨1⟩
  exact (h k.some (Classical.ofNonempty)).nonneg

theorem bill_ne (E : EC.Env) : bill E ≠ 0 := by
  have p := denom_pos E; standardize with p; exact Nat.cast_ne_zero.mpr p.ne'

theorem bill_ok (z : Archive) : z.main.OK (z.main.scalar (bill z.E)) :=
  z.main.ok_scalar (bill_whole _)

theorem bill_light (z : Archive) :
    z.main.ht (z.main.scalar (bill z.E)) ≤ₐ[z.main.u.v] 0 := by
  apply AlmostLE.trans (.of_le (z.main.ht_scalar _))
  rw [z.main_n,pencilWidthN_cast]
  trop [bill_home z.E]

theorem bill_cheap (z : Archive) : z.main.Cheap (z.main.scalar (bill z.E)) := by
  trop [bill_light z, z.main.price_le (bill_ok z)]


open Station

theorem Signal.freight [PlaceAPI] (T : Torch z) (hs : s.Mod z.main.u)
    {u : Swarm z} (h : Signal r u) (hr : r ≤ Q 100000000) :
    z.main.Freight s (T.cold s u).hom (z.main.frostFee s + r*s.nu) := by
  have saf := h.safe hr
  have nn := h.nonnegative
  apply Freight.denom hs (bill_ok z) (bill_ne _) (bill_light z)
  have ls : z.main.Live s := by trop
  rw [T.cold_hom ls saf, ← z.main.br_smul ls (bill_cheap z) (saf.cheap T)]
  exact Freight.br hs (h.cleared_ok T) nn (by trop) (by trop [h.cleared_ht T])

theorem Signal.freight_uniform (T : Torch z) (hs : s.Mod z.main.u)
    {v : Vibe z} (h : Signal r (uniform v)) (hr : r ≤ Q 100000000) :
    z.main.Freight s (T.cold s (uniform v)).hom (r*s.nu) := by
  have saf := h.safe hr
  have nn := h.nonnegative
  apply Freight.denom hs (bill_ok z) (bill_ne _) (bill_light z)
  have ls : z.main.Live s := by trop
  rw [T.cold_hom ls saf, ← z.main.br_smul ls (bill_cheap z) (saf.cheap T)]
  have e : bill z.E • T.branch (uniform v) =
      z.main.vert (bill z.E • T.vertical v) := by
    rw [T.branch_uniform]
    standardize; rfl
  have ok := h.cleared_ok T
  have ht := h.cleared_ht T
  rw [e,z.main.okB_vert] at ok
  rw [e,z.main.htB_vert] at ht
  rw [e]
  exact Freight.ver hs ok nn (by trop) (by trop)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze

namespace OAI.NumberTheory.RankCircuits.Square.Station.Freight
open NSA

set_option synthInstance.maxSize 4096

variable {z : Station} {s : Slot} {a b : (z.X s).Aut} {c d : ℝˢ}

theorem inverse (h : z.Freight s a.hom c) : z.Freight s a⁻¹.hom c :=
  h.inv a.bijective

theorem mul (k : z.Freight s b.hom d) (h : z.Freight s a.hom c) :
    z.Freight s (b*a).hom (c+d) :=
  k.comp h

end OAI.NumberTheory.RankCircuits.Square.Station.Freight
