/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Ballet.Seams
public import OAI.NumberTheory.RankCircuits.XTrop.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
set_option synthInstance.maxSize 4096

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {w : Curve C H t}
  {V : C.Obj} {V' : HPrime → H.Obj} {a : w.Bundle V V'}
variable {d : Recipe} {q : Strip} {ε : ℝˢ}
variable {p : Play d q ε V} {z : G.R} {m K : ℝ}


/-- Enough mass that volume unit equals volume. -/
def Wide (V : C.Obj) : Prop := G.res G.v⁻¹ ≤ V.dim

lemma Floor.wide (h : Floor t V ε) : Wide V := by
  unfold Wide
  rtrop [h.inv_dim,h.dim_pos]

lemma Floor.pair (h : Floor t V ε) : Floor t (V ×ₕ V) ε :=
 { pos := h.pos
   small := h.small
   inv := h.inv
   large := h.large
   dim_pos := by rw [Obj.dim_prod]; trop [h.dim_pos]
   dim := by rw [Obj.dim_prod]; trop [h.dim]
   inv_dim := by rw [Obj.dim_prod]; trop [h.inv_dim] }

lemma Wide.vol (h : Wide V) : V.volumeUnit = V.dim := V.volumeUnit_eq h

lemma Wide.mass (h : Wide V) : V.unitView.mass = 1 := V.mass_volView le_rfl h.vol

lemma Wide.pair (h : Wide V) : Wide (V ×ₕ V) :=
  show _ ≤ (V ×ₕ V).dim by rw [Obj.dim_prod]; exact le_add_of_le_of_nonneg h V.dim_nonneg

lemma Wide.double (h : Wide V) : (V ×ₕ V).volumeUnit = 2 * V.volumeUnit := by
  rw [h.pair.vol, h.vol, Obj.dim_prod, two_mul]

lemma Floor.res_pos (h : Floor t V ε) : 0 < G.res ε := by
  xrtrop [h.inv,h.pos,h.small]

lemma Floor.factor (h : Floor t V ε) :
    (V.volumeUnit)⁻¹ * (G.res ε)⁻¹ ≼ₐ[G.res t.h.v] 1 := by
  rw [h.wide.vol]
  xrtrop [h.inv,h.inv_dim,h.small]

structure Fit (p : Play d q ε V) (z : G.R) (K : ℝ) : Prop where
  small : ε ≼ 1
  large : QS 400000 < G
  wide : Wide V
  pack : p.Packs z
  angle : p.Angle K
  one : 1 ≤ K

structure Laws (p : Play d q ε V) (a : w.Bundle V V') (m K : ℝ) (z : G.R) : Prop where
  fit : Fit p z K
  floor : Floor t V ε
  mp : 0 < m
  quota : p.Quota a K
