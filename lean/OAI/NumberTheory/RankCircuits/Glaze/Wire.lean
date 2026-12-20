module
-- OAI.NumberTheory.EllipticRank changes: using the station's grid.
public import OAI.NumberTheory.RankCircuits.Glaze.Scope
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX Glaze
set_option synthInstance.maxSize 4096
variable (z : Station)

abbrev strut := z.grid.strut

@[legal] theorem legal_strut : Legal z.strut := z.grid.legal_strut

lemma strut_mul (M N : z.intGrid) :
    z.strut (M*N) = (z.strut M).comp (z.strut N) :=
  z.grid.strut_mul ..

lemma strut_one : z.strut 1 = Knobs.id _ := z.grid.strut_one

lemma strut_sub (M N : z.intGrid) :
    z.strut (M-N) = z.strut M - z.strut N := z.grid.strut_sub ..

lemma strut_zero : z.strut 0 = 0 := z.grid.strut_zero

abbrev rung := z.grid.slide

lemma rung_track (d : ℕˢ) : z.rung d = z.track (z.natMat d) := z.grid.slide_track _

lemma strut_smul (d : ℕˢ) (M : z.intGrid) : z.strut (d • M) = (z.rung d).comp (z.strut M) :=
  z.grid.strut_smul ..

lemma rung_eq (d : ℕˢ) : z.rung d = z.strut (d • 1) := rfl

lemma rung_comm (d : ℕˢ) (M : z.intGrid) :
    (z.rung d).comp (z.strut M) = (z.strut M).comp (z.rung d) :=
  (z.strut_smul d M).symm.trans (z.grid.strut_smul' ..)

variable {z} {x y u : ℝˢ} {M : z.intGrid}

lemma image_strut (h : z.Scoped u (z.gloss M))
    (hx : z.Width x) (hy : z.Width y) (s : x + u / z.n ≤ₐ[z.sharp.v] y) :
    (z.v x).image (z.strut M) ≤ z.v y :=
  z.grid.image_strut h hx hy s

namespace Scope
variable {p : z.Scope} {o : Obs z.G}
lemma reduce_width (r : p.Reads o) {e : ℝˢ} (hx : z.Width x)
    (ee : 0 ≤ e) (t : e ≺ₐ[o.q.v] p.w) : z.v (x+e) ⊆[o] z.v x := by
  have hy : z.Width (x+e) := by trop
  rw [Zone.leAt_iff_vanish, Zone.leak, inf_of_le_right (z.v_mono hx hy (by trop)),
    z.dim_v hx, z.dim_v hy]
  rtrop

lemma strut_over (r : p.Reads o) (h : z.Scoped u (z.gloss M))
    (hx : z.Width x) (hy : z.Width y) {e : ℝˢ}
    (ee : 0 ≤ e) (t : e ≺ₐ[o.q.v] p.w) (s : x + u / z.n ≤ₐ[z.sharp.v] y + e)
    {a : z.C.Pin o z.w} (ha : a ∈ₕ z.v x) : z.C.act (z.strut M) a ∈ₕ z.v y :=
  reduce_width r hy ee t (image_strut h hx (by trop) s (Zone.act_mem_image _ ha))

lemma strut_over_same (r : p.Reads o) (h : z.Scoped u (z.gloss M))
    (nu : 0 ≤ u) (t : u ≺ₐ[o.q.v] p.pay)
    {a : z.C.Pin o z.w} (ha : a ∈ₕ z.v p.w) : z.C.act (z.strut M) a ∈ₕ z.v p.w :=
  strut_over r h p.width p.width (e := u / z.n) (by trop) (by trop) (by trop) ha

lemma strut_over_double (r : p.Reads o) (h : z.Scoped (hlog p.radix + u) (z.gloss M))
    (nu : 0 ≤ u) (t : u ≺ₐ[o.q.v] p.pay)
    {a : z.C.Pin o z.w} (ha : a ∈ₕ z.v p.w) : z.C.act (z.strut M) a ∈ₕ z.v (p.w+p.w) := by
  refine strut_over r h p.width (by trop) (e := u / z.n) (by trop) (by trop) ?_ ha
  rw [add_div]; trop [p.radix_fine]

lemma snap_over (r : p.Reads o) {A} (h : p.Tender o A)
    {a : z.C.Pin o z.w} (ha : a ∈ₕ z.v p.w) :
    z.C.act (z.strut (p.snap A)) a ∈ₕ z.v (p.w+p.w) := by
  obtain ⟨_,_,_,g⟩ := h
  have f := p.snapcost g
  rw [add_assoc] at f
  exact strut_over_double r f (by trop) (by trop) ha

lemma snap_image {A} (h : p.Focused A) :
    (z.v p.w).image (z.strut (p.snap A)) ≤ z.v (p.w+(p.w+p.w)) := by
  refine image_strut (p.snapcost h) p.width (by trop) ?_
  have q : p.pay / 2 / z.n = p.w / 2 := by
    rw [pay,div_right_comm,mul_div_cancel_left₀ _ (by trop)]
  rw [add_div,add_div,q]
  trop [p.radix_fine]

end Scope
end OAI.NumberTheory.RankCircuits.Square.Station
