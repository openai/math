/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Arc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

section
open HX.Obj
variable {G : Scale} {σ : Sig G} {C : HX G σ} {X Y Z : C.Obj}

lemma tide_cost {f : X ⟶ₕ Z} {g : Y ⟶ₕ Z} {a : X ⟶ₕ X} {b : Y ⟶ₕ Y}
    {i : X ⟶ₕ Y} {r : Y ⟶ₕ X}
    (split : r.comp i = Hom.id _) (arc : r.comp b = a.comp r)
    (extends' : g.comp i = f) (full : (g.comp b).Surjective) :
    Z.dim - (f.comp a).rank ≤ Y.dim - X.dim := by
  have si {o} (x : X.El o) : r (i x) = x := by simpa using Hom.congr split x
  have decomp : (g.image r.ker) ⊔ (f.comp a).range = ⊤ := by
    refine top_unique (fun _ z _ => Sub.mem_sup.mpr ?_)
    obtain ⟨y,rfl⟩ := full z
    have k : b y - i (a (r y)) ∈ₕ r.ker := by
      simpa [Hom.mem_ker,si,sub_eq_zero] using Hom.congr arc y
    exact ⟨_,Hom.mem_image.mpr ⟨_,k,rfl⟩,_,(f.comp a).apply_mem_range (r y),
      by rw [← extends']; simp⟩
  have m := Sub.dim_inf_add_sup (g.image r.ker) (f.comp a).range
  have rk : r.Surjective := by intro _ x; exact ⟨_,si x⟩
  have d := r.dim_ker_add_range
  rw [decomp,Sub.dim_top] at m
  rw [rk.range,Sub.dim_top] at d
  unfold Hom.rank
  linarith [(g.image r.ker ⊓ (f.comp a).range).dim_nonneg,g.dim_image_le r.ker]

end

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

lemma tide {Y : z.H.Obj} {f : z.Vy x p ⟶ₕ Y} {a b : ℝˢ}
    (hp : z.Has p) (hx : z.Width x)
    (h : ∀ y, z.Width y → z.G.res x < z.G.res y →
      ∃ g : z.Vy y p ⟶ₕ Y, g.comp (z.vy p x y 1) = f ∧ (g.comp (z.lunar p y a b)).Surjective) :
    (f.comp (z.lunar p x a b)).Surjective := by
  rw [Hom.surjective_iff_dim_le_rank]
  by_contra! e
  let r := (f.comp (z.lunar p x a b)).rank
  change r < Y.dim at e
  obtain ⟨d,pos,sm,gap⟩ : ∃ d, 0 < d ∧ d ≤ 1 ∧ (z.B*z.unit)*d < Y.dim - r := by
    exact ⟨min 1 ((Y.dim-r)/(2*(z.B*z.unit))), by cash [z.B_pos,z.unit_pos], min_le_left .., by cash [z.B_pos,z.unit_pos]⟩
  let y := x + d.val
  have hy : z.Width y := by unfold y; rtrop
  have eq : z.G.res y = z.G.res x + d := by unfold y; rtrop
  obtain ⟨g,comm,surj⟩ := h y hy (by linarith)

  have l : x ≤ₐ[z.G.v] y := by rtrop
  have k := tide_cost (z.snip_iy hp hx hy l) (z.snip_lunar hp hx.strip hy.strip l a b) comm surj
  rw [(z.free_Vy' hp y).dim,(z.free_Vy' hp x).dim,z.dim_strip hx.strip,z.dim_strip hy.strip,
    eq,mul_add,mul_add] at k
  unfold r at gap; linarith

end Boat
end OAI.NumberTheory.RankCircuits.Square
