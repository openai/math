/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Stage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

open HX.Obj
variable {o : Obs z.G} {x y : z.Bit o}
variable {z} {X Y Z : z.Stage} {K L M N P Q : z.soil p}

/-- Subobject recognizes land N. -/
def Marks (X : z.Stage) (U : X.Sub) (N : z.soil p) :=
  ∀ ⦃o⦄ ⦃x : z.Bit o⦄ (hx : x ∈ₕ X.num), X.view x hx ∈ₕ U ↔ Hue (z.dyeHot p x) N

variable {U V : X.Sub}

namespace Marks
variable (h : Marks X U N)
include h

lemma zone (hx : x ∈ₕ X.num) : x ∈ₕ U.zone ↔ Hue (z.dyeHot p x) N :=
  Sub.view_mem.symm.trans (h hx)

lemma le (k : Marks X V M) (l : N ≤ M) : U ≤ V := by
  rintro _ _ ⟨x,hx,rfl⟩
  exact (k _).mpr (((h.zone (U.hi hx)).mp hx).mono l)

lemma eq (k : Marks X V N) : U = V := le_antisymm (h.le k le_rfl) (k.le h le_rfl)

lemma inf (k : Marks X V M) : Marks X (U ⊓ V) (N ⊓ M) := by
  intro _ x hx; rw [Sub.mem_inf,h hx,k hx,hue_inf]

end Marks

/-- Subobject realizing intermediate N. -/
def tile (X : z.Stage) (N : z.soil p) : X.Sub :=
  ⟨(X.num ⊓ z.hot N) ⊔ X.den,le_sup_right,sup_le inf_le_left X.le⟩

@[legal] lemma legal_tile : Legal (fun q W (N : z.soil q) => tile W N) := by unfold tile; legal

namespace Fits
variable (h : Fits X K L)
include h

lemma tile_zone (l : K ≤ N) : (tile X N).zone = X.num ⊓ z.hot N :=
  sup_of_le_left (by
    rw [← h.den]; exact inf_le_inf_left _ (z.hot_mono h.hp h.low l))

lemma marks (l : K ≤ N) : Marks X (tile X N) N := by
  intro _ x hx
  rw [Sub.view_mem,h.tile_zone l,Zone.mem_inf,and_iff_right hx]
  exact z.dyeHot_truth h.hp (h.low.trans l) (h.master hx)

lemma marks_top : Marks X ⊤ L := fun _ _ hx => iff_of_true Sub.mem_top (h.hue hx)
lemma marks_bot : Marks X ⊥ K := by
  rw [show (⊥ : X.Sub) = tile X K by
    rw [← Sub.zone_inj,h.tile_zone le_rfl,h.den]; rfl]
  exact h.marks le_rfl

lemma mark_zone (m : Marks X U N) (l : K ≤ N) :
    U.zone = X.num ⊓ z.hot N := by
  rw [m.eq (h.marks l),h.tile_zone l]

lemma sub (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Fits (X.sub U) K N where
  hp := h.hp
  low := h.low
  le := l
  cover := r.trans h.cover
  num := (h.mark_zone m l).le.trans inf_le_right
  den := by
    change U.zone ⊓ _ = _
    rw [h.mark_zone m l,inf_assoc,inf_of_le_right (z.hot_mono h.hp h.low l)]
    exact h.den

lemma quo (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Fits (X.quo U) N L where
  hp := h.hp
  low := h.low.trans l
  le := r
  cover := h.cover.trans (sup_le_sup_right l _)
  num := h.num
  den := (h.mark_zone m l).symm

end Fits

namespace Model
variable (h : Model X K L)
include h

lemma sub (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Model (X.sub U) K N := by
  refine ⟨h.fits.sub m l r, ?_⟩
  change U.zone ⊔ _ = _
  rw [h.mark_zone m l, sup_comm,
    ← sup_inf_assoc_of_le _ (z.hot_mono h.hp h.low l),
    sup_comm, h.fills, inf_of_le_right (z.hot_mono h.hp (h.low.trans l) r)]

lemma quo (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) : Model (X.quo U) N L := by
  refine ⟨h.fits.quo m l r, ?_⟩
  exact le_antisymm (sup_le h.num (z.hot_mono h.hp (h.low.trans l) r))
    (h.fills.ge.trans (sup_le_sup_left (z.hot_mono h.hp h.low l) _))

lemma dim (m : Marks X U N) (l : K ≤ N) (r : N ≤ L) :
    (U.dim / z.unit).val =ₐ[z.G.v] z.vol K N := (h.sub m l r).size

lemma leak (m : Marks X U N) (l : K ≤ N) (r : N ≤ L)
    (k : Marks X V M) (a : K ≤ M) :
    ((U.leak V) / z.unit).val =ₐ[z.G.v] z.vol M N := by
  have t := h.dim m l r
  have d := h.dim (k.inf m) (le_inf a l) (inf_le_right.trans r)
  rw [← z.vol_add (h.sub m l r).link (le_inf a l) inf_le_right,z.vol_inf] at t
  rw [Sub.leak,inf_comm,sub_div]
  rtrop only [t,d]

lemma mark_if (l : K ≤ N) (r : N ≤ L)
    (incl : U ≤ tile X N) (large : z.vol K N ≤ₐ[z.G.v] (U.dim / z.unit).val) :
    Marks X U N := by
  rw [Sub.eq_of_le_of_dim_ge incl (by apply (div_le_div_iff_of_pos_right z.unit_pos).mp; rtrop [h.dim (h.marks l) l r])]
  exact h.marks l

lemma sup (m : Marks X U N) (l : K ≤ N) (r : N ≤ L)
    (k : Marks X V M) (a : K ≤ M) (b : M ≤ L) :
    Marks X (U ⊔ V) (N ⊔ M) := by
  have c := l.trans (le_sup_left (b := M))
  refine h.mark_if c (sup_le r b)
    (sup_le (m.le (h.marks c) le_sup_left) (k.le (h.marks c) le_sup_right)) ?_
  have e := h.leak m l r k a
  rw [U.leak_eq,sub_div] at e
  rw [← z.vol_add (link_ground h.low c ((sup_le r b).trans h.cover)) a le_sup_right,
    sup_comm N, z.vol_sup]
  rtrop only [e,h.dim k a b]

end Model

end Boat
end OAI.NumberTheory.RankCircuits.Square
