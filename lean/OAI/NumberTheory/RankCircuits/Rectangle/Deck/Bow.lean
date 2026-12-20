/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.BowGrid
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints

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

lemma Paints.range_dim {f : X.obj ⟶ₕ Y.obj} {r : z.Pen p}
    (h : Paints X Y f N r)
    (source : Model X K L) (target : Model Y N P)
    (low : r.Sends K N) (high : r.Sends L P) :
    (f.range.dim / z.unit).val =ₐ[z.G.v] z.vol N (r.send L) := by
  rw [← z.vol_sup]
  exact target.dim (h.range source target low high) le_sup_left (sup_le target.le high.send)

variable {a b c d : ℝˢ} {f g : X.obj ⟶ₕ X.obj}
namespace Paints

lemma bow_comp {g : Y.obj ⟶ₕ X.obj} {r}
    (h : Paints X X f K (z.bow a b)) (k : Paints Y X g K r) :
    Paints Y X (f.comp g) K (z.bow a b * r) :=
  h.comp k (z.bow_sends ..)

lemma bow_zero (h : Paints X X f K (z.bow a a)) (s : Fits X K L) : f = 0 :=
  h.eq_same (s.paints_zero X) s (z.bow_zero a)

lemma bow_mono (h : Paints X X f K (z.bow a b)) (k : Paints X X g K (z.bow c d))
    (s : Fits X K L) (l : a ≤ c) (u : d ≤ b) :
    f.comp g = g :=
  (h.bow_comp k).eq_same k s (z.bow_mono l u)

lemma bow_proj (h : Paints X X f K (z.bow a b)) (s : Fits X K L) :
    f.Projector := h.bow_mono h s le_rfl le_rfl

lemma bow_comm {r : z.Pen p} {g : Y.obj ⟶ₕ Y.obj} {t : Y.obj ⟶ₕ X.obj}
    (h : Paints X X f K (z.bow a b)) (k : Paints Y Y g N (z.bow a b))
    (e : Paints Y X t K r) (s : Fits X K L) (low : r.Sends N K) :
    f.comp t = t.comp g :=
  (h.bow_comp e).eq_same (e.comp k low) s (z.bow_comm ..)

lemma bow_dim (h : Paints X X f K (z.bow a b)) (m : Model X K L)
    (ha : 0 < a) (l : a ≤ b) (u : b ≤ a*p.num) (md : z.G.Mod d)
    (on : ∀ c ∈ z.fog a b, z.density K L c =ₐ[z.G.v] d) :
    (f.range.dim / z.unit).val =ₐ[z.G.v] d * hlog (b/a) := by
  refine (h.range_dim m m (z.bow_sends ..) (z.bow_sends ..)).trans
    (z.integrate_shade m.hp ha l u md _ (by standardize; exact ⟨_, fun _ => rfl⟩) ?_ ?_)
  · intro c hc; rw [bow,z.density_prune_on _ _ hc]; exact on c hc
  · intro c hc; rw [bow,z.density_prune_off _ _ hc]; trop

end Paints

end Boat
end OAI.NumberTheory.RankCircuits.Square
