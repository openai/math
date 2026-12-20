/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Sign
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Draw

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}

lemma rim_anti {j k} (l : j ≤ k) : z.rim (p := p) k ≤ z.rim j :=
  z.raise_mono (z.wall_anti l le_rfl)
lemma tailstock_rim (j) : z.tailstock (p := p) ≤ z.rim j :=
  z.raise_mono le_sup_right
lemma rim_stock (j) : z.rim (p := p) j ≤ z.stock :=
  z.raise_mono (z.wall_earth ..)

end Boat

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

/-- General renderer into digit strip y via r. -/
def exposeDigit (p) (x y) (r : z.Pen p) : z.Vy x p ⟶ₕ z.Vy y p :=
  render (z.Strip x ∧ z.Strip y) (z.stageY p x) (z.stageY p y)
    z.tailstock z.stock (z.rim (z.step p y)) z.stock r
    (fun h hp => ⟨z.master_fitsY hp h.1, z.model_stageY (z.step_digits hp h.2)⟩)

/-- Digit cut by identity pen. -/
def snip (p) (x y) : z.Vy x p ⟶ₕ z.Vy y p := z.exposeDigit p x y 1

@[legal] theorem legal_exposeDigit : Legal z.exposeDigit := by unfold exposeDigit; legal
@[legal] theorem legal_snip : Legal z.snip := by unfold snip; legal

lemma sign_exposeDigit {r : z.Pen p} (hx : z.Strip x) (h : z.Digits p j y)
    (low : r.Sends z.tailstock z.tailstock) (high : r.Sends z.stock z.stock) :
    Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r) (z.rim j) r := by
  have std : Paints (z.stageY p x) (z.stageY p y) (z.exposeDigit p x y r)
      (z.rim (z.step p y)) r :=
    paints_render ⟨hx,h.strip⟩ h.hp (low.to (z.tailstock_rim _)) high
  rcases le_total j (z.step p y) with l|l
  · exact std.mono (z.rim_anti l)
  have c : CanDraw (z.stageY p x) (z.stageY p y)
      z.tailstock z.stock (z.rim j) z.stock r :=
    ⟨z.master_fitsY h.hp hx,z.model_stageY h,low.to (z.tailstock_rim _),high⟩
  rw [std.eq (c.paints.mono (z.rim_anti l)) (z.model_stageY (z.step_digits h.hp h.strip)).fits]
  exact c.paints

lemma sign_snip (hx : z.Strip x) (h : z.Digits p j y) :
    Paints (p := p) (z.stageY p x) (z.stageY p y) (z.snip p x y) (z.rim j) 1 :=
  z.sign_exposeDigit hx h (Rod.sends_one.mpr le_rfl) (Rod.sends_one.mpr le_rfl)

lemma snip_iy (hp : z.Has p) (hx : z.Width x) (hy : z.Width y) (l : x ≤ₐ[z.G.v] y) :
    (z.snip p y x).comp (z.vy p x y 1) = Hom.id _ := by
  have h := z.step_digits hp hx.strip
  have m := z.model_stageY h
  exact ((z.sign_snip hy.strip h).comp (z.sign_iy hp (hx.pass hy (z.sharp_eq.symm ▸ l)))
    (Rod.sends_one.mpr (z.tailstock_rim _))).eq_same m.paints_id m.fits
    (by rw [one_mul]; exact z.nib_one)

lemma snip_comp (hp : z.Has p) (hx : z.Strip x) (hy : z.Strip y) (hw : z.Strip w)
    (l : x ≤ₐ[z.G.v] y) :
    (z.snip p y x).comp (z.snip p w y) = z.snip p w x := by
  have j := z.step_digits hp hy
  have i := (z.step_digits hp hx).min j l
  exact ((z.sign_snip hy i).comp (z.sign_snip hw j)
    (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).eq_same (z.sign_snip hw i)
    (z.model_stageY i).fits (one_mul _)

lemma pass_pow {e : ℕˢ} (hx : z.Width x) (hy : z.Width y)
    (l : x + z.fare p e ≤ₐ[z.G.v] y) :
    z.Pass x y (z.powMat p e) := by
  constructor <;> first | assumption | exact z.ok_powMat p e | rw [z.sharp_eq]; trop [z.ht_powMat p e]

omit [PrismAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Digits.clip {z : Params} (h : z.Digits p j x)
    {e : ℕˢ} (l : x ≤ₐ[z.G.v] z.fare p e) : z.Digits p (Min.min j e) x := by
  rcases le_total j e with a|a
  · rwa [min_eq_left a]
  rw [min_eq_right a]
  have := (z.fare_nat_le (p := p)).mpr a
  exact ⟨h.hp,h.strip,by trop [h.approx]⟩

lemma snip_shift_zero (hp : z.Has p) {e : ℕˢ} (hx : z.Width x) (hy : z.Width y)
    (l : x + z.fare p e ≤ₐ[z.G.v] y) (hw : z.Width w) (small : w ≤ₐ[z.G.v] z.fare p e) :
    (z.snip p y w).comp (z.vy p x y (z.powMat p e)) = 0 := by
  have i := (z.step_digits hp hw.strip).clip small
  have m := z.model_stageY i
  have t := (z.sign_snip hy.strip i).comp (z.sign_iy hp (z.pass_pow hx hy l))
    (Rod.sends_one.mpr (z.tailstock_rim _))
  rw [one_mul] at t
  refine t.eq_of (m.paints_zero _) (z.master_fitsY hp hx.strip) m.fits ?_
  suffices s : (z.nib (p := p) (z.powMat p e)).Sends z.stock
      (z.rim (min (z.step p w) e)) from
    s.sub (fun _ _ _ => by rw [Rod.zero_hit]; simp)
  refine z.raise_send (z.nib_sea (z.ok_powMat p e)) ?_
  rw [z.nib_p, ← Rod.send_iff]
  exact (z.ballast_anti (by standardize; exact_mod_cast min_le_right _ _) _).trans le_sup_left

end Boat
end OAI.NumberTheory.RankCircuits.Square
