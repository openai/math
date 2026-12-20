/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Film
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Cut
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Rainbow

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Params) {p : HPrime}

lemma density_inf (K L : z.soil p) (c) :
    z.density (K ⊓ L) L c = z.density K L c := by
  standardize
  simp [Atlas.len,len,rix_inf]

lemma density_pull (r : z.Pen p) (K L) (c) :
    z.density (r.pull K) L c = z.density K (r.send L) c := by
  standardize
  rw [Atlas.len,Atlas.len,Atlas.send_apply,Atlas.pull_apply,len,len,rix_comap]

lemma density_wind (a : z.Wind p) (K L) (c) :
    z.density (a ◃ K) (a ◃ L) c = z.density K L c := by
  rw [← a.send L,← density_pull,a.pull,a.inv]

lemma density_rim {x j} (h : z.Digits p j x) (c) :
    z.density (p := p) (z.rim j) z.stock c =ₐ[z.G.v] z.bar * (x / p.log) := by
  rw [rim,stock,← z.cross_6 h.bound,density_inf, ← density_sup, raise,
    ← sup_assoc,sup_of_le_left (z.sea_wall h.bound (by norm_num)),
    density_sup, ←density_inf,
    show (6:ℕˢ)=2+4 by norm_num,z.wall_cross,z.density_wind,z.wall_density,mul_comm]
  exact (z.beats_bar p c).mul h.runs (by trop [z.beats_bar p c])
    (by trop [h.hp,h.strip,h.runs])

end Params

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime} {x : ℝˢ}

variable {y w : ℝˢ} {j : ℕˢ}

/-- Frequency arc projection on middle section. -/
def lunar (p) (x a : ℝˢ) : RadialView (z.Vy x p) :=
  fun b => z.exposeDigit p x x (z.bow a b)

@[legal] lemma legal_lunar : Legal z.lunar := by unfold lunar; legal

lemma sign_lunar (h : z.Digits p j x) (a b) :
    Paints (z.stageY p x) (z.stageY p x) (z.lunar p x a b) (z.rim j) (z.bow (p := p) a b) :=
  z.sign_exposeDigit h.strip h (z.bow_sends ..) (z.bow_sends ..)

variable {a b : ℝˢ}

lemma lunar_rainbow (h : z.Digits p j x) (ha : 0 < a) :
    z.Rainbow (z.stageY p x) (z.rim (p := p) j) z.stock (z.lunar p x)
      (z.bar * (x/p.log)) a (a*p.num) where
  model := z.model_stageY h
  legal := by legal
  sign := z.sign_lunar h
  pos := ha
  le := le_mul_of_one_le_right ha.le (by trop)
  cap := le_rfl
  md := by trop [h.hp,h.strip]
  density c _ := z.density_rim h c
  total := by
    rw [mul_div_cancel_left₀ _ ha.ne',show hlog p.num = p.log by standardize; rfl,
      mul_comm]
    exact (z.model_stageY h).size.trans
      (z.vol_constant h.hp (by trop [h.hp,h.strip]) (z.density_rim h))

lemma free_projector {G : Scale} {σ : Sig G} {C : HX G σ} [C.Rolls] {X : C.Obj} {f : X ⟶ₕ X} {B m n}
    (p : f.Projector) (h : X.Free B m) (pos : 0 < B) (dim : f.range.dim = B*n) :
    f.range.Free B n := by
  refine HX.Obj.Sub.free_of_ker dim ?_ (half_pos pos) (half_lt_self pos) ?_
  · rw [← f.image_rollIm,h.kill]; simp
  · rw [h.ker,inf_comm,← f.image_rollIm]; exact p.inf_range _

lemma lunar_free (hp : z.Has p) (hx : z.Strip x) (ha : 0 < a) (l : a ≤ b) (u : b ≤ a*p.num) :
    (z.lunar p x a b).range.Free z.B (z.unit * z.G.res (x * (hlog (b/a) / p.log))) := by
  have h := z.lunar_rainbow (z.step_digits hp hx) ha
  apply free_projector (h.on.proj _) (z.free_Vy_dim hp x) z.B_pos
  have d := h.dim le_rfl l u
  rw [show z.bar * (x/p.log) * hlog (b/a) = z.bar * (x * (hlog (b/a)/p.log)) by ring] at d
  rw [mul_left_comm _ z.unit,mul_comm z.unit,← div_eq_iff z.unit_pos.ne']
  unfold Params.B; rw [←Scale.res_mul (by trop) (by trop [z.mod_fog hp ha l u])]
  exact (Scale.res_eq d.symm).symm

lemma lunar_shift (p : HPrime) (x a b) (k : ℤˢ) :
    z.lunar p x (a*p.num ^ k) (b*p.num ^ k) = z.lunar p x a b := by
  unfold lunar; rw [bow_shift]

lemma snip_lunar (hp : z.Has p) (hx : z.Strip x) (hy : z.Strip y) (l : x ≤ₐ[z.G.v] y) (a b) :
    (z.snip p y x).comp (z.lunar p y a b) = (z.lunar p x a b).comp (z.snip p y x) := by
  have k := z.step_digits hp hy
  have i := (z.step_digits hp hx).min k l
  exact ((z.sign_lunar i a b).bow_comm (z.sign_lunar k a b) (z.sign_snip hy i)
    (z.model_stageY i).fits (Rod.sends_one.mpr (z.rim_anti (min_le_right ..)))).symm

lemma nib_wall {A} (h : z.OK A) (j r) : (z.nib (p := p) A).Sends (z.wall j r) (z.wall j r) := by
  refine Rod.Sends.sup ?_ ?_
  · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_left
  · exact ((Wind.sends ..).mpr (z.nib_earth h)).to le_sup_right

lemma lunar_iy (hp : z.Has p) {A} (h : z.Pass x x A) (a b) :
    (z.lunar p x a b).comp (z.vy p x x A) = (z.vy p x x A).comp (z.lunar p x a b) := by
  have i := z.step_digits hp h.left.strip
  have m := z.sign_lunar i a b
  have e := m.bow_comm m ((z.sign_iy hp h).mono (z.tailstock_rim _)) (z.model_stageY i).fits
    (z.raise_send (z.nib_sea h.ok) (z.nib_wall h.ok _ _))
  exact e

lemma shift_wall (j e r : ℕˢ) : z.ballast e ◃ z.wall j r ≤ z.wall (p := p) (e+j) r := by
  rw [wall,Wind.sup,← Wind.mul, ← ballast_add,
    show (e:ℤˢ)+j = ((e+j : ℕˢ):ℤˢ) by standardize; push_cast; rfl]
  exact sup_le_sup le_rfl (z.ballast_le_nat ..)

omit [PrismAPI] in
lemma _root_.OAI.NumberTheory.RankCircuits.Square.Params.Digits.shift {z : Params} (h : z.Digits p j x) (hy : z.Strip y) {e : ℕˢ}
    (l : x + z.fare p e =ₐ[z.G.v] y) :
    z.Digits p (e+j) y := by
  refine ⟨h.hp,hy,?_⟩
  rw [show z.fare p (e+j : ℕˢ) = z.fare p e + z.fare p j by standardize; push_cast; ring]
  trop [h.approx]

lemma lunar_shift_iy (hp : z.Has p) (hx : z.Width x) (hy : z.Width y) {e : ℕˢ}
    (l : x + z.fare p e =ₐ[z.G.v] y) (a b) :
    (z.lunar p y a b).comp (z.vy p x y (z.powMat p e)) =
      (z.vy p x y (z.powMat p e)).comp (z.lunar p x a b) := by
  have i := z.step_digits hp hx.strip
  have k := i.shift hy.strip l
  have g : z.Pass x y (z.powMat p e) := z.pass_pow hx hy (by trop)
  have s := z.shift_wall (p := p) (z.step p x) e 4
  rw [← Wind.send, ← z.nib_p, Rod.send_iff] at s
  have eq := (z.sign_lunar k a b).bow_comm (z.sign_lunar i a b) ((z.sign_iy hp g).mono
    (z.tailstock_rim _)) (z.model_stageY k).fits (z.raise_send (z.nib_sea g.ok) s)
  exact eq

end Boat
end OAI.NumberTheory.RankCircuits.Square
