/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Mail.Double
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket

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

lemma mul_paint {o} (r s : z.Pen p) (v : z.Dye p o) :
    (r*s).paint v = r.paint (s.paint v) := Rod.comp_paint ..

lemma one_paint {o} (v : z.Dye p o) :
    (1 : z.Pen p).paint v = v := Rod.id_paint ..
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)
variable (ha : z.Valid a) (hb : z.Valid b)

variable {o : Obs z.G}
include hp hs hq

lemma draft_into (hb : z.Valid b) :
    (z.winch (p := p) q)⁻¹.pen.Sends (z.draft s) (z.stern s b) := by
  rw [← Rod.pull_iff,Wind.pull,inv_inv,winch_stern,draft_eq]
  exact z.stroke_inward hp hs (by trop) (z.light_rewind hq (by trop)) (by norm_num)

include ha hb

lemma drain_carries {f : (z.hull s p a).obj ⟶ₕ (z.hull s p b).obj} {r}
    (g : z.Cruise f r)
    {i j : z.Bit o} (h : Tint (z.draft s) (r.paint (z.dyeHot p i)) (z.dyeHot p j))
    (hi : i ∈ₕ (z.basket s p q a).obj.num)
    (hj : j ∈ₕ (z.basket s p q b).obj.num) :
    f (z.drain s p q a ((z.basket s p q a).obj.view i hi)) =
      z.drain s p q b ((z.basket s p q b).obj.view j hj) := by
  have x := g.comp (z.plot_drain hp hs hq ha)
  have y := z.plot_drain hp hs hq hb
  obtain ⟨k,hk,e⟩ := (z.hull s p b).rep (z.drain s p q b
    ((z.basket s p q b).obj.view j hj))
  rw [e, ← Hom.comp_apply]
  refine (x.paints.iff x.target hi hk).mpr ?_
  rw [← Wind.comm,mul_paint]
  exact ((z.draft_into hp hs hq hb).tint h).trans (y.paints e)

variable {x y : ℝˢ} {A : z.branch}
variable (hx : z.Width x) (hy : z.Width y)
variable (cheap : z.CheapB A)
variable (visa : z.Visa s a b (z.atPrime p A))

include hx hy cheap visa

lemma spill_elem {v w : z.Bit o} (pair : v.pair w ∈ₕ z.red₂ p (z.MM s x y A)) {hv hw}
    {i : (z.basket s p q a).obj.El o} {j : (z.basket s p q b).obj.El o}
    (e : z.launch₂ s p x ((z.stage₂ p x).view v hv) = (z.basket s p q a).inc i)
    (f : z.launch₂ s p y ((z.stage₂ p y).view w hw) = (z.basket s p q b).inc j) :
    z.carry s p a b (z.atPrime p A) (z.drain s p q a i) = z.drain s p q b j := by
  induction i using El.ind
  induction j using El.ind
  rw [Sub.inc_view] at e f
  have l := z.plot_launch₂ hp hs hx.strip
  have m := z.plot_launch₂ hp hs hy.strip
  have s₁ := l.paints e; have s₂ := m.paints f
  rw [one_paint] at s₁ s₂
  have n := z.note_poem s (z.atPrime p A)
  have paid := z.prepaid hp hs ha hb (visa.sends n)
  have h : Tint (z.draft s) ((z.poem s (z.atPrime p A)).paint (z.dyeHot p v)) (z.dyeHot p w) :=
    z.duplex hp hs hx hy cheap pair n paid
  exact z.drain_carries hp hs hq ha hb (z.cruise_visa hp hs ha hb visa n)
    ((paid.base.tint s₁.symm).trans (h.trans (s₂.mono (z.base_draft s)))) _ _

lemma spill_graph :
    ((z.drain s p q a).prod (z.drain s p q b)).image
      (((z.basket s p q a).inc.prod (z.basket s p q b).inc).preimage
        (((z.launch₂ s p x).prod (z.launch₂ s p y)).image
          (((z.stage₂ p x).obj ×ₕ (z.stage₂ p y).obj).hull (z.red₂ p (z.MM s x y A))))) ≤
      (z.carry s p a b (z.atPrime p A)).graph := by
  rw [Sub.le_iff]
  intro point m
  rw [Hom.mem_image,El.exists_pair] at m
  obtain ⟨i,j,h,rfl⟩ := m
  rw [Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
  rw [Hom.mem_preimage,Hom.prod_apply,El.fst_pair,El.snd_pair,Hom.mem_image] at h
  obtain ⟨_,m,e⟩ := h
  rw [mem_hull,Pin.exists_pair] at m
  obtain ⟨v,w,pair,num,rfl⟩ := m
  have both : v ∈ₕ (z.stage₂ p x).obj.num ∧ w ∈ₕ (z.stage₂ p y).obj.num := by
    simpa [HX.Obj.prod] using num
  rw [Hom.prod_apply,El.pair_inj,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair] at e
  exact z.spill_elem hp hs hq ha hb hx hy cheap visa pair e.1 e.2

omit hq ha hb visa

lemma spill_graph₂ (cert : z.Visa s .canon .canon (z.atPrime p A)) :
    ((z.launch₂ s p x).prod (z.launch₂ s p y)).image
      (((z.stage₂ p x).obj ×ₕ (z.stage₂ p y).obj).hull (z.red₂ p (z.MM s x y A))) ≤
        (z.carry₂ s p (z.atPrime p A)).graph := by
  intro o _ m
  obtain ⟨_,m',rfl⟩ := Hom.mem_image.mp m
  rw [mem_hull,Pin.exists_pair] at m'
  obtain ⟨v,w,pair,num,rfl⟩ := m'
  have both : v ∈ₕ (z.stage₂ p x).obj.num ∧ w ∈ₕ (z.stage₂ p y).obj.num := by
    simpa [HX.Obj.prod] using num
  rw [Hom.prod_apply,← El.pair_view _ _ both.1 both.2,El.fst_pair,El.snd_pair,Hom.pair_mem_graph]
  have l := (z.twin_poem hp hs cert).comp (z.plot_launch₂ hp hs hx.strip)
  rw [mul_one] at l
  obtain ⟨k,hk,e⟩ := (z.hull₂ s p).rep (z.launch₂ s p y ((z.stage₂ p y).view w both.2))
  have b := (z.plot_launch₂ hp hs hy.strip).paints e
  rw [one_paint] at b
  rw [e, ← Hom.comp_apply]
  have n := z.note_poem s (z.atPrime p A)
  refine (l.paints.iff l.target both.1 hk).mpr (Tint.trans ?_ b)

  have d : z.stroke (p := p) 0 = 1 := by
    apply mul_left_cancel (a := z.stroke 1)
    rw [← stroke_add,add_zero,mul_one]
  have a := z.duplex hp hs hx hy cheap pair n (e := 0)
  rw [d,Wind.pen_one,one_mul,Rod.one_pull] at a
  exact a (cert.sends n)

end Boat
end OAI.NumberTheory.RankCircuits.Square
