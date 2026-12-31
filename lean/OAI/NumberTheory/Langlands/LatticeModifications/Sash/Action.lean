module

public import OAI.NumberTheory.Langlands.BL.Layer.LayerInterval
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Strip evaluation: the sash

We will evaluate at many strip layers and their comparison maps.
A sash packages lattices (top, bottom) in a tube; the layer has
the evident action by bounded maps paying for *both* endpoints.
The action has a total definition, even when the bill is not paid
(e.g., outside a prescribed positivity region, finitely many indices,
etc., when it has no intended meaning).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open BL
open scoped Ac

variable {C : Ac} [Abel C] [Tau C] {B D E : FB C}

/-- Working in B is indicated by anchoring/rebasing; arbitrary order on
top, bottom allowed. Supports use with a preexisting BL.Layer realization. -/
structure Sash (B : FB C) where
  top : BL B
  bot : BL B
  layer : Layer top bot

namespace Sash

def of (L M : BL B) : Sash B := ⟨L, M, BL.layer L M⟩

def obj (p : Sash B) : C := p.layer.obj

/-- Class (intended on the top lattice only). -/
def cl (p : Sash B) : Tube B → El p.obj := p.layer.cl

variable {L M : BL B} {x y : Tube B} {w : ℝ}

section
variable (p : Sash B)

theorem onto (z : El p.obj) : ∃ x ∈ p.top, p.cl x = z := p.layer.onto z

theorem ker (hx : x ∈ p.top) : p.cl x = 0 ↔ x ∈ p.bot := p.layer.ker hx

theorem cl_eq (hx : x ∈ p.top) (hy : y ∈ p.top) :
    p.cl x = p.cl y ↔ x - y ∈ p.bot := p.layer.eq_iff hx hy

theorem add (hx : x ∈ p.top) (hy : y ∈ p.top) : p.cl (x+y) = p.cl x + p.cl y :=
  p.layer.add hx hy

theorem sub (hx : x ∈ p.top) (hy : y ∈ p.top) : p.cl (x-y) = p.cl x - p.cl y :=
  p.layer.sub hx hy

theorem tau_cl (hw : 0 ≤ w) (hx : x ∈ p.top) :
    tau w p.obj (p.cl x) = p.cl (Tube.move (-w) x) := p.layer.tau_cl hw hx

theorem ext {Y : C} {u v : Mor p.obj Y}
    (h : ∀ x ∈ p.top, u (p.cl x) = v (p.cl x)) : u = v :=
  p.layer.hom_ext h
end

/-- Bounded arrow respecting both endpoints. -/
structure Pays (p : Sash B) (q : Sash D) (f : Tube B → Tube D) : Prop where
  bounded : Tube.Bounded f
  top ⦃x : Tube B⦄ : x ∈ p.top → f x ∈ q.top
  bot ⦃x : Tube B⦄ : x ∈ p.bot → f x ∈ q.bot

def act (p : Sash B) (q : Sash D) (f : Tube B → Tube D) : Mor p.obj q.obj :=
  Classical.epsilon fun v => ∀ x ∈ p.top, v (p.cl x) = q.cl (f x)

/-- Special case: endpoint inclusions. -/
def inc (p q : Sash B) : Mor p.obj q.obj := p.act q id

/-- Shift downward by w (the shift amount is −w). -/
def lower (p q : Sash B) (w : ℝ) : Mor p.obj q.obj := p.act q (Tube.move (-w))

abbrev Includes (p q : Sash B) : Prop := p.Pays q id

abbrev Lowers (p q : Sash B) (w : ℝ) : Prop := p.Pays q (Tube.move (-w))

variable {p p' : Sash B} {q q' : Sash D} {r : Sash E}
  {f g : Tube B → Tube D} {k : Tube D → Tube E}

namespace Pays

theorem trans (h : p.Pays q f) (i : q.Pays r k) : p.Pays r (k ∘ f) :=
  ⟨i.bounded.comp h.bounded, fun _ hx => i.top (h.top hx), fun _ hx => i.bot (h.bot hx)⟩

theorem act_cl (h : p.Pays q f) (hx : x ∈ p.top) :
    p.act q f (p.cl x) = q.cl (f x) :=
  have ex : ∃ v : Mor p.obj q.obj, ∀ x ∈ p.top, v (p.cl x) = q.cl (f x) :=
    p.layer.exists_map q.layer h.bounded (fun _ hx => h.top hx) (fun _ _ hx => h.bot hx)
  Classical.epsilon_spec ex x hx

theorem seq (h : p.Pays q f) (i : q.Pays r k) :
    p.act q f ≫ₐ q.act r k = p.act r (k ∘ f) :=
  p.ext fun _ hx => by
    rw [Mor.seq_apply, h.act_cl hx, i.act_cl (h.top hx), (h.trans i).act_cl hx]
    rfl

theorem eq_iff (h : p.Pays q f) (i : p.Pays q g) :
    p.act q f = p.act q g ↔ ∀ x ∈ p.top, f x - g x ∈ q.bot := by
  constructor
  · intro e x hx
    rw [← q.cl_eq (h.top hx) (i.top hx), ← h.act_cl hx, ← i.act_cl hx, e]
  · intro H
    refine p.ext fun x hx => ?_
    rw [h.act_cl hx, i.act_cl hx, q.cl_eq (h.top hx) (i.top hx)]
    exact H x hx

theorem zero_iff (h : p.Pays q f) :
    p.act q f = 0 ↔ ∀ x ∈ p.top, f x ∈ q.bot := by
  constructor
  · intro e x hx
    rw [← q.ker (h.top hx), ← h.act_cl hx, e, Mor.zero_apply]
  · intro H
    refine p.ext fun x hx => ?_
    rw [h.act_cl hx, Mor.zero_apply, q.ker (h.top hx)]
    exact H x hx

theorem monic (h : p.Pays q f)
    (hi : ∀ x ∈ p.top, f x ∈ q.bot → x ∈ p.bot) : (p.act q f).Monic := by
  rw [Mor.monic_iff]
  intro z
  obtain ⟨x,hx,rfl⟩ := p.onto z
  rw [h.act_cl hx, q.ker (h.top hx), p.ker hx]
  exact hi x hx

end Pays

theorem includes (ht : p.top ≤ p'.top) (hb : p.bot ≤ p'.bot) : p.Includes p' :=
  ⟨Tube.bounded_id _, fun _ hx => ht hx, fun _ hx => hb hx⟩

theorem lowers (ht : p.top.move (-w) ≤ p'.top)
    (hb : p.bot.move (-w) ≤ p'.bot) : p.Lowers p' w :=
  ⟨Tube.bounded_move _ _, fun _ hx => ht ((move_mem_move ..).mpr hx),
    fun _ hx => hb ((move_mem_move ..).mpr hx)⟩

theorem lowers_self (p : Sash B) (hw : 0 ≤ w) : p.Lowers p w :=
  ⟨Tube.bounded_move _ _, fun _ => mem_move_nonpos (neg_nonpos.mpr hw),
    fun _ => mem_move_nonpos (neg_nonpos.mpr hw)⟩

theorem Includes.inc_cl (h : p.Includes p') (hx : x ∈ p.top) :
    p.inc p' (p.cl x) = p'.cl x := h.act_cl hx

theorem Lowers.lower_cl (h : p.Lowers p' w) (hx : x ∈ p.top) :
    p.lower p' w (p.cl x) = p'.cl (Tube.move (-w) x) := h.act_cl hx

@[simp] theorem inc_self (p : Sash B) : p.inc p = aid _ :=
  p.ext fun _ hx => ((includes le_rfl le_rfl).inc_cl hx).trans (Mor.aid_apply _).symm

theorem lower_self (p : Sash B) (hw : 0 ≤ w) : p.lower p w = tau w _ :=
  p.ext fun _ hx => ((p.lowers_self hw).lower_cl hx).trans (p.tau_cl hw hx).symm

theorem tau_zero (p : Sash B) (hw : 0 ≤ w) (h : p.top.move (-w) ≤ p.bot) :
    tau w p.obj = 0 := by
  rw [← p.lower_self hw]
  exact (p.lowers_self hw).zero_iff.mpr fun _ hx => h ((move_mem_move ..).mpr hx)

theorem Includes.inc_nat (h : p.Includes p') (k : q.Includes q')
    (i : p.Pays q f) (i' : p'.Pays q' f) :
    p.inc p' ≫ₐ p'.act q' f = p.act q f ≫ₐ q.inc q' :=
  (h.seq i').trans (i.seq k).symm

theorem Lowers.lower_nat (h : p.Lowers p' w) (k : q.Lowers q' w)
    (i : p.Pays q f) (i' : p'.Pays q' f) :
    p.lower p' w ≫ₐ p'.act q' f = p.act q f ≫ₐ q.lower q' w := by
  have e : f ∘ Tube.move (-w) = Tube.move (-w) ∘ f := funext (i.bounded.move _)
  rw [lower, lower, h.seq i', i.seq k, e]

theorem Includes.epic (h : p.Includes p') (he : p'.top ≤ p.top ⊔ p'.bot) :
    (p.inc p').Epic := by
  intro z
  obtain ⟨x,hx,rfl⟩ := p'.onto z
  obtain ⟨y,hy,z,hz,rfl⟩ := he hx
  refine ⟨p.cl y, ?_⟩
  have hy' : y ∈ p'.top := h.top hy
  rw [h.inc_cl hy, eq_comm, p'.cl_eq hx hy', add_sub_cancel_left]
  exact hz

end Sash
end OAI.NumberTheory.Langlands.LatticeModifications
