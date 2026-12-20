module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Deck
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Approx
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Crisp

/-!
# Vertical cuts

Translates of the canonical Gauss valuation. The analytic inputs give
a powerful consequence: for each base parameter t we have the Gauss
valuation on rational functions of t (even after arbitrary coupled
motion with norm-preserving base action). Thus all our valuations on
any one page are deck conjugate. In particular, finitely many and with
value group still that of the field of constants.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk Auto
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

/-- Translates, our global vertical labels. -/
@[ext] structure Sail (q : Primes) where
  w : AV X
  gust : ∃ a ∈ harbor q, slide a (glow q) = w

def mast (q) : Sail q := ⟨glow q,1,one_mem _,slide_one _⟩

namespace Sail

variable (s : Sail q)

/-- Transport by a coupled motion. -/
def push {a} (h : a ∈ harbor q) : Sail q where
  w := slide a s.w
  gust := by
    obtain ⟨b,hb,e⟩ := s.gust
    exact ⟨_,mul_mem h hb,by rw [slide_mul,e]⟩

lemma push_w {a} (h : a ∈ harbor q) (x) : (s.push h).w x = s.w (a⁻¹ • x) := rfl

lemma push_inv {a} (h : a ∈ harbor q) (x) :
    (s.push (inv_mem h)).w x = s.w (a • x) := by rw [push_w,inv_inv]

variable [FiberAPI]

lemma na : IsNonarchimedean s.w := by
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e]
  exact slide_na a (glow_na q)

lemma const (c : ℂ) : s.w (constX c) = v q c := by
  obtain ⟨a,h,e⟩ := s.gust
  rw [← e,slide_apply,smul_constX,glow_const,harbor_isometry (inv_mem h)]

lemma agrees {A : Terrace q} {x} (h : x ∈ A.C) :
    s.w x = glow q x := by
  obtain ⟨_,_,rfl⟩ := A.mem_C.mp h
  rw [const,glow_const]

lemma z (A : Terrace q) : s.w A.z = glow q A.z := s.agrees A.zc

lemma small (A : Terrace q) : s.w A.z < 1 := by rw [z]; exact A.small_z

lemma bound {A : Terrace q} {x} (h : x ∈ A.O) : s.w x ≤ 1 := by
  rw [s.agrees (A.integers.le h)]
  exact A.integers.val h

omit [FiberAPI] in
lemma flake {x} (h : Flake (v q) x) : s.w x = 1 := by
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e,slide_apply,glow_eq]
  exact h.vert _

end Sail

scoped instance [FiberAPI] (s : Sail q) : Mist.Ultra s.w := ⟨s.na⟩

/-- Parameter on the base curve, attached to one of its cusps. -/
abbrev BaseParam (q : Primes) (t : X) := Edge (plinth q) t

def axis (q) := haupt (plinth q)

lemma inverse_axis (q) : BaseParam q (axis q)⁻¹ := Edge.inv_haupt

variable [FiberAPI]

lemma axis_param (q) : BaseParam q (axis q) := haupt_edge (pedestal q)

namespace BaseParam

variable {t : X} (h : BaseParam q t)
include h

lemma ne : t ≠ 0 := h.ne_zero (pedestal q)

lemma base : t ∈ fiber (plinth q) (snow q) :=
  h.mem_fiber (pedestal q) (roots_away (tame_plinth q))

lemma field (A : Page q) : t ∈ A.F :=
  A.mem_F.mpr (fiber_mono A.plinth_dvd A.snow_le h.base)

lemma quiet : Quiet (deck (plinth q)) t :=
  Deck.quiet.mpr h.base.1

lemma guard (A : Terrace q) : Quiet A.guard t :=
  A.quiet.mpr (based_mono A.snow_le h.base.2)

lemma sound : Flake (v q) t :=
  h.flake (pedestal q) (reduces q) (tame_plinth q)

lemma one (s : Sail q) : s.w t = 1 := s.flake h.sound

lemma crisp (s : Sail q) : Crisp ℂ s.w t := by
  refine ⟨s.na,h.one s,fun c => ?_⟩
  obtain ⟨a,_,e⟩ := s.gust
  rw [← e,slide_apply,smul_sub,smul_constX,glow_eq]
  exact (FiberAPI.edge_gauss (pedestal q) (reduces q) (tame_plinth q) h _).2 _

end BaseParam

namespace Sail

variable (s u : Sail q)

lemma same_base {x} (hx : x ∈ full (plinth q)) : s.w x = u.w x := by
  have h := axis_param q
  have eq (p : Polynomial ℂ) :=
    (h.crisp s).same (h.crisp u)
      (fun c => (s.const c).trans (u.const c).symm)
      (IsAlgClosed.splits p)
  have fx : x ∈ fiber (plinth q) ⊤ := ⟨hx,by rw [based_top]; trivial⟩
  obtain ⟨_,_,_,_,_,rfl⟩ := Passive.rational (pedestal q) h (HasRoots.top _) fx
  rw [map_div₀,map_div₀,eq,eq]

end Sail

namespace Page

variable (A : Page q)

lemma conjugate_of (s u : Sail q) (m : ℕ) [NeZero m]
    (eq : ∀ x ∈ fiber m A.K, s.w x = u.w x) :
    ∃ a ∈ deck m, Like A.F s.w (slide a u.w) := by
  apply (A.rollsF m).conjugate A.safe (A.staysF m) s.na u.na
  · intro x hx
    obtain ⟨f,h⟩ := mem_hush.mp hx
    exact eq x ⟨Deck.quiet.mp h,A.coeff f⟩
  exact ⟨_,mem_hush.mpr ⟨A.zf,fun _ h => Deck.const h _⟩, A.nz,s.small _⟩

lemma conjugate (s u : Sail q) :
    ∃ a ∈ deck (plinth q), Like A.F s.w (slide a u.w) :=
  A.conjugate_of s u _ (fun _ hx => s.same_base u hx.1)

lemma ticks_value (s : Sail q) {x} (h : x ∈ A.F) :
    ∃ c ∈ A.K, s.w x = v q c := by
  obtain ⟨a,g,e⟩ := A.conjugate s (mast q)
  rw [e h,slide_apply]
  change ∃ c ∈ A.K, glow q _ = _
  rw [glow_eq]
  exact Passive.gauss_value (v_nonarch _) (A.coeff (A.staysF _ (inv_mem g) h))

lemma like {s u : Sail q} (h : Twins A.F s.w u.w) : Like A.F s.w u.w :=
  h.like A.safe A.zf A.nz (s.small _) (by rw [s.z,u.z])

lemma finite_vertical :
    (cutBall A.F '' Set.range (@Sail.w q)).Finite := by
  apply ((A.rollsF (plinth q)).slide_finite (mast q).w).subset
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  obtain ⟨a,g,e⟩ := A.conjugate s (mast q)
  exact ⟨_,⟨a,g,rfl⟩,e.symm.twins⟩

/-- Distinct vertical components on a page. -/
@[ext] structure Panel (A : Page q) where
  W : Span X
  spec : ∃ s : Sail q, W = A.F ⊓ disk s.w

def panel (s : Sail q) : Panel A :=
  stopDelta ⟨_,s,rfl⟩

instance : Nonempty (Panel A) := ⟨A.panel (mast q)⟩

omit [FiberAPI] in
lemma panel_W (s) : (A.panel s).W = A.F ⊓ disk s.w := by rw [panel,stopDelta_eq]

lemma tick (s) : Tick s.w A.F (A.panel s).W A.z where
  safe := A.safe
  mem {_} := by rw [panel_W,Span.mem_inf,mem_disk s.na]
  zf := A.zf
  nz := A.nz
  small := s.small A.toTerrace
  bound := by
    intro x h
    obtain ⟨c,hc,e⟩ := A.ticks_value s h
    rw [e,A.z_eq,s.const]
    exact A.uniform.2.2.2 c hc

lemma panel_eq (s u) : A.panel s = A.panel u ↔ Twins A.F s.w u.w := by
  rw [Panel.ext_iff,SetLike.ext_iff,Twins,Set.ext_iff]
  simp only [(A.tick s).mem,(A.tick u).mem]
  rfl

lemma same (s u) : A.panel s = A.panel u ↔ Like A.F s.w u.w :=
  (A.panel_eq s u).trans ⟨A.like,Like.twins⟩

namespace Panel

variable {A} (i : A.Panel)

def sail := stopDelta i.spec.choose

omit [FiberAPI] in
lemma back : A.panel i.sail = i :=
  Panel.ext ((A.panel_W _).trans (by rw [sail,stopDelta_eq]; exact i.spec.choose_spec.symm))

lemma tick : Tick i.sail.w A.F i.W A.z :=
  (congrArg W i.back) ▸ A.tick i.sail

end Panel

instance : Finite A.Panel := by
  let := A.finite_vertical.fintype
  exact Finite.of_injective (fun i =>
    (⟨_,_,⟨i.sail,rfl⟩,rfl⟩ : ↥(cutBall A.F '' Set.range (@Sail.w q))))
    (fun i j e => by
      rw [← i.back,← j.back]
      exact (A.panel_eq ..).mpr (congrArg Subtype.val e))

lemma approximate (f : A.Panel → X) (hf : ∀ i, f i ∈ A.F)
    (r : A.Panel → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ y ∈ A.F, ∀ s : Sail q, s.w (y - f (A.panel s)) < r (A.panel s) := by
  obtain ⟨y,hy,h⟩ := patch A.safe A.finite_vertical
    (by rintro _ ⟨s,rfl⟩; exact ⟨_,A.zf,A.nz,s.small _⟩)
    (fun w x => ∀ s : Sail q, s.w = w → w (x - f (A.panel s)) < r (A.panel s)) (by
      rintro _ ⟨s,rfl⟩
      refine ⟨_,hf (A.panel s),_,hr (A.panel s),?_⟩
      rintro x hx h _ _ t u rfl
      rw [← (A.panel_eq ..).mpr t,← A.like t (sub_mem hx (hf _))]
      exact h)
  exact ⟨y,hy,fun s => h _ ⟨s,rfl⟩ s rfl⟩

lemma weak (f : A.Panel → X) (hf : ∀ i, f i ∈ i.W) :
    ∃ y, ∀ i, y - f i ∈ i.W * ⌜A.z⌝ := by
  have mem (i : A.Panel) := i.tick.le (hf i)
  obtain ⟨y,hy,h⟩ := A.approximate f mem (fun _ => 1) (fun _ => one_pos)
  exact ⟨y,fun i => i.tick.vanishes.mpr ⟨sub_mem hy (mem _),by
    simpa only [i.back] using h i.sail⟩⟩

end Page
end OAI.NumberTheory.RankCircuits.XL.Fiber
