module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope.Dust
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Slip.SlopeIdeal
import OAI.NumberTheory.Langlands.Witt.Adic

/-! Local totality modulo (tag, precision) -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Microscope

open Exchange _root_.OAI.NumberTheory.Langlands.Witt

variable {G : Ground} {F : FieldOver G} {X Y Z : Slip F.K}

namespace Dust
variable (d : Dust F)

def dust (X : Slip F.K) (n : ℕ) : Ideal (Q X).W := Ideal.span {d.t0 X, d.r X ^ n}

lemma mem_dust {n} {x : (Q X).W} :
    x ∈ d.dust X n ↔ ∃ a b, a * d.t0 X + b * d.r X ^ n = x :=
  Ideal.mem_span_pair

lemma map_dust (f : X →ₐ[F.K] Y) {n} {x} (h : x ∈ d.dust X n) :
    (res f).w x ∈ d.dust Y n := by
  obtain ⟨a,b,rfl⟩ := (d.mem_dust).mp h
  rw [map_add,map_mul,map_mul,map_pow,t0_map,r_map]
  exact d.mem_dust.mpr ⟨_,_,rfl⟩

def pair (n : ℕ) (x y : (Q X).W) : Prop :=
  (∃ a, x - a*y ∈ d.dust X n) ∨ (∃ a, y - a*x ∈ d.dust X n)

open _root_.WittVector (teichmuller)
local notation "τ" => teichmuller G.p

private lemma factor (x : (Q X).W) (a b : (Q X).ball) (hr : a ∣ d.root X)
    (hx : x.coeff 0 = a * b) :
    ∃ v w, x = τ a * (τ b + d.r X * v) + d.t0 X * w := by
  obtain ⟨e,he⟩ : τ a ∣ d.r X := map_dvd τ hr
  obtain ⟨g,hg⟩ := d.dvd_X X
  obtain ⟨w,hw⟩ := p_dvd_sub x
  rw [hx,map_mul] at hw
  refine ⟨e*g*w,w,?_⟩
  calc x
    _ = τ a * τ b + (d.t0 X + d.r X ^ 2 * g) * w := by rw [← hg]; linear_combination hw
    _ = _ := by rw [he]; ring

private lemma wins (x y : (Q X).W) (hr : x.coeff 0 ∣ d.root X)
    (hy : x.coeff 0 ∣ y.coeff 0) (n) :
    ∃ a, y - a*x ∈ d.dust X n := by
  obtain ⟨b,hb⟩ := hy
  obtain ⟨v,w,hx⟩ := d.factor x _ 1 hr (by simp)
  obtain ⟨v',w',hy⟩ := d.factor y _ b hr hb
  obtain ⟨u,hu⟩ := Ideal.mem_jacobson_bot.mp (d.jac X) v
  rw [map_one,add_comm (1 : (Q X).W),← hu] at hx
  let a := (τ b + d.r X * v') * u⁻¹.val
  have ha : τ b + d.r X * v' = a * u.val := by rw [mul_assoc,Units.inv_mul,mul_one]
  refine ⟨a,d.mem_dust.mpr ⟨w'-a*w,0,?_⟩⟩
  rw [hx,hy,ha]; ring

private lemma shrinks (x : (Q X).W) (hx : d.root X ∣ x.coeff 0) :
    ∃ v w, x = d.r X * v + d.t0 X * w := by
  obtain ⟨b,hb⟩ := hx
  obtain ⟨_,_,h⟩ := d.factor x _ _ dvd_rfl hb
  exact ⟨_,_,h⟩

private lemma raise {x y : (Q X).W} {n} (h : d.pair n x y) (a b) :
    d.pair (n+1) (d.r X * x + d.t0 X * a) (d.r X * y + d.t0 X * b) := by
  have key {x y a b z : (Q X).W} (hz : x-z*y ∈ d.dust X n) :
      d.r X*x + d.t0 X*a - z*(d.r X*y + d.t0 X*b) ∈ d.dust X (n+1) := by
    obtain ⟨u,v,e⟩ := d.mem_dust.mp hz
    refine d.mem_dust.mpr ⟨d.r X*u + a - z*b,v,?_⟩
    linear_combination d.r X * e
  exact h.imp (Exists.imp fun _ => key) (Exists.imp fun _ => key)

lemma total (x y : (Q X).W) (n : ℕ) : X.Locally fun _ f =>
    d.pair n ((res f).w x) ((res f).w y) := by
  induction n generalizing X with
  | zero =>
    exact .self (.inl ⟨0, d.mem_dust.mpr ⟨0,_,by rw [zero_mul,pow_zero,mul_one,zero_add]⟩⟩)
  | succ n ih =>
    have step : X.Locally fun _ f => ∃ a ∈ ({d.root X, x.coeff 0,y.coeff 0} : Set (Q X).ball),
        ∀ b ∈ ({d.root X, x.coeff 0,y.coeff 0} : Set (Q X).ball),
          (res f).ball a ∣ (res f).ball b :=
      Slip.winner (d.root X) (d.unit_root X) (show ({x.coeff 0,y.coeff 0} : Set (Q X).ball).Finite
        from by simp)
    refine step.bind ?_
    rintro Y f ⟨a,ha,h⟩
    have hr : (res f).ball a ∣ d.root Y := by
      rw [← d.root_map f]
      exact h _ (.inl rfl)
    have hx := h (x.coeff 0) (by simp)
    have hy := h (y.coeff 0) (by simp)
    have e (z : (Q X).W) : (res f).ball (z.coeff 0) = ((res f).w z).coeff 0 :=
      (WittVector.map_coeff ..).symm
    rw [e] at hx hy
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at ha
    rcases ha with rfl|rfl|rfl
    · rw [d.root_map] at hx hy
      obtain ⟨x',a,hx⟩ := d.shrinks _ hx
      obtain ⟨y',b,hy⟩ := d.shrinks _ hy
      refine (ih x' y').mono fun Z g h => ?_
      rw [res_comp,Osc.Hom.w_comp,RingHom.comp_apply,RingHom.comp_apply,hx,hy]
      simp only [map_add,map_mul,t0_map,r_map]
      exact d.raise h _ _
    · rw [e] at hy hr
      exact .self (.inr (d.wins _ _ hr hy _))
    · rw [e] at hx hr
      exact .self (.inl (d.wins _ _ hr hx _))
