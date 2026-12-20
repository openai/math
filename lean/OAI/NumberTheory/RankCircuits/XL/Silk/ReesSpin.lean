module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Special
public import OAI.NumberTheory.RankCircuits.XL.Silk.Descent
public import OAI.NumberTheory.RankCircuits.XL.Silk.Ambient

/-! # Equivariance and conclusion of the Rees argument -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

universe u
variable {F : Type u} [Field F]
variable {R m E P I S M : Span F} {X Y Z t a b c : F} {d r n : ℕ}

variable {σ : F ≃+* F} {ξ η θ : F} {w : Twist}
variable {L : Type*} [Field L] {G : Span L} {ρ : F → L} {τ : L ≃+* L}

lemma OnRing.intertwiner (a : OnRing E ρ) (σ : F ≃+* F) (τ : L ≃+* L) :
    ∃ S, Box S ∧ ∀ x, x ∈ S ↔ x ∈ E ∧ σ x ∈ E ∧ ρ (σ x) = τ (ρ x) := by
  let D := pull E σ E
  have f := a.box.onRing σ
  obtain ⟨lo,hi⟩ := f.le_pull.mp (le_refl D)
  have b := f.box_pull a.box
  obtain ⟨S,c,m⟩ := ((b.onRing σ).compose a hi).equalizer
    ((a.restrict b lo).post τ.toRingHom)
  exact ⟨S,c,fun x => (m x).trans ((and_congr_left' f.mem_pull).trans and_assoc)⟩

lemma Vertical.fit (v : Vertical E t ρ G)
    (ha : a ∈ E) (hb : b ∈ E)
    (d : σ a - b ∈ E * ⌜t⌝) (e : τ (ρ a) = ρ b) :
    a ∈ E ∧ σ a ∈ E ∧ ρ (σ a) = τ (ρ a) := by
  have s : σ a ∈ E := by silk only [hb,d,v.prime]
  refine ⟨ha,s,?_⟩
  rw [e,←sub_eq_zero,←v.base.sub s hb,v.map_zero (sub_mem s hb)]
  exact d

namespace Rees

variable (h : Rees R m E X Y Z t d r)
  (g : Spin R m (t ^ d * X) (t ^ d * Y) (t * Z) d σ ξ η)
  (e : σ t = ξ*t)
include h g e

lemma torus_act : ∀ a ∈ torus R t, σ a ∈ torus R t := by
  have b := box_torus h.base t
  have l := Silk.le_torus R t
  have u := h.torus_unit
  have f := b.onRing σ
  have v : UnitAt (torus R t) (σ t) := by
    rw [e]
    exact UnitAt.mul b (by silk [g.unit]) u
  have le : torus R t ≤ pull (torus R t) σ (torus R t) :=
    (h.base.torus_le (f.box_pull b)).mpr ⟨fun _ ha =>
      f.mem_pull.mpr ⟨l ha,l (g.maps h.point.pocket.le ha)⟩,
      f.mem_pull.mpr ⟨u.mem,v.mem⟩,
      f.mem_pull.mpr ⟨u.inv_mem,by rw [map_inv₀]; exact v.inv_mem⟩⟩
  exact fun _ ha => (f.mem_pull.mp (le ha)).2

lemma initial :
    σ X - X ∈ E * ⌜t⌝ ∧
    σ Y - η * Y ∈ E * ⌜t⌝ ∧
    σ Z - Z ∈ E * ⌜t⌝ := by
  have hx := g.onX
  have hy := g.onY
  have hz := g.onZ
  rw [mul_assoc η,←mul_assoc (ξ^d),mul_left_comm η] at hy
  rw [←mul_assoc (ξ^d)] at hx
  rw [map_mul,map_pow,e,mul_pow,←mul_sub,knot_scale] at hx hy
  rw [map_mul,e,←mul_assoc,←mul_sub] at hz
  silk +rotate [g.unit,g.unit.pow h.base d,h.center,h.box,h.le,h.knot_le,h.ne,t⁻¹,(t^d)⁻¹]

lemma intertwine (he : η ∈ R) (v : Vertical E t ρ G)
    (base : ∀ x ∈ R, τ (ρ x) = ρ x)
    (tx : τ (ρ X) = ρ X) (ty : τ (ρ Y) = ρ η * ρ Y)
    (tz : τ (ρ Z) = ρ Z) :
    ∀ a ∈ E, σ a ∈ E ∧ ρ (σ a) = τ (ρ a) := by
  obtain ⟨S,c,iff⟩ := v.base.intertwiner σ τ
  have sub : R ≤ S := fun a ha => (iff a).mpr
    (v.fit (h.le ha) (h.le ha) (h.center (g.inertia a ha)) (base a ha))
  have ht : t ∈ S := by
    have zero := (v.map_zero h.t_mem).mpr (by silk only [h.box])
    exact (iff t).mpr (v.fit h.t_mem h.t_mem
      (by silk only [e,g.unit,h.le,h.box]) (by rw [zero,map_zero]))
  obtain ⟨hx,hy,hz⟩ := h.initial g e
  rw [←v.base.mul (h.le he) h.Y_mem] at ty
  have le : E ≤ S := (h.gen_iff c).mpr ⟨sub,ht,
    (iff _).mpr (v.fit h.X_mem h.X_mem hx tx),
    (iff _).mpr (v.fit h.Y_mem (h.box.mul_mem (h.le he) h.Y_mem) hy ty),
    (iff _).mpr (v.fit h.Z_mem h.Z_mem hz tz)⟩
  exact fun a ha => ((iff a).mp (le ha)).2

theorem unlaces (s : Spoke R m r θ)
    (hn : 0 < n) (u : UnitAt R (n:F))
    (hw : (η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) :
    Unlaces R m σ n w := by
  have he : η ∈ R := hw.elim (fun p => p.1.symm ▸ h.base.one_mem)
    (fun p => p.1.symm ▸ s.unit.mem)
  obtain ⟨L,_,G,ρ,τ,v,burns,base,tx,ty,tz⟩ := h.realization s he hn hw
  have i := h.intertwine g e he v base tx ty tz
  exact v.unlaces h.point.pocket h.point.proper h.fresh h.le h.hi u
    (fun a ha => (i a ha).1) (h.torus_act g e) (fun a ha => (i a ha).2) burns

end Rees

theorem reesGoal (F : Type u) [Field F] : ReesGoal F := by
  intro R m x y z t d r σ ξ η θ n w h p g s f e hn u hw
  obtain ⟨X,rfl⟩ : ∃ X, x = t ^ d * X := ⟨_, (mul_inv_cancel_left₀ (pow_ne_zero _ f.ne) x).symm⟩
  obtain ⟨Y,rfl⟩ : ∃ Y, y = t ^ d * Y := ⟨_, (mul_inv_cancel_left₀ (pow_ne_zero _ f.ne) y).symm⟩
  obtain ⟨Z,rfl⟩ : ∃ Z, z = t * Z := ⟨_, (mul_inv_cancel_left₀ f.ne z).symm⟩
  exact Rees.unlaces ⟨h,p,f,rfl⟩ g e s hn u hw

/--
The local Kummer-to-Cartier results. The interface `MicAPI` enables
working across XL modules without global assumptions; supply this proof
as an instance.
-/
theorem micAPI (F : Type*) [Field F] : MicAPI F :=
  mic_of_rees (reesGoal _)

end OAI.NumberTheory.RankCircuits.XL.Silk
