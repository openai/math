module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Mic
public import OAI.NumberTheory.RankCircuits.XL.Silk.Air
public import OAI.NumberTheory.RankCircuits.XL.Silk.Torus

/-! # Rees problem interface -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z a b t ξ η θ : F} {n : ℕ}
variable {σ : F ≃+* F} {d r : ℕ} {w : Twist}

structure Surface (R m : Span F) : Prop where
  point : Local R m
  noeth : Noeth R R
  broad : ∀ x ∈ m, ∃ P, PrimeAt R P ∧ x ∈ P ∧ ¬m ≤ P

def ReesGoal (F : Type*) [Field F] : Prop :=
  ∀ {R m} {x y z t : F} {d r σ ξ η θ} {n : ℕ} {w},
    Surface R m → Petal R m x y z d r → Spin R m x y z d σ ξ η →
    Spoke R m r θ →
    Fresh (frac R) t → σ t = ξ*t →
    0 < n → UnitAt R (n:F) →
    ((η = 1 ∧ w = Twist.scalar n) ∨ (η = θ ∧ w = Twist.norm r)) →
    Unlaces R m σ n w

lemma Spin.maps (g : Spin R m x y z d σ ξ η) (le : m ≤ R) (ha : a ∈ R) :
    σ a ∈ R := by
  silk [g.inertia _ ha]

variable {H : Type*} [Field H] (φ : F →+* H) {τ : H ≃+* H}

lemma Surface.map (s : Surface R m) : Surface (air φ R) (air φ m) where
  point := s.point.air_local φ
  noeth := s.point.box.air_noeth φ s.noeth
  broad _ hx := by
    obtain ⟨x,h,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨P,p,hp,g⟩ := s.broad x h
    exact ⟨_,p.air_prime φ,(air_mem φ).mpr hp,mt (air_le φ).mp g⟩

lemma air_knot :
    air φ (knot R x y z d) = knot (air φ R) (φ x) (φ y) (φ z) d := by
  simp [knot,air_atom]

lemma Petal.map (p : Petal R m x y z d r) :
    Petal (air φ R) (air φ m) (φ x) (φ y) (φ z) d r where
  dp := p.dp
  big := p.big
  tame := by rw [← map_natCast φ,air_mem]; exact p.tame
  ne := by rw [←map_zero (air φ),Ne,air_eq]; exact p.ne
  gen := by rw [p.gen]; simp [air_atom]
  relation := by
    obtain ⟨a,b,ua,ub,h⟩ := p.relation
    exact ⟨_,_,ua.air_unit φ,ub.air_unit φ,
      by simpa [air_knot] using (air_mem φ).mpr h⟩
  split _ hx k hk := by
    obtain ⟨a,ha,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨b,hb,e⟩ := p.split a ha k hk
    exact ⟨_,(air_mem φ).mpr hb,by simpa using (air_mem φ).mpr e⟩

lemma Spoke.map (s : Spoke R m r θ) : Spoke (air φ R) (air φ m) r (φ θ) where
  unit := s.unit.air_unit φ
  pow := by simpa using (air_mem φ).mpr s.pow
  lower i h k := by simpa using mt (air_mem φ).mp (s.lower i h k)

lemma Spin.map (eqv : ∀ x, φ (σ x) = τ (φ x)) (g : Spin R m x y z d σ ξ η) :
    Spin (air φ R) (air φ m) (φ x) (φ y) (φ z) d τ (φ ξ) (φ η) where
  unit := g.unit.air_unit φ
  inertia _ hx := by
    obtain ⟨a,ha,rfl⟩ := (mem_air φ).mp hx
    simpa [eqv] using (air_mem φ).mpr (g.inertia a ha)
  onX := by simpa [eqv,air_knot] using (air_mem φ).mpr g.onX
  onY := by simpa [eqv,air_knot] using (air_mem φ).mpr g.onY
  onZ := by simpa [eqv] using (air_mem φ).mpr g.onZ

end OAI.NumberTheory.RankCircuits.XL.Silk
