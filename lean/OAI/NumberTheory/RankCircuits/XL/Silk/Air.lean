module
public import OAI.NumberTheory.RankCircuits.XL.Silk.OnRing
public import OAI.NumberTheory.RankCircuits.XL.Silk.Twist

/-! # Transport to a larger ambient field -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Silk

variable {F : Type*} [Field F]
variable {R S T K M N I J P Q m : Span F} {x y z f g t : F} {n : ℕ}

variable {H : Type*} [Field H] {b : H}
variable {Φ : Type*} [FunLike Φ F H] [RingHomClass Φ F H] (φ : Φ)

lemma box_top : Box (⊤ : Span F) :=
  ⟨le_top,le_top⟩

/-- Transport spans. Same as `send`, bundled. -/
def air : Span F →+* Span H where
  toFun := send φ
  map_zero' := (box_top.onRing φ).send_zero
  map_one' := (box_top.onRing φ).send_one
  map_add' _ _ := (box_top.onRing φ).send_add le_top le_top
  map_mul' _ _ := (box_top.onRing φ).send_mul le_top le_top

lemma air_atom (x : F) : air φ ⌜x⌝ = ⌜φ x⌝ :=
  (box_top.onRing φ).send_atom (atom_le.mp le_top)

lemma mem_air : b ∈ air φ M ↔ ∃ x ∈ M, φ x = b :=
  (box_top.onRing φ).send_mem le_top

lemma air_mem : φ x ∈ air φ M ↔ x ∈ M := by
  have h : Function.Injective φ := (RingHomClass.toRingHom φ).injective
  simp [mem_air,h.eq_iff]

lemma air_le : air φ M ≤ air φ N ↔ M ≤ N :=
  ⟨fun g _ hx => (air_mem φ).mp (g ((air_mem φ).mpr hx)), send_mono φ⟩

lemma air_eq : air φ M = air φ N ↔ M = N := by
  simp only [le_antisymm_iff,air_le]

lemma air_div (one : 1 ≤ N) : air φ (M / N) = air φ M / air φ N := by
  refine le_antisymm (Span.le_div.mpr ?_) (fun z hz => ?_)
  · rw [← map_mul, air_le]
    silk
  · have hz' : z ∈ air φ M := by
      have : 1 ≤ air φ N := (map_one (air φ)) ▸ (air_le φ).mpr one
      silk only [hz,this]
    obtain ⟨x,_,rfl⟩ := (mem_air φ).mp hz'
    rw [air_mem, ← atom_le, Span.le_div, ← air_le φ, map_mul,air_atom]
    silk only [hz]

lemma Box.air_box (r : Box R) : Box (air φ R) :=
  (r.onRing φ).box_send

lemma Pocket.air_pocket (p : Pocket R I) : Pocket (air φ R) (air φ I) := by
  refine ⟨?_, (air_le φ).mpr p.le⟩
  rw [Over,←map_mul,air_le]; exact p.over

lemma Safe.air_safe (s : Safe K) : Safe (air φ K) :=
  (s.box.onRing φ).safe_send s

lemma UnitAt.air_unit (u : UnitAt R x) : UnitAt (air φ R) (φ x) :=
  ⟨(map_ne_zero _).mpr u.ne,
    (air_mem φ).mpr u.mem,
    by rw [← map_inv₀, air_mem]; exact u.inv_mem⟩

lemma Local.air_local (l : Local R m) : Local (air φ R) (air φ m) where
  box := l.box.air_box φ
  pocket := l.pocket.air_pocket φ
  proper := by rw [← map_one (air φ), air_le]; exact l.proper
  inv y hy g := by
    obtain ⟨x,hx,rfl⟩ := (mem_air φ).mp hy
    rw [air_mem] at g
    rw [← map_inv₀, air_mem]
    exact l.inv hx g

lemma PrimeAt.air_prime (p : PrimeAt R P) : PrimeAt (air φ R) (air φ P) where
  box := p.box.air_box φ
  pocket := p.pocket.air_pocket φ
  proper := by rw [← map_one (air φ), air_le]; exact p.proper
  prime _ _ hx hy := by
    obtain ⟨x,xr,rfl⟩ := (mem_air φ).mp hx
    obtain ⟨y,yr,rfl⟩ := (mem_air φ).mp hy
    rw [← map_mul,air_mem,air_mem,air_mem]
    exact p.prime xr yr

lemma Box.air_noeth (r : Box R) (h : Noeth R R) : Noeth (air φ R) (air φ R) :=
  (r.onRing φ).noeth_send h

lemma Lace.air_lace (h : Lace R n M f) :
    Lace (air φ R) n (air φ M) (φ f) where
  box := h.box.air_box φ
  pos := h.pos
  one := by rw [←map_one (air φ),air_le]; exact h.one
  ne := (map_ne_zero _).mpr h.ne
  eqn := by rw [←map_pow, ←air_div φ (one_le_pow₀ h.one),h.eqn,map_mul,air_atom]

lemma air_dart (one : 1 ≤ M) :
    air φ (dart R n M f) = dart (air φ R) n (air φ M) (φ f) := by
  rw [dart,map_mul,map_pow,air_div φ one,air_atom,map_inv₀,dart]

lemma Unlaces.of_air {φ : F →+* H} {σ : F ≃+* F} {τ : H ≃+* H} {w : Twist}
    (eqv : ∀ x, φ (σ x) = τ (φ x))
    (u : Unlaces (air φ R) (air φ m) τ n w) :
    Unlaces R m σ n w := by
  intro x y f h g
  rw [← air_le φ, air_dart φ g.one,w.map φ eqv,map_add,map_one,air_atom]
  have h' := h.air_lace φ
  have g' := g.air_lace φ
  rw [map_add,map_one,air_atom] at h' g'
  rw [w.map φ eqv] at g'
  exact u h' g'

lemma Bond.air_bond (b : Bond R P) : Bond (air φ R) (air φ P) := by
  refine ⟨b.prime.air_prime φ, fun h => b.pulse ((air_le φ).mp (le_trans ?_ h))⟩
  rw [Span.le_div, ←map_mul,air_le]
  silk (F := F)

lemma mem_air_equiv (σ : F ≃+* H) :
    b ∈ air σ M ↔ σ.symm b ∈ M := by
  simpa using (air_mem σ (x := σ.symm b) (M := M))

end OAI.NumberTheory.RankCircuits.XL.Silk
