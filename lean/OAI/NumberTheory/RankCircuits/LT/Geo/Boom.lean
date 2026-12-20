module

public import OAI.NumberTheory.RankCircuits.LT.Geo.Side
public import OAI.NumberTheory.RankCircuits.LT.Geo.Law
public import OAI.NumberTheory.RankCircuits.LT.Base.Product

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Geo


open XL.Auto Kernel GL2 MeasureTheory Filter Topology Set

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {K : Type} [Field K] [NumberField K]
variable {t : Flight F E}
local notation "G" => GL2 (Ade K)

abbrev Step := Multiplicative ℤ

def knob (K : Type) [Field K] [NumberField K] (a : ℝ) :
    Step →* (Ade K)ˣ where
  toFun m := Ade.dial K a ^ m.toAdd
  map_one' := by simp
  map_mul' _ _ := by simp [zpow_add]

theorem knob_scale (a : ℝ) (n : ℕ) (m : Step) :
    knob K (n*a) m = knob K a m ^ n := by
  have h : Ade.dial K (n*a) = Ade.dial K a ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_one_mul,Ade.dial_add,ih,pow_succ]
  simp only [knob, MonoidHom.coe_mk, OneHom.coe_mk, h]
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

theorem map_dial (f : F →+* K) (a) : Ade.mapU f (Ade.dial F a) = Ade.dial K a := by
  ext r : 2
  cases r
  · ext
    simp [Ade.dial]
  · simp [Ade.dial,Ade.post_apply_of_ne]

theorem map_knob (f : F →+* K) (a m) : Ade.mapU f (knob F a m) = knob K a m := by
  change Ade.mapU f (Ade.dial F a ^ m.toAdd) = _
  rw [map_zpow,map_dial]
  rfl

def boom (K : Type) [Field K] [NumberField K] (a : ℝ) : Step →* GL2 (Ade K) :=
  scalar.comp (knob K a)

theorem boom_comm (a m) (x : G) : Commute (boom K a m) x := scalar_commute ..

theorem map_boom (f : F →+* K) (a m) : Ade.mapG f (boom F a m) = boom K a m := by
  change GL2.map _ (scalar _) = _
  rw [map_scalar]
  exact congrArg scalar (map_knob ..)

theorem wall_eq (a) (r : Latch K) :
    wall K a r = boom K a r.2 * Ade.diagG r.1 := wall_apply a r

theorem map_wall (f : F →+* K) (a) (r : Latch F) :
    Ade.mapG f (wall F a r) = wall K a (GL2.map f r.1,r.2) := by
  rw [wall_eq,map_mul,map_boom,Ade.mapG_diagG,wall_eq]

theorem map_id (x : Ade K) : Ade.map (RingHom.id _) x = x := by
  ext r : 1
  rw [Ade.map_apply,Side.block_id,RingHom.id_apply]

def expand (z : Ade E) (p : Ade E × Ade E) := (z * p.1,z^2 * p.2)

@[fun_prop]
theorem continuous_expand (z : Ade E) : Continuous (expand z) := by unfold expand; fun_prop

namespace Side

variable (s : Side t K)

theorem period (x : Ade K) : (Ade.map s.σ)^[s.n] x = x := by
  ext r : 1
  have comm : Function.Semiconj (fun y : Ade K => y r) (Ade.map s.σ) (B.map r s.σ) :=
    fun y => Ade.map_apply ..
  exact (comm.iterate_right s.n x).trans ((s.sailB r).period _)

def cast (x : G) : Ade E × Ade E :=
  Prod.map (Ade.map s.j) (Ade.map s.j) (traceDet (bfold (Ade.mapG s.σ) s.n x))

@[fun_prop]
theorem continuous_cast : Continuous s.cast := by unfold cast; fun_prop

theorem cast_up (t : Flight F E) : (up t).cast = t.castUp := by
  funext x
  rw [cast, Prod.map_apply, show (up t).j = RingHom.id _ from rfl, map_id, map_id]
  rfl

theorem cast_down (t : Flight F E) : (down t).cast = t.castDown := by
  funext x
  rw [cast, show (down t).n = 1 from rfl, bfold_one, Flight.castDown, traceDet_map]
  rfl

theorem cast_whirl (x y : G) : s.cast (whirl (Ade.map s.σ) x y) = s.cast x :=
  congrArg (Prod.map (Ade.map s.j) (Ade.map s.j)) (bfold_traceDet_action _ s.period x y)

theorem cast_boom (a m) (x : G) :
    s.cast (boom K a m * x) = expand (knob E (s.n*a) m) (s.cast x) := by
  unfold cast
  dsimp only [boom,MonoidHom.coe_comp,Function.comp_apply]
  rw [bfold_scalar_mul,bfold_fixed,traceDet_scalar,← knob_scale,← map_knob s.j]
  · simp only [expand,Prod.map_apply,map_mul,map_pow]
    rfl
  · exact map_knob ..

theorem cast_diag (x : GL2 K) :
    s.cast (Ade.diagG x) = Prod.map (Ade.diag ∘ s.j) (Ade.diag ∘ s.j)
      (traceDet (bfold (GL2.map s.σ) s.n x)) := by
  have h := glmap_bfold s.σ (τ := Ade.map s.σ) Ade.diag
    (fun y => (Ade.map_diag ..).symm) s.n x
  unfold cast
  rw [← h, traceDet_map]
  simp only [Prod.map_apply',Ade.map_diag,Function.comp_apply]

end Side

end OAI.NumberTheory.RankCircuits.LT.Geo
