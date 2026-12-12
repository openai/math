module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.ComponentStep
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds.FormalBranches
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.CompositeHeights.Palette

/-!
# Down in the cellar

Motion laws. Then a crude estimate at a fixed level and pitch,
including an evaluation estimate on the base, using room lifting.

Costs; compare also CompositeHeights.Palette (includes adaptation;
reusing).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds

open MarkedSystems Arith Real

@[expose] public section

lemma lamp (v : Town) : 0 ≤ v.arch 1 := v.arch_nonneg zero_le_one

lemma toll (v : Town) (x : qbar) : 0 ≤ fee v x :=
  CompositeHeights.fee_nonneg v x

lemma fee_abv (v : Town) (x : qbar) : v.abv x ≤ exp (fee v x) :=
  CompositeHeights.fee_ok v x

lemma toll_value (v : Town) (x : qbar) : ‖v.cHom x‖ ≤ exp (fee v x) := by
  simpa using fee_abv v x

variable {A : Type} [CommRing A] {T : Finset A} {C : PuncturedLineData A} {c : A}
  {b : A →+* qbar} {v : Town}

lemma warm : v.arch 1 ≤ start T b v :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => toll ..)

lemma start_nn : 0 ≤ start T b v :=
  (lamp _).trans warm

lemma start_mono {U} (le : T ⊆ U) : start T b v ≤ start U b v := by
  unfold start
  gcongr
  intros; exact toll ..

lemma start_here (a : A) : fee v (b a) ≤ start {a} b v := by
  simpa [start] using le_add_of_nonneg_left (a := fee v (b a)) (lamp v)

lemma chord_nn : 0 ≤ chord C c b v :=
  Finset.sum_nonneg fun _ _ => toll ..

lemma chord_fee {a} (h : a ∈ C.holes) :
    fee v ((b c - b a)⁻¹) ≤ chord C c b v :=
  Finset.single_le_sum (f := fun a => fee v ((b c - b a)⁻¹)) (fun _ _ => toll ..) h

section Costs

variable {I : Type} {V : I → Town}

structure Floor (A : Type) [CommRing A] (V : I → Town) where
  b : I → (A →+* qbar)
  extra : I → ℝ
  nonneg (i) : 0 ≤ extra i

namespace Floor

variable (L : Floor A V)

def base (T : Finset A) (i : I) := start T (L.b i) (V i) + L.extra i

lemma start_le (i) : start T (L.b i) (V i) ≤ L.base T i :=
  le_add_of_nonneg_right (L.nonneg _)

lemma extra_le (i) : L.extra i ≤ L.base T i :=
  le_add_of_nonneg_left start_nn

lemma nn (i) : 0 ≤ L.base T i :=
  start_nn.trans (L.start_le _)

lemma mono {U} (le : T ⊆ U) (i) : L.base T i ≤ L.base U i := by
  unfold base; gcongr; exact start_mono le

def purse : CircuitCosts V where
  good f := (∀ i, 0 ≤ f i) ∧
    ∃ (N : ℕ) (T : Finset A), 0 < N ∧ ∀ i, f i ≤ N * L.base T i
  nn h := h.1
  heat := ⟨fun i => lamp _, 1, ∅, by decide,
    fun i => by simpa using warm.trans (L.start_le (T := ∅) i)⟩
  add := by
    classical
    rintro _ _ ⟨a,N,T,h,ha⟩ ⟨b,M,U,k,hb⟩
    refine ⟨fun i => add_nonneg (a i) (b i), N+M, T ∪ U, by omega, fun i => ?_⟩
    refine (add_le_add (ha i) (hb i)).trans ?_
    rw [Nat.cast_add,add_mul]
    gcongr
    · exact L.mono Finset.subset_union_left _
    · exact L.mono Finset.subset_union_right _

lemma ok (T : Finset A) : L.purse.good (L.base T) :=
  ⟨fun i => L.nn i, 1, T, by decide, by simp⟩

lemma paid (a : A) : Paid L.purse (fun i => (V i).cHom (L.b i a)) :=
  ⟨_, L.ok {a}, fun i => (toll_value ..).trans
    (exp_le_exp.mpr ((start_here _).trans (L.start_le i)))⟩

lemma zero : L.purse.good (fun _ => 0) :=
  ⟨fun _ => le_rfl, 1, ∅, by decide, fun i => by simpa using L.nn (T := ∅) i⟩

lemma scale {a} (h : L.purse.good a) (n : ℕ) : L.purse.good (fun i => n * a i) := by
  induction n with
  | zero => simpa using L.zero
  | succ n ih => simpa [add_mul] using L.purse.add ih h

end Floor
end Costs
end

open PowerSeries LaurentSeries

variable {A : Type} [CommRing A] {m : Option (Sheet A)}

section

variable {R D : Type} [CommRing R] [CommRing D]

lemma rail_ext (r : R →+* A) (hr : r.Etale)
    {f g : A →+* D} {J : Ideal D} (nil : J ^ 2 = 0)
    (gap : ∀ y, f y - g y ∈ J) (agree : f.comp r = g.comp r) :
    f = g := by
  let := r.toAlgebra
  let := (g.comp r).toAlgebra
  have : Algebra.Etale R A := hr
  let F : A →ₐ[R] D := { f with commutes' := DFunLike.congr_fun agree }
  let G : A →ₐ[R] D := { g with commutes' := fun _ => rfl }
  have e : F = G := Algebra.FormallyUnramified.ext J ⟨2,nil⟩
    (fun y => (Ideal.Quotient.mk_eq_mk_iff_sub_mem ..).mpr (gap y))
  exact congrArg AlgHom.toRingHom e

end

lemma detect_spin {I : Type} {V : I → Town}
    {u : ∀ i, Port (V i)} {n : ℕ}
    {β : ∀ i, A →+* Port (V i)}
    {φ : ∀ i, A →+* (Port (V i))⟦X⟧}
    (hu : ∀ i, ‖u i‖ ≤ 1) (hn : 0 < n)
    (s : ∀ i, Spin m (β i) (C (u i) * X ^ n) (φ i)) :
    Detects {y | Easy φ y} := by
  intro D _ f g J nil gap h
  have frozen y (k : ∀ i, φ i y = C (β i y)) : f y = g y :=
    h y (Easy.const (fun i => by rw [(s i).const]; exact k i))
  cases m with
  | none => exact RingHom.ext fun y => frozen y (fun i => DFunLike.congr_fun (s i).moves y)
  | some t =>
    refine rail_ext t.ψ t.et nil gap (Polynomial.ringHom_ext
      (fun a => frozen _ (fun i => (s i).moves.1 a))
      (h _ ⟨n-1,u,hu,fun i => ?_⟩))
    rw [(s i).const, Nat.sub_add_cancel hn]
    exact (s i).moves.2

public theorem motionLaws [Algebra ℚ A] [Algebra.Smooth ℚ A]
    (m : Option (Sheet A)) : MotionLaws A m where
  spec := gx_motion m
  still := by rintro rfl b x; rw [gx_still]; rfl
  algebraic := fun b => gx_algebraic m b
  nf := gx_nf m
  arch := fun h => gx_disk h
  height x := by
    let I := (A →+* qbar) × Town
    let V : I → Town := Prod.snd
    let L : Floor A V := ⟨Prod.fst,fun _ => 0, fun _ => le_rfl⟩
    let φ := fun i : I => (PowerSeries.map (V i).cHom).comp (spin m i.1)
    have s (i : I) : Spin m ((V i).cHom.comp (L.b i)) (C 1 * X ^ 1) (φ i) := by
      simpa [L] using (spin_spec m i.1).map (V i).cHom
    have paid y : Paid L.purse (fun i => constantCoeff (φ i y)) := by
      simp_rw [fun i => (s i).const]
      exact L.paid y
    obtain ⟨d,hd,h⟩ := Shuttle.implicit_slope L.purse φ paid
      (detect_spin (by simp) (by decide) s)
    obtain ⟨a,ha,k⟩ := h x
    obtain ⟨N,T,_,bar⟩ := (L.purse.add ha hd).2
    refine ⟨N,T,fun b v j => ?_⟩
    by_cases zero : (gx m b x).coeff j = 0
    · rw [zero,map_zero]; exact exp_nonneg _
    obtain ⟨nn,z⟩ := (gx_motion m b).support x j zero
    obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le nn
    have eq : j = Pi.single true (n : ℤ) := by ext (_|_) <;> simp [hn,z]
    let i : I := (b,v)
    have bound : a i + d i ≤ N * start T b v := by simpa [Floor.base,L,V,i] using bar i
    rw [hn,Int.cast_natCast,eq,gx_eq,RingHom.comp_apply,coeff_forward,
      ← Emb.norm_cHom, ← coeff_map, mul_add, mul_one]
    refine (k i n).trans (exp_le_exp.mpr (add_le_add ?_ ?_))
    · exact (le_add_of_nonneg_right (L.purse.nn hd i)).trans bound
    gcongr
    exact (le_add_of_nonneg_left (L.purse.nn ha i)).trans bound

lemma measure {v : Town} {f : (Port v)⟦X⟧} {a d s : ℝ}
    (h : ∀ n, ‖coeff n f‖ ≤ exp (a + d*n))
    (le : d + v.arch 1 ≤ s)
    {x} (hx : Deep s x) :
    Reads (ladle f) x ∧ ‖here (ladle f) x‖ ≤ exp (a + v.arch 1) := by
  have fl : Floats (ladle f) d :=
    floats_of_bound fun n => by rw [coeff_ladle]; exact h n
  have reads := fl (hx.mono ((le_add_of_nonneg_right (lamp v)).trans le))
  refine ⟨reads, ?_⟩
  have sum : HasSum (fun n => coeff n f * x ^ n) (here (ladle f) x) := by
    have ord : (ladle f).HasOrder 0 := hasOrder_coe _
    have off (i : ℤ) (hi : i ∉ Set.range (fun n : ℕ => (n : ℤ))) :
        (ladle f).coeff i * x ^ i = 0 :=
      by rw [ord.coeff_eq_zero (lt_of_not_ge fun ge =>
        hi ⟨_, Int.toNat_of_nonneg ge⟩),zero_mul]
    have := (Int.ofNat_injective.hasSum_iff off).mpr reads.hasSum
    simpa [Function.comp_def,coeff_ladle] using this
  have term n : ‖coeff n f * x ^ n‖ ≤ exp a * exp (-v.arch 1) ^ n := by
    rw [norm_mul,norm_pow]
    apply (mul_le_mul (h n)
      (pow_le_pow_left₀ (norm_nonneg _) (hx.mono le).2.le n) (by positivity) (exp_nonneg _)).trans
    rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, ← exp_add]
    apply le_of_eq; congr 1; ring
  by_cases k : v.base = none
  · rw [show v.arch 1 = 1 by simp [Emb.arch,k]] at term ⊢
    rw [exp_add]
    have lt : exp (-1) < 1 := by simp
    apply (sum.norm_le_of_bounded
      ((hasSum_geometric_of_lt_one (exp_nonneg _) lt).mul_left (exp a)) term).trans
    gcongr
    rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0 < 1 - exp (-1)),
      mul_sub,mul_one,← exp_add]
    simp; linarith [twin]
  have := completedAt.isUltrametricDist k
  rw [← sum.tsum_eq]
  exact (IsUltrametricDist.norm_tsum_le _).trans (ciSup_le (fun i => by
    simpa [Emb.arch,k] using term i))

variable {C : PuncturedLineData A} {c : A} {G : Type} [Group G] {F : Torsor C.B G} {e : ℕ+}

@[expose] public section

/-- Data at a place for sampling one line. -/
structure Site (C : PuncturedLineData A) (c : A) where
  b : A →+* qbar
  clean : Clear C c b
  v : Town
  u : Port v
  unit : ‖u‖ ≤ 1

namespace Site

variable (i : Site C c)

abbrev field := Port i.v

def base := i.v.cHom.comp i.b

abbrev Strands (m : Option (Sheet A)) (F : Torsor C.B G) (e : ℕ+)
    (p : F →+* i.field⸨X⸩) := Strand m c i.base e i.u F p

abbrev Threads (m : Option (Sheet A)) (e : ℕ+) (p : C.B →+* i.field⸨X⸩) :=
  Thread m C c i.base e i.u p

def floor : Floor A (fun i : Site C c => i.v) where
  b := b
  extra j := chord C c j.b j.v
  nonneg _ := chord_nn

def basic (T : Finset A) : ℝ := start T i.b i.v + chord C c i.b i.v

lemma nn (T : Finset A) : 0 ≤ i.basic T := floor.nn i

lemma mono {T T' : Finset A} (le : T ⊆ T') : i.basic T ≤ i.basic T' :=
  floor.mono le i

end Site

def depth {K : Type} [NormedField K] (x : K) : ℝ := - log ‖x‖

lemma Deep.le_depth {K : Type} [NormedField K] {d} {x : K} (h : Deep d x) :
    d ≤ depth x :=
  (deep_iff.mp h).2.le

/-- At the indicated depth, all strands float, and base evaluations are controlled. -/
structure Stores (m : Option (Sheet A)) (c : A) (F : Torsor C.B G)
    (e : ℕ+) (s : Site C c → ℝ) : Prop where
  exists_strand (i : Site C c) : ∃ p, i.Strands m F e p
  floats (i : Site C c) {p} : i.Strands m F e p → FloatsAll p (s i)
  cost (y : C.B) : ∃ (M : ℕ) (T : Finset A), ∀ (i : Site C c),
    ∀ {p}, i.Threads m e p → ∀ {x : i.field}, Deep (s i) x →
      ‖here (p y) x‖ ≤ exp (M * (i.basic T + depth x))

end

namespace CompressionTheory

variable (m) (r : Room c F e)

abbrev Qty := ∀ i : Site C c, r.ShearCalibration m i.b i.v.cHom i.u

variable {m r} (q : Qty m r)

def arc (i) := (q i).arc

lemma enter (i) :
    (arc q i).comp r.rail =
      Polynomial.eval₂RingHom (turn m i.base e i.u) X :=
  (q i).stem

lemma detect : Detects {y | Easy (arc q) y} := by
  intro D _ f g J nil gap h
  apply rail_ext r.rail r.rail_etale nil gap
  let w := r.rail.comp Polynomial.C
  have fw : f.comp w = g.comp w := by
    refine detect_spin (fun i : Site C c => i.unit) e.pos (fun i => turn_spec m i.base e i.u)
      _ _ J nil (fun y => gap _) ?_
    rintro y ⟨n,u,t,k⟩
    apply h (w y)
    refine ⟨n,u,t, fun i => ?_⟩
    have eq : arc q i (w y) = turn m i.base e i.u y :=
      (DFunLike.congr_fun (enter q i) (Polynomial.C y)).trans (Polynomial.eval₂_C ..)
    rw [eq]; exact k i
  refine Polynomial.ringHom_ext (DFunLike.congr_fun fw) ?_
  apply h (r.rail Polynomial.X)
  refine ⟨0,fun _ => 1,by simp,fun i => ?_⟩
  simp [← RingHom.comp_apply, enter]

lemma paid (y : r.E) :
    Paid Site.floor.purse (fun i => constantCoeff (arc q i y)) := by
  let f i := (Site.v i).cHom.comp (q i).δ
  have eq i : (f i).comp r.rail = Polynomial.eval₂RingHom (Site.base i) 0 := by
    unfold f
    rw [RingHom.comp_assoc,(q i).centered]
    refine Polynomial.ringHom_ext ?_ ?_ <;> simp [Site.base]
  simp_rw [arc, Room.ShearCalibration.co]
  apply Paid.integral f _ (Algebra.IsIntegral.isIntegral (R := r.D) y)
  let g i := (f i).comp (algebraMap r.D r.E)
  let entrance := fun i : Site C c => Polynomial.eval₂RingHom i.base 0
  have read i z : g i (algebraMap (Polynomial A) r.D z) = entrance i z :=
    DFunLike.congr_fun (eq i) z
  refine Paid.away (shade C c e) g ?_ ?_
  · simp_rw [read]
    apply Paid.poly entrance
    · intro a
      simpa [entrance,Site.base,Site.floor] using
        (Site.floor (C := C) (c := c)).paid a
    · simp [entrance,Paid.zero]
  classical
  simp_rw [read, entrance, Polynomial.coe_eval₂RingHom, eval_shade,
    zero_pow e.pos.ne', zero_add, ← Finset.prod_inv_distrib]
  refine Paid.prod (fun j hj => ⟨_, Site.floor.ok ∅, fun i => ?_⟩)
  unfold Site.base
  dsimp only
  rw [RingHom.comp_apply,RingHom.comp_apply, ← map_sub, ← map_inv₀]
  exact (toll_value ..).trans (exp_le_exp.mpr
    ((chord_fee (Finset.mem_of_mem_erase hj)).trans (Site.floor.extra_le i)))

def rope (i) := (q i).k.comp r.take

/-- From arc to punctured: pole. -/
lemma shed (y : F) :
    ∃ x n, ∀ i, rope q i y =
      ladle (arc q i x) * HahnSeries.single (-(n : ℕ) : ℤ) 1 := by
  obtain ⟨x,n,_,h⟩ := r.sweep (r.take y)
  refine ⟨x,n,fun i => ?_⟩
  have eq : rope q i y * ladle X ^ n = ladle (arc q i x) :=
    h _ _ (Room.ladle_arc (q i).stem) (q i).lift
  rw [← eq,mul_assoc]
  simp [ladle_X,HahnSeries.single_pow,HahnSeries.single_mul_single]

variable [Algebra ℚ A] [Algebra.Smooth ℚ A]

include q in
lemma stores :
    ∃ (N : ℕ) (T : Finset A), 0 < N ∧ Stores m c F e (fun i => N * i.basic T) := by
  let := r.rail.toAlgebra
  let := (r.rail.comp (algebraMap ℚ (Polynomial A))).toAlgebra
  have : Algebra.Etale (Polynomial A) r.E := r.rail_etale
  have : Algebra.FiniteType ℚ (Polynomial A) := .trans (S := A) inferInstance inferInstance
  have : Algebra.FiniteType ℚ r.E := .trans (S := Polynomial A) inferInstance inferInstance
  let P := (Site.floor (C := C) (c := c)).purse
  obtain ⟨d,hd,h⟩ := Shuttle.implicit_slope P (arc q) (paid q) (detect q)
  obtain ⟨N,T,pos,bar⟩ := (P.add hd P.heat).2
  have bound (y : F) : ∃ (M : ℕ) (U : Finset A), ∀ (i : Site C c),
      ∀ {x : i.field}, Deep (N * i.basic T) x →
        Reads (rope q i y) x ∧ ‖here (rope q i y) x‖ ≤ exp (M * (i.basic U + depth x)) := by
    obtain ⟨z,n,eq⟩ := shed q y
    obtain ⟨a,ha,k⟩ := h z
    obtain ⟨M,U,_,cost⟩ := (P.add ha P.heat).2
    refine ⟨M+n,U,fun i x hx => ?_⟩
    obtain ⟨reads,small⟩ := measure (k i) (bar i) hx
    have mono : Reads (HahnSeries.single (-(n:ℤ)) 1) x := floats_single _ _ hx
    rw [eq]
    refine ⟨reads.mul mono,?_⟩
    rw [here_mul reads mono,norm_mul,here_single,one_mul,zpow_neg,zpow_natCast,norm_inv,norm_pow]
    have cost' : a i + i.v.arch 1 ≤ M * i.basic U := cost i
    have size : (‖x‖ ^ n)⁻¹ = exp (n * depth x) := by
      rw [depth,mul_neg,exp_neg,exp_nat_mul,exp_log (norm_pos_iff.mpr hx.1)]
    rw [size]
    refine (mul_le_mul_of_nonneg_right (small.trans (exp_le_exp.mpr cost')) (exp_nonneg _)).trans ?_
    have dn : 0 ≤ depth x :=
      (mul_nonneg (Nat.cast_nonneg _) (i.nn T)).trans hx.le_depth
    rw [← exp_add, exp_le_exp, mul_add, Nat.cast_add]
    have := i.nn U
    gcongr <;> simp
  have strands i : (i : Site C c).Strands m F e (rope q i) := (q i).cut
  refine ⟨N,T,pos,fun i => ⟨_, strands i⟩, ?_, ?_⟩
  · intro i p hp y x hx
    obtain ⟨g,rfl⟩ := Strand.transitive (strands i) hp
    obtain ⟨_,_,k⟩ := bound (F.act g⁻¹ y)
    exact (k i hx).1
  intro y
  obtain ⟨M,U,k⟩ := bound (algebraMap C.B F y)
  refine ⟨M,U,fun i p hp x hx => ?_⟩
  rw [Thread.unique hp (strands i)]
  exact (k i hx).2

end CompressionTheory

public theorem cellar [Puiseux.RootLaw] [Algebra ℚ A] [Algebra.Smooth ℚ A] [Finite G]
    (m : Option (Sheet A)) (F : Torsor C.B G) (he : Pitch C c G e) :
    ∃ (N : ℕ) (T : Finset A), 0 < N ∧ Stores m c F e (fun i => N * i.basic T) := by
  obtain ⟨r⟩ := room_exists F he
  exact CompressionTheory.stores fun i => (r.bow m i.clean i.v.cHom i.u).some

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.PuiseuxBounds
