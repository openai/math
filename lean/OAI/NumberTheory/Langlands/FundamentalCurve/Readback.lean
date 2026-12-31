module

public import OAI.NumberTheory.Langlands.FundamentalCurve.CalibrationSpectrum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace

/-! If an additive relation has weak order preservation for strict inequalities,
then it is proportional! Here the first coordinate has an order unit normalized
to 1. -/

private theorem proportional {P : ℝ → ℝ → Prop}
    (zero : P 0 0)
    (add : ∀ {x y a b}, P x a → P y b → P (x + y) (a + b))
    (mono : ∀ {x y a b}, P x a → P y b → x < y → a ≤ b)
    {c s t} (hc : P 1 c) (hs : 0 ≤ s) (ht : P s t) :
    t = c * s := by
  have nat {x a} (h : P x a) (n : ℕ) : P (n * x) (n * a) := by
    induction n with
    | zero => simpa
    | succ n ih => simpa [add_mul] using add ih h
  have h₀ := mono zero hc zero_lt_one
  have key (n : ℕ) : (n : ℝ) * (t - c * s) ≤ c ∧ (n : ℝ) * (c * s - t) ≤ 2 * c := by
    let m := ⌊(n : ℝ) * s⌋₊
    have hm := nat hc m
    rw [mul_one] at hm
    have hn := nat ht n
    have ml : (m : ℝ) ≤ n * s := Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) hs)
    have mu : (n : ℝ) * s < m + 1 := Nat.lt_floor_add_one _
    constructor
    · linarith [mono hn (add hm hc) mu, mul_le_mul_of_nonneg_right ml h₀]
    · linarith [mono hm (add hn hc) (lt_add_of_le_of_pos ml zero_lt_one),
        mul_le_mul_of_nonneg_right mu.le h₀]

  have small {a b : ℝ} (h : ∀ n : ℕ, (n : ℝ) * a ≤ b) : a ≤ 0 := by
    by_contra! pos
    obtain ⟨n,hn⟩ := exists_nat_gt (b/a)
    exact ((div_lt_iff₀ pos).mp hn).not_ge (h n)
  exact le_antisymm (sub_nonpos.mp (small fun n => (key n).1))
    (sub_nonpos.mp (small fun n => (key n).2))

/-- Local order comparison via corrections supported elsewhere. -/
private theorem correction {X : Type} [TopologicalSpace X] {a b : Pattern X}
    (ha : Continuous a) (hb : Continuous b) {x} (hx : a x < b x) :
    ∃ d : Pattern X, Continuous d ∧ x ∉ d.carrier ∧ a ≤ b + d := by
  let d : Pattern X := {
    carrier := a.carrier ∩ {y | b y ≤ a y}
    height := fun y => max (a y - b y) 0
    isCompact := a.isCompact.inter_right (isClosed_le hb ha)
    nonneg := fun _ => le_max_right ..
    upper := ((ha.sub hb).max continuous_const).upperSemicontinuous
    support_subset := by
      intro y hy
      have i : b y < a y := lt_of_not_ge fun e => hy (max_eq_right (sub_nonpos.mpr e))
      exact ⟨Pattern.mem_carrier ((b.nonneg y).trans_lt i), i.le⟩ }
  refine ⟨d,(ha.sub hb).max continuous_const,fun i => hx.not_ge i.2, ?_, ?_⟩
  · intro y hy
    rcases le_or_gt (b y) (a y) with i|i
    · exact Or.inr ⟨hy,i⟩
    · exact Or.inl (Pattern.mem_carrier ((a.nonneg y).trans_lt i))
  · intro y
    exact sub_le_iff_le_add'.mp (le_max_left ..)


variable {k l : Type} [CommRing k] [CommRing l]
variable {G H : Ground} [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable {D : Display k} {E : Display l}
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}
variable {w : UnaryWitness T S} {e : G.Pt ≃ₜ H.Pt}

namespace Lined

variable (h : Lined w M N e)
include h

/-- Positive continuous orders are intrinsically identified by classification of
relative-invertible fractional ideals. -/
theorem profile {a : Pattern G.Pt} (ha : Continuous a) :
    ∃ b : Pattern H.Pt, Continuous b ∧
      (∀ x, e x ∈ b.carrier ↔ x ∈ a.carrier) ∧ w.eqn (M.ord a) = N.ord b := by
  let t : Compacts H.Pt := ⟨_,a.isCompact.image e.continuous⟩
  have st (x) : e x ∈ t ↔ x ∈ a.foot := e.injective.mem_set_image
  have i : EqnPositive (M.ord a) (M.m a.foot) := h.m.inv ⟨rfl,ha⟩
  rw [← w.positive, h.m_map st] at i
  obtain ⟨b,p,q⟩ := h.n.positive_iff.mp i
  exact ⟨b,p.continuous,fun x => by rw [p.carrier]; exact st x,q.symm⟩


theorem value {u a : Pattern G.Pt} {v b}
    (hu : Continuous u) (uv : w.eqn (M.ord u) = N.ord v)
    (ha : Continuous a) (ab : w.eqn (M.ord a) = N.ord b)
    {x} (hx : u x = 1) :
    b (e x) = v (e x) * a x := by
  let P (s t : ℝ) := ∃ (a : Pattern G.Pt) (b : Pattern H.Pt), a x = s ∧ b (e x) = t ∧
    Continuous a ∧ w.eqn (M.ord a) = N.ord b
  refine proportional (P := P) ?_ ?_ ?_ ⟨u,v,hx,rfl,hu,uv⟩ (a.nonneg x)
      ⟨a,b,rfl,rfl,ha,ab⟩
  · exact ⟨0,0,rfl,rfl,continuous_const,by rw [h.m.zero, h.n.zero, map_top]⟩
  · rintro _ _ _ _ ⟨p,q,rfl,rfl,pc,pq⟩ ⟨r,s,rfl,rfl,rc,rs⟩
    exact ⟨p+r,q+s,rfl,rfl,pc.add rc,by rw [h.m.add, w.mul, pq, rs, h.n.add]⟩
  · rintro _ _ _ _ ⟨p,q,rfl,rfl,pc,pq⟩ ⟨r,s,rfl,rfl,rc,rs⟩ i
    obtain ⟨d,dc,hx,le⟩ := correction pc rc i
    obtain ⟨t,_,foot,dt⟩ := h.profile dc
    have j := w.eqn.monotone (h.m.anti le)
    rw [pq, h.m.add, w.mul, rs, dt, ← h.n.add, h.n.ord_le_iff] at j

    have j' := j.2 (e x)
    rwa [Pattern.add_apply, Pattern.of_notMem ((foot x).not.mpr hx), add_zero] at j'

open TimeGroup

theorem covariance {u : Pattern G.Pt} {v}
    (hu : Continuous u) (uv : w.eqn (M.ord u) = N.ord v)
    (z : G.Z) {x} (hx : u x = 1) (hzx : u (z • x) = 1) :
    scale (w.motion z) * v (e (z • x)) = v (e x) * scale z := by
  have map : w.eqn (M.ord (u.turn z)) = N.ord (v.turn (w.motion z)) := by
    rw [← h.m.spectrum.turn, w.turn_eqn, uv, h.n.spectrum.turn]
  have c : Continuous (u.turn z) :=
    continuous_const.mul (hu.comp (Homeomorph.smul z).continuous)
  have i := h.value hu uv c map hx
  rwa [Pattern.turn_apply, Pattern.turn_apply, hzx, mul_one, ← h.smul] at i


variable [G.Places] [G.OrbitRules]

omit h [ContinuousConstSMul G.Z G.Pt] in
private theorem unit (G : Ground) [G.Places] [G.OrbitRules] (p) :
    ∃ u : Pattern G.Pt, Continuous u ∧ ∀ x ∈ G.cell p, u x = 1 := by
  let : T2Space G.Pt := Ground.OrbitRules.t2
  let s := G.cell p
  have i : IsClopen (s : Set G.Pt) := ⟨s.isCompact.isClosed, G.cell_open p⟩
  refine ⟨.const s s.isCompact 1,?_, ?_⟩
  · exact i.continuous_indicator continuous_const
  · intro x hx
    simp [Pattern.const_apply, s, hx]

variable [H.Places] [H.OrbitRules]

omit [G.Places] [G.OrbitRules] in
theorem unit_pos {u : Pattern G.Pt} {v}
    (hu : Continuous u) (uv : w.eqn (M.ord u) = N.ord v)
    {x} (hx : u x = 1) : 0 < v (e x) := by
  obtain ⟨b,bc,b1⟩ := unit H (H.place (e x))
  obtain ⟨a,ac,_,ba⟩ := h.symm.profile bc
  have ab : w.eqn (M.ord a) = N.ord b := by
    rw [← ba]
    exact w.eqn.apply_symm_apply _
  have i := h.value hu uv ac ab hx
  rw [b1 _ rfl] at i
  exact (v.nonneg _).lt_of_ne fun bad => by rw [← bad, zero_mul] at i; exact one_ne_zero i


private theorem scale_le (z : G.Z) : scale z ≤ scale (w.motion z) := by
  obtain ⟨u,uc,u1⟩ := unit G none
  obtain ⟨v,vc,_,uv⟩ := h.profile uc
  obtain ⟨x,hx,m⟩ := (G.cell none).isCompact.exists_isMaxOn (G.cell_nonempty _)
      (vc.comp e.continuous).continuousOn
  have zx : z • x ∈ G.cell none := (G.stamp_smul z x).trans hx
  have i := h.covariance uc uv z (u1 _ hx) (u1 _ zx)
  apply le_of_mul_le_mul_left _ (h.unit_pos uc uv (u1 _ hx))
  rw [← i, mul_comm (v (e x))]
  exact mul_le_mul_of_nonneg_left (m zx) (scale_pos _).le

theorem scale_eq (z : G.Z) : scale (w.motion z) = scale z := by
  have p : scale (w.motion z) ≤ scale (w.motion.symm (w.motion z)) := h.symm.scale_le _
  rw [w.motion.symm_apply_apply] at p
  exact p.antisymm (h.scale_le z)


theorem local_units :
    ∃ c : Option Nat.Primes → ℝ, (∀ v, 0 < c v) ∧
      ∀ a : Pattern G.Pt, Continuous a →
        ∃ b, MatchOrder e (c ∘ G.place) a b ∧ w.eqn (M.ord a) = N.ord b := by
  choose u uc u1 using unit G
  choose v _ _ uv using fun p => h.profile (uc p)
  choose x hx using G.cell_nonempty
  let c p := v p (e (x p))
  have uniform (p) (y) (i : G.place y = p) : v p (e y) = c p := by
    obtain ⟨z,rfl⟩ := (Ground.OrbitRules.place_eq _ _).mp ((show G.place (x p) = p from hx p).trans i.symm)
    have j := h.covariance (uc p) (uv p) z (u1 p _ (hx p)) (u1 p _ i)
    rw [h.scale_eq, mul_comm _ (scale z)] at j
    exact mul_left_cancel₀ (scale_pos z).ne' j
  refine ⟨c,fun p => h.unit_pos (uc p) (uv p) (u1 p _ (hx p)),?_⟩
  intro a ca
  obtain ⟨b,_,foot,ab⟩ := h.profile ca
  refine ⟨b,⟨foot,fun y => ?_⟩,ab⟩
  rw [h.value (uc _) (uv _) ca ab (u1 _ y (G.mem_cell .. |>.mpr rfl)), uniform _ _ rfl]
  rfl

end Lined
end OAI.NumberTheory.Langlands.FundamentalCurve


namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Display TopologicalSpace Topology TimeGroup

variable {G H : Ground}

namespace Ground
variable (G) [G.Places] [G.OrbitRules]

/-- Time and the images of compact-place points detect the topology. -/
theorem continuous_motion {X : Type*} [TopologicalSpace X] {f : X → G.Z}
    (ct : Continuous (fun x => (f x).1))
    (cp : ∀ p : G.Pt, Continuous (fun x => f x • p)) :
    Continuous f := by
  let : ContinuousSMul G.Z G.Pt := OrbitRules.continuous
  let : T2Space G.Pt := OrbitRules.t2
  have cf : Continuous (fun k : G.K => fun p : G.Pt => ((1,k) : G.Z) • p) :=
    continuous_pi fun _ => (continuous_const.prodMk continuous_id).smul continuous_const
  have i : Function.Injective (fun k : G.K => fun p : G.Pt => ((1,k) : G.Z) • p) := by
    intro a b h
    have j := OrbitRules.separates (((1,a) : G.Z)⁻¹ * (1,b)) (fun p => by
        rw [mul_smul, inv_smul_eq_iff]; exact (congrFun h p).symm) (by simp)
    exact congrArg Prod.snd (inv_mul_eq_one.mp j)
  refine ct.prodMk ((cf.isClosedEmbedding i).isEmbedding.continuous_iff.mpr (continuous_pi ?_))
  intro p
  have z : Continuous (fun x => (((f x).1⁻¹,1) : G.Z) • (f x • p)) :=
    (ct.inv.prodMk continuous_const).smul (cp p)
  refine z.congr (fun x => ?_)
  rw [← mul_smul]
  exact congrArg (· • p) (Prod.ext (by simp) (by simp))


/-- Positive time periods. -/
def periods (p : G.Pt) : Set ℝ :=
  {t | 0 < t ∧ ∃ z : G.Z, z • p = p ∧ z.1.toAdd = t}

private theorem least {p q} (h : G.place p = some q) :
    IsLeast (G.periods p) (Real.log q.val) := by
  have pos := log_prime_pos q
  have i := OrbitRules.time_finite _ _ h
  refine ⟨⟨pos,(i _).mpr ⟨1,by simp⟩⟩,?_⟩
  rintro t ⟨ht,hz⟩
  obtain ⟨n,rfl⟩ := (i t).mp hz
  apply le_mul_of_one_le_left pos.le
  have hn := pos_of_mul_pos_left ht pos.le
  have : (0 : ℤ) < n := by exact_mod_cast hn
  exact_mod_cast show (1 : ℤ) ≤ n from this

theorem label_prime (p q) :
    G.place p = some q ↔ IsLeast (G.periods p) (Real.log q.val) := by
  refine ⟨G.least,fun i => ?_⟩
  cases h : G.place p with
  | none =>
    obtain ⟨t,ht,lt⟩ := exists_between (log_prime_pos q)
    exact (lt.not_ge (i.2 ⟨ht,OrbitRules.time_infinite _ h t⟩)).elim
  | some q' =>
    have j := Real.log_injOn_pos
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr q'.property.pos))
      (Set.mem_Ioi.mpr (Nat.cast_pos.mpr q.property.pos)) ((G.least h).unique i)
    rw [Subtype.ext (Nat.cast_inj.mp j)]

end Ground


namespace Marks

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {k l : Type} [CommRing k] [CommRing l] {D : Display k} {E : Display l}
variable {M : Marks X D} {N : Marks Y E}

theorem Law.ord_le (m : M.Law) (a I) :
    M.ord a ≤ I ↔ ∀ b, a.Envelope b → M.ord b ≤ I := by
  refine ⟨fun i _ e => (m.anti e.le).trans i, ?_⟩
  intro h X x hx
  obtain ⟨b,e,hb⟩ := m.envelope hx
  exact h b e X hb

/-- Preservation of continuous orders implies preservation of all. -/
theorem extend_ord_map (m : M.Law) (n : N.Law) (r : D.Eqn ≃o E.Eqn)
    (t : Pattern.Twist Y X)
    (h : ∀ a : Pattern X, Continuous a → r (M.ord a) = N.ord (a.twist t))
    (a : Pattern X) :
    r (M.ord a) = N.ord (a.twist t) := by
  suffices ∀ J, r (M.ord a) ≤ J ↔ N.ord (a.twist t) ≤ J from
    le_antisymm ((this _).mpr le_rfl) ((this _).mp le_rfl)
  intro J
  obtain ⟨I,rfl⟩ := r.surjective J
  rw [r.le_iff_le, m.ord_le, n.ord_le]
  constructor
  · intro i b e
    have d := e.twist t.symm
    rw [Pattern.twist_symm] at d
    have z := r.monotone (i _ d)
    rwa [h _ d.cutoff.continuous, Pattern.symm_twist] at z
  · intro i b e
    rw [← r.le_iff_le, h _ e.cutoff.continuous]
    exact i _ (e.twist t)

end Marks


namespace Lined

variable {k l : Type} [CommRing k] [CommRing l]
variable [ContinuousConstSMul G.Z G.Pt] [ContinuousConstSMul H.Z H.Pt]
variable {D : Display k} {E : Display l}
variable {M : Marks G.Pt D} {N : Marks H.Pt E}
variable {T : G.Z → DisplayMap D D} {S : H.Z → DisplayMap E E}
variable {w : UnaryWitness T S} {e : G.Pt ≃ₜ H.Pt}
variable [G.Places] [G.OrbitRules] [H.Places] [H.OrbitRules]

variable (h : Lined w M N e)
include h

theorem time (z : G.Z) : (w.motion z).1.toAdd = z.1.toAdd :=
  Real.exp_injective (h.scale_eq z)

theorem continuous : Continuous w.motion := by
  apply H.continuous_motion
  · exact continuous_fst.congr (fun z =>
      (congrArg Multiplicative.ofAdd (h.time z)).symm)
  · let : ContinuousSMul G.Z G.Pt := Ground.OrbitRules.continuous
    intro p
    obtain ⟨p,rfl⟩ := e.surjective p
    exact (e.continuous.comp (continuous_id.smul continuous_const)).congr (fun z => h.smul z p)

theorem place (p) : H.place (e p) = G.place p := by
  have i : H.periods (e p) = G.periods p := by
    ext t
    unfold Ground.periods
    simp only [Set.mem_ofPred_eq]
    rw [w.motion.surjective.exists]
    simp only [h.time, ← h.smul, e.injective.eq_iff]
  exact Option.ext fun q => by rw [H.label_prime, G.label_prime, i]


end Lined

namespace Ground
variable [G.Places] [G.OrbitRules]

theorem continuous_by_place (G) [Places G] [OrbitRules G] (c : Option Nat.Primes → ℝ) :
    Continuous (c ∘ G.place) :=
  continuous_def.mpr fun U _ => isOpen_iff_forall_mem_open.mpr fun x hx =>
    ⟨_,fun y i => show c (G.place y) ∈ U from by rw [G.mem_cell .. |>.mp i]; exact hx,
      G.cell_open (G.place x),rfl⟩

/-- Twist moving unary orders forward. -/
def ptPush (e : G.Pt ≃ₜ H.Pt) (c : Option Nat.Primes → ℝ) (hc : ∀ v, 0 < c v) :
    Pattern.Twist H.Pt G.Pt where
  base := e.symm
  factor y := c (G.place (e.symm y))
  pos _ := hc _
  continuous := (G.continuous_by_place c).comp e.symm.continuous

theorem ptPush_match (e : G.Pt ≃ₜ H.Pt) (c hc a) :
    MatchOrder e (c ∘ G.place) a (a.twist (ptPush e c hc)) := by
  constructor <;> simp [ptPush]

end Ground


/-- The recovery argument on a unary display, from classified orders and closed loci.
Used both before and after separation. -/
theorem haveReadback : HaveReadback where
  readback := by
    intro k l _ _ G H _ _ _ _ _ _ D E T S M N m n w
    obtain ⟨e,p⟩ := w.match_points m.spectrum n.spectrum
    have h : Lined w M N e := ⟨m,n,p⟩
    obtain ⟨c,pos,map⟩ := h.local_units
    refine ⟨{ continuous := h.continuous
              continuous_symm := h.symm.continuous
              scale_eq := h.scale_eq
              pt := e
              place := h.place
              equivariant := h.smul
              patch := p
              factor := c
              pos := pos
              unary := fun a => ⟨_,Ground.ptPush_match _ _ pos a,?_⟩ }⟩
    apply Marks.extend_ord_map m.toLaw n.toLaw
    intro b cb
    obtain ⟨d,bd,j⟩ := map b cb
    rwa [← bd.unique (Ground.ptPush_match e c pos b) e.surjective]

end OAI.NumberTheory.Langlands.FundamentalCurve
