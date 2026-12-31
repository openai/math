module

public import OAI.NumberTheory.Langlands.LatticeModifications.Outpost.Frost

/-! Batch deletion: cost of unmirroring deep sensors. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Batch

open scoped Ac
open Filter _root_.Topology Point PointJob

variable {I : Type} {U : UFrame I}

def Bits (U : UFrame I) (β : I → ℝ) : Prop :=
  (∀ i, 0 < β i) ∧ ∀ ε > 0, ∀ᶠ i in U.f, β i < ε

lemma bits (U : UFrame I) [U.CI] : ∃ β, Bits U β := by
  obtain ⟨f,h⟩ := UFrame.CI.exists_tendsto U
  exact ⟨_,fun i => one_div_pos.mpr (add_pos_of_nonneg_of_pos (Nat.cast_nonneg (f i)) one_pos),
    fun ε he => (tendsto_one_div_add_atTop_nhds_zero_nat.comp h).eventually (gt_mem_nhds he)⟩

/-- Fixed slack shrinking size safety margin. -/
lemma room {z η θ : ℝ} (h : η < θ) :
    ∃ c : ℝ, 0 < c ∧ c < 1 ∧ z + η < (1-c) * (z+θ) := by
  have ct : Continuous (fun c : ℝ => (1-c) * (z+θ)) := by fun_prop
  exact ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Set.Ioi 0)).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)).and
      (ct.continuousWithinAt.tendsto.eventually (lt_mem_nhds (by simpa))))).exists

variable [GenericKit.{0}] {B : Backdrop}

abbrev Job (O : I → Outpost B) (a : I → B.N) :=
  PointJob (fun i => (O i).C) (fun i => (O i).cast (a i))

abbrev Thread (O : I → Outpost B) (a : I → B.N) :=
  ∀ i, (O i).sys.pred (a i)

variable {O : I → Outpost B} {a w : I → B.N} {P : Job O a} {Q : Job O w}
  {h : ∀ i, Hinge (a i) (w i)} {d : ∀ i, Die (h i)}
  {K : Thread O w} {x : Thread O a} {j c η θ : ℝ}

def Coat (U : UFrame I) (P : Job O a) (Q : Job O w) (h : ∀ i, Hinge (a i) (w i)) :=
  Overcoat P Q U (fun i => (O i).seam (h i)) (fun i => (h i).fee)

def Sound (O : I → Outpost B) (d : ∀ i, Die (h i)) :=
  ∀ i, (d i).Sound (O i).sys.mass

open Outpost.Forge

lemma turn (coat : Coat U P Q h) (s : Sound O d) :
    Turn P Q U (fun i => (O i).seam (h i)) (fun i => (h i).fee)
      (fun i => mark (O i) (d i) (s i)) :=
  ⟨coat,fun _ => serves ..⟩

def Sugar (U : UFrame I) (P : Job O a) (d : ∀ i, Die (h i)) (K : Thread O w)
    (x : Thread O a) (c : ℝ) : Prop :=
  ∀ δ > 0, ∀ᶠ i in U.f, ∃ ε < δ * P.mass i, ε ≤ δ * P.unit i ∧
    Sweet _ ((d i).impress (O i).sys (K i)) (x i) c ε

lemma strong (coat : Coat U P Q h) (s : Sound O d) (hj : 0 < j) (pc : 0 < c)
    (sweet : Sugar U P d K x c) (big : Q.Strong U j K) : P.Strong U j x := by
  intro δ hd
  let t := c/2*δ/2
  have ht : 0 < t := half_pos (mul_pos (half_pos pc) hd)
  have hi := (turn coat s).strong hj big t ht
  filter_upwards [hi,sweet _ (div_pos ht hj)] with i hi e
  obtain ⟨ε,slack,_,w⟩ := e
  have g := (tendsto_id.const_mul_atTop hj).eventually ((O i).frost_deep w slack)
  filter_upwards [hi,g] with D hi g y hy
  apply le_of_mul_le_mul_left ((g y).trans ?_) (half_pos pc)
  have k := hi _ ⟨y,hy,rfl⟩
  rw [Outpost.Forge.cast_eq, mirror_eq] at k
  apply (add_le_add k le_rfl).trans_eq
  change t * P.mass i * D + t / j * P.mass i * (j * D) = _
  rw [← mul_assoc, mul_right_comm _ (P.mass i) j, div_mul_cancel₀ _ hj.ne']
  unfold t
  ring

lemma small (coat : Coat U P Q h) (s : Sound O d) (sc : c < 1)
    (room : P.r j + η < (1-c) * (P.r j + θ))
    (sweet : Sugar U P d K x c) (big : Q.Small U j K η) : P.Small U j x θ := by
  intro ε he
  let z := P.r j
  let δ := ((1-c)*(z+θ) - (z+η))/2
  have hd := show 0 < δ from half_pos (sub_pos.mpr room)
  have t := turn coat s
  filter_upwards [t.positive,t.small big δ hd,sweet δ hd] with i p hi k
  obtain ⟨t,_,tiny,w⟩ := k
  apply le_of_mul_le_mul_left (w.small.trans ?_) (sub_pos.mpr sc)
  rw [Outpost.Forge.cast_eq] at hi
  apply (add_le_add hi tiny).trans
  change (z + η + δ) * P.unit i + _ ≤ (1-c)*((z+θ+ε)*P.unit i)
  rw [← add_mul,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ p.2.le
  unfold δ
  linarith only [mul_pos (sub_pos.mpr sc) he]

section Remote

variable {T : I → WireSys B.N}

omit [GenericKit] in
/-- Bare answers picked yearwise. -/
lemma annual [∀ i, (T i).Attained]
    (thin : ∀ᶠ i in U.f, (T i).mass (d i).foil = 1)
    (pc : 0 < c) (sc : c < 1)
    (e : I → ℝ) (he : ∀ᶠ i in U.f, 0 < e i)
    (Y : ∀ i, (T i).pred (w i)) :
    ∃ X : ∀ i, (T i).pred (a i), ∀ᶠ i in U.f, Sweet _ ((d i).impress (T i) (Y i)) (X i) c (e i) := by
  apply (U.eventually_exists (P := fun i x => Sweet _ ((d i).impress (T i) (Y i)) x c (e i))).mp
  filter_upwards [thin,he] with i ti hi
  exact Sweet.pick ti _ pc sc hi

end Remote

lemma coin (h : ∀ i, Hinge (a i) (w i))
    (p : ∀ i, Transverse.Strong (O i).sys.mass) :
    ∃ d : ∀ i, Die (h i), Sound O d := by
  choose d s using fun i => Die.forge (O i).sys (p i) (h i)
  exact ⟨d,s⟩

lemma choose [U.CI] [∀ i, (O i).sys.Attained]
    (p : P.Positive U) (s : Sound O d) (pc : 0 < c) (sc : c < 1)
    (K : Thread O w) : ∃ x, Sugar U P d K x c := by
  obtain ⟨β,hb,small⟩ := bits U
  let f i := min (P.mass i) (P.unit i)
  have b := p.mono fun i h => show 0 < f i from lt_min h.1 h.2
  obtain ⟨x,h⟩ := annual (T := fun i => (O i).sys) (d := d)
    (.of_forall fun i => (s i).thin) pc sc (fun i => β i * f i)
    (b.mono fun i => mul_pos (hb i)) K
  refine ⟨x,fun δ hd => ?_⟩
  filter_upwards [h,b,small δ hd] with i hi bi ki
  have g := mul_lt_mul_of_pos_right ki bi
  exact ⟨_, g.trans_le (mul_le_mul_of_nonneg_left (min_le_left ..) hd.le),
    g.le.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hd.le), hi⟩

lemma solo [U.CI] [∀ i, (O i).sys.Attained]
    (coat : Coat U P Q h) (p : ∀ i, Transverse.Strong (O i).sys.mass)
    (hj : 0 < j) (big : Q.Strong U j K) (sm : Q.Small U j K η) (slack : η < θ) :
    ∃ x, P.Strong U j x ∧ P.Small U j x θ := by
  obtain ⟨_,s⟩ := coin h p
  obtain ⟨_,pc,sc,r⟩ := room (z := P.r j) slack
  obtain ⟨_,k⟩ := choose coat.positive s pc sc K
  exact ⟨_,strong coat s hj pc k big,small coat s sc r k sm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Batch
