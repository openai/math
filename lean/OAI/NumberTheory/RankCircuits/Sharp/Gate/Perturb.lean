module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Lane
public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Vocabulary

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

namespace Lane

open Real NumberField Module Encoder Stage Token

variable {K : Type} [Field K] {R : Stage K} {Ω : Type}
    {d : Design K} {m L : ℕ} {ϖ : 𝓞 K} {soft : Bool} {a g : ℝ} {b : Band}

/-- Sources of tracking supply: baseline tracking for all message
codes, and one-token tracking in windows around requested log frequencies
for sensors meeting the request. -/
structure Supply (soft : Bool) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (T : R.Track) (z : ℝ) : Prop where
  base v : T.On 0 (msg v)
  sensor {u : ℝ} {i : d.I} : 0 < u → Supplies soft a g b u (d.band i) →
    T.Window 1 (z + log u) (exp (-4*g)) (X i)

/-- Propagation guarantee for Y (generic output) and Z
(slim output). -/
structure Upshot (l : Layout L d) (ϖ : 𝓞 K)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (Y Z : R.A) : Prop where
  track {T : R.Track} (o : R.Point) :
    Supply soft a b g msg X T (log o.r - log L) → T.port m o.r (o.e Y)
  specialize (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.goal i))) → h.Like Y Z
  decode (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.center i))) →
    ∃ U : Fin L → R.A,
      (∀ j, Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like Y ((∑ j, ((ϖ:K)^j.val) • U j) +
        (2^(l.k*L) : K) • msg l.r)

/-- Prefix contribution. -/
structure Front (l : Layout L d) (ϖ : 𝓞 K)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (msg : (d.M → 𝓞 K) → R.A) (X : d.I → R.A)
    (P : R.A) : Prop where
  track {T : R.Track} (o : R.Point) :
    Supply soft a b g msg X T (log o.r - log L) → T.port m o.r (o.e P)
  decode (h : R.Hue) :
    (∀ i, h.Like (X i) (msg (d.center i))) →
    ∃ U : Fin L → R.A,
      (∀ j, Crown.Pure L (msg (l.p j)) (U j)) ∧
      h.Like P (∑ j, ((ϖ:K)^j.val) • U j)

/-- Message and sensor signals. -/
structure Input (d : Design K) (Ω : Type) where
  msg : Ω → d.M
  x : d.I → Ω → 𝓞 K
  admissible i s : Admissible d i (x i s - d.center i (msg s))

variable {l : Layout L d}

abbrev Input.message (dta : Input d Ω) (w : Watch K Ω) (v : d.M → 𝓞 K) :=
  w.oe (v ∘ dta.msg)

abbrev Input.sensor (dta : Input d Ω) (w : Watch K Ω) (i : d.I) :=
  w.oe (dta.x i)

def Input.bit (dta : Input d Ω) (j : l.T) : Ω → K :=
  fun s => l.bit j (dta.msg s)

/-- Token contribution (includes original bit, not just error). -/
structure Boost (dta : Input d Ω) (w : Watch K Ω)
    (soft : Bool) (m : ℕ) (a : ℝ) (b : Band) (g : ℝ)
    (j : l.T) (y : Bool → Ω → K) : Prop where
  track {T : w.R.Track} (o : w.R.Point) :
    Supply soft a b g (dta.message w) (dta.sensor w) T (log o.r - log L) →
    T.port m o.r (o.e (w.e (y false)))
  specialize (h : w.R.Hue) :
    (∀ i, h.Like (dta.sensor w i) (dta.message w (d.goal i))) →
    h.Like (w.e (y false)) (w.e (y true))
  bit (h : w.R.Hue) :
    (∀ i, h.Like (dta.sensor w i) (dta.message w (d.center i))) →
    h.Like (w.e (y false)) (w.e (dta.bit j))

variable [NumberField K] (G : Game K) [G.Live]
    {A B C : ℝ} {table : Responses K}

open Game

def frontWidth (l : Layout L d) (B g : ℝ) :=
  L*l.z + B*L*(g + log L)

/-- Prefix input staffing and propagation. -/
lemma front (f : Crown.Fuel ϖ) (hs : Scale m L a) (hg : 32 ≤ g)
    (valid : l.Valid ϖ soft m a b g A f.B C table)
    (dta : Input d G.Ω) :
    G.Get (g+1) (fun U =>
      ∃ p : G.Ω → 𝓞 K,
        (∀ s (σ : Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l f.B g)) ∧
        (∀ w ∈ U, Front l ϖ soft m a b g (dta.message w) (dta.sensor w) (w.oe p))) := by
  choose i supply center sm using valid.pre
  have hx j s (σ : Arch K) : ‖σ (dta.x (i j) s)‖ ≤ exp l.z := by
    simpa only [add_sub_cancel] using
      sm j (dta.msg s) _ (dta.admissible (i j) s) σ
  refine (f.integral G hs hg hx (p := fun j => l.p j ∘ dta.msg)
    (fun j s => valid.size j (dta.msg s))
    (t := fun j => tint ϖ m j) Crown.Fuel.tint_factor).map ?_
  rintro U ⟨p,wp,h⟩
  have hl : 1 ≤ L := hs.pos.trans_le hs.lower
  refine ⟨p,fun s σ => (wp s σ).trans (exp_le_exp.mpr ?_), ?_⟩
  · have hl' : 0 ≤ log L := by lcash
    cash [f.budget_ok] unfold [frontWidth,Crown.Fuel.B]

  intro w hw
  constructor
  · intro T o sup
    refine (h w hw).track T o ?_ (fun j => sup.base (l.p j))
    intro j
    simpa only [log_one,add_zero] using sup.sensor zero_lt_one (supply j)
  · intro c cmp
    refine (h w hw).specialize c ?_
    intro j
    have eq : liftO (d.center (i j) ∘ dta.msg) =
        (tint ϖ m j : K) • liftO (l.p j ∘ dta.msg) := by
      funext s; simp [liftO,center]
    simpa only [Input.message,Watch.oe,eq,map_smul] using cmp (i j)

/-- Token output size condition in the layout contract. -/
def Sized (dta : Input d Ω) (m : ℕ) (A : ℝ) (table : Responses K)
    (j : l.T) (y : Bool → Ω → K) :=
  ∀ h s,
    y h s - dta.bit j s ∈ table (l.atTok j) ∧
    (Zoom.focus (l.atTok j).focus).Bound
      (tokError m A (l.atTok j).t (h || (l.atTok j).thin)) (y h s - dta.bit j s)

omit [NumberField K] in
/-- Stated bound for one feed slot implies a focus bound on its error. -/
private lemma feed_size {c : K} {addr : Address K} (hc : Half c)
    (x : 𝓞 K) {w} (h : c * x ∈ addr.pool ∧ ‖addr.focus (c * x)‖ ≤ exp w) :
    c * x ∈ addr.pool ∧ (Zoom.focus addr.focus).Bound w (c*x) :=
  ⟨h.1,hc.mul (.integral x), fun _ e => (show _ = addr.focus from e) ▸ h.2⟩

/-- Token staffing. The special version takes slots directly from
the message goals rather than sensor readings. -/
lemma boost (hA : 1 ≤ A) (hs : Scale m L a)
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d G.Ω) (j : l.T)
    (vocab : Vocabulary A m L (l.atTok j) (table (l.atTok j))) :
    G.Get (l.atTok j).t (fun U =>
      ∃ y, Sized dta m A table j y ∧
        ∀ w ∈ U, Boost dta w soft m a b g j y) := by
  choose i supplies c hc using
    fun u : Slot A => valid.booster j u.val u.property.1 u.property.2
  let X : Bool → d.I → G.Ω → 𝓞 K := fun t i =>
    if t then d.goal i ∘ dta.msg else dta.x i
  have bit : Bit (dta.bit j) := by
    intro s
    rcases valid.bits j (dta.msg s) with h|h <;> simp [Input.bit,h]
  have eq (u : Slot A) :
      dta.bit j = c u • liftO (d.center (i u) ∘ dta.msg) :=
    funext fun s => ((hc u).center (dta.msg s)).symm
  let x t u := c u • liftO (X t (i u))
  have req : Request (l.atTok j) (dta.bit j) x := by
    refine ⟨bit, ?_⟩
    intro t u s
    have e : x t u s - dta.bit j s =
        c u * ((X t (i u) s - d.center (i u) (dta.msg s) : 𝓞 K) : K) := by
      rw [eq u]
      simp [x,liftO,mul_sub]
    rw [e]
    apply feed_size (hc u).half
    cases t
    · exact (hc u).normal _ (dta.admissible _ _)
    · exact (hc u).special _
  refine (vocab G inferInstance _ x req).map ?_
  rintro U ⟨y,sy,g⟩
  refine ⟨y,sy,fun w hw => ?_⟩
  constructor
  · intro T o sup
    have mb : T.On 0 (w.e (dta.bit j)) := by
      let v (s : d.M) : 𝓞 K := l.bit j s
      have e : dta.bit j = liftO (v ∘ dta.msg) := by
        funext s; simp [Input.bit,liftO,v]
      rw [e]; exact sup.base v
    refine (g w hw).track (log o.r - log L) mb ?_ o ?_
    · intro u
      have pos : 0 < u.val := (one_div_pos.mpr (by cash : 0 < A)).trans_le u.property.1
      dsimp only [x]
      rw [map_smul]
      exact ((sup.sensor pos (supplies u)).shrink
        (by lcash only [valid.tokens j])).smul _
    · rw [sub_add_cancel,sub_self,abs_zero]
      exact (radius_pos _ hs.pos).le
  · intro h cmp
    apply (g w hw).cross
    intro u
    simp only [x,map_smul]
    exact (cmp (i u)).smul _
  · intro h cmp
    apply (g w hw).base
    intro u
    rw [eq u]
    simp only [x,map_smul]
    exact (cmp (i u)).smul _

def targetWidth (d : Design K) (soft : Bool) (L : ℕ) (g C : ℝ) (special : Bool) :=
  d.v + L * if soft && !special then C*g else exp (-g)

lemma assemble
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d Ω)
    (p : Ω → 𝓞 K)
    (wp : ∀ s (σ : Arch K), ‖σ (p s)‖ ≤ exp (frontWidth l B g))
    (y : l.T → Bool → Ω → K)
    (wy : ∀ j, Sized dta m A table j (y j))
    (t : Bool) :
    ∃ z : Ω → 𝓞 K, (∀ s, Cube (targetWidth d soft L g C t) (z s)) ∧
      liftO z = liftO p + (2^(l.k*L) : K) • ∑ j, l.coeff j • y j t := by
  choose z eq cube using fun s => valid.output (p s) (wp s)
    (dta.msg s) t (fun j => y j t s - dta.bit j s)
    (fun j => ⟨(wy j t s).1,(wy j t s).2.integral⟩)
    (fun j => (wy j t s).2.norm _ rfl)
  refine ⟨z,cube,?_⟩
  funext s
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,liftO,eq,Layout.answer,mul_sub,
    Finset.sum_sub_distrib,Input.bit,valid.repr,add_sub_cancel]

lemma combine
    (valid : l.Valid ϖ soft m a b g A B C table)
    (dta : Input d Ω) (w : Watch K Ω)
    {p : w.R.A}
    (hp : Front l ϖ soft m a b g (dta.message w) (dta.sensor w) p)
    {y : l.T → Bool → Ω → K}
    (hy : ∀ j, Boost dta w soft m a b g j (y j))
    {z : Bool → w.R.A}
    (eq : ∀ t, z t = p + (2^(l.k*L) : K) • ∑ j, l.coeff j • w.e (y j t)) :
    Upshot l ϖ soft m a b g (dta.message w) (dta.sensor w) (z false) (z true) where
  track {T} o sup := by
    rw [eq,map_add,map_smul,map_sum]
    refine (hp.track o sup).add (T.scalar _ _ (Port.sum _ ?_) _)
    intro j _
    rw [map_smul]
    exact T.scalar _ _ ((hy j).track o sup) _
  specialize h cmp := by
    rw [eq,eq]
    exact .add (.refl _) (.smul (.sum (fun j _ => ((hy j).specialize h cmp).smul _)) _)
  decode h cmp := by
    obtain ⟨u,pu,e⟩ := hp.decode h cmp
    have bit : liftO (l.r ∘ dta.msg) = ∑ j, l.coeff j • dta.bit j := by
      funext s; simp [Input.bit,liftO,valid.repr]
    refine ⟨u,pu,?_⟩
    simp only [eq,Input.message,Watch.oe,bit,map_sum,map_smul]
    exact e.add (.smul (.sum (fun j _ => ((hy j).bit h cmp).smul _)) _)

/-- Transaction on a lane of the perturbation gate. -/
theorem perturb (f : Crown.Fuel ϖ) (hs : Scale m L a) (hA : 32 ≤ A) (hg : A ≤ g)
    (vocab : ∀ addr : Address K, A ≤ addr.t → Vocabulary A m L addr (table addr))
    (valid : l.Valid ϖ soft m a b g A f.B C table)
    (dta : Input d G.Ω) :
    G.Win (0.9 * (finrank ℚ K * L * exp (-g))) (fun U =>
      ∃ z : Bool → G.Ω → 𝓞 K,
        (∀ t s, Cube (targetWidth d soft L g C t) (z t s)) ∧
        ∀ w ∈ U, Upshot l ϖ soft m a b g
          (dta.message w) (dta.sensor w) (w.oe (z false)) (w.oe (z true))) := by
  refine (((front G f hs (hA.trans hg) valid dta).win.both (Win.batch
    (fun j => (boost G (by cash) hs valid dta j
      (vocab _ (hg.trans (valid.tokens j)))).win))).weaken ?_).map ?_
  · have hl : 1 ≤ L := hs.pos.trans_le hs.lower
    have d0 : 0 < finrank ℚ K := Module.finrank_pos
    have e : exp (-(g+1)) ≤ 0.4 * (finrank ℚ K * L * exp (-g)) := by lcash
    cash [valid.budget]
  rintro U ⟨⟨p,wp,h⟩,k⟩
  choose y wy hy using k
  choose z wz eq using assemble valid dta p wp y wy
  refine ⟨z,wz,fun w hw => combine valid dta w (h w hw)
    (fun j => hy j w hw) (z := fun t => w.oe (z t)) ?_⟩
  intro t
  simp only [Watch.oe,eq,map_add,map_smul,map_sum]

end Lane
end OAI.NumberTheory.RankCircuits.Sharp
