module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Kick
import OAI.ArithmeticGeometry.Langlands.House.Geometry

/-!
# Turn a programmed step into a kick walk
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField Word RankMotion

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K) (R : Rows (AbsGal ℚ) K) (S : Slate E)
variable {m N n : ℕ}
local notation "G" => AbsGal ℚ
local notation "I" => Fin (m ^ 2)
variable {L₀ L : GField} {le : L₀ ≤ L} {bad : Set (FinPlace ℚ)}
variable {C : Ac.{0}} [Abel C] [Measured C] {X : C}
variable {μ T q l : ℝ} (P : Chart le bad (m^2) μ T q l X)

@[expose] public section

/-- Numerical walk parameters. -/
structure Tempo where
  steps : ℕ
  bins : ℕ
  grid : ℝ
  tail : ℝ
  short : ℕ
  size : ℝ
  read : ℝ
  err : ℝ

structure Playable (m n N : ℕ) (T q l δ : ℝ) (t : Tempo) : Prop where
  pos : 0 < t.grid
  tail : 0 ≤ t.tail
  half : t.tail < 1/2
  bins : 0 < t.bins
  small : 2 * t.bins * t.grid ≤ 1
  entropy : Nat.card (Rod R m n) ≤ t.tail * (1+t.grid)^t.short
  close : loss (farError T q l) (m^2 : ℕ) t.grid t.tail t.bins t.steps ≤ δ
  size : 0 ≤ t.size
  read : 0 ≤ t.read
  err : 0 < t.err
  variance : t.steps * (2 * m^2 * t.read^2) ≤ t.tail * t.err^2
  space : (t.short * t.size + t.steps * t.size) * N ≤ c.base ^ n
  drift : (t.short * t.read + 3*t.err) * N ≤ 1

variable (u : ℂ)

def Reaches (g : G) (θ : Rod R m n) (d a : ℝ) (ν : I → ℂ) : Prop :=
  ∀ k, ∃ z : 𝓞 E, stamped R g θ k = c.red n z ∧ house (z:E) ≤ d ∧
    ‖S.ear u z - ν k‖ ≤ a

def node (lift : L.G → G) (i : Idx P.low) : G :=
  lift ((P.low i.1).label i.2)

def soloPitch (i : I) (ρ : ℂ) (k : I) := if k = i then ρ else 0

structure Cue (lift : L.G → G) (n : ℕ) (t : Tempo) where
  phase : Idx P.low → ℂ
  unit : ∀ i, ‖phase i‖ = 1
  kick : P.far.I → Rod R m n
  pitch : Idx P.low → P.far.I → I → ℂ
  stamp : ∀ i j, P.prob i j ≠ 0 → Reaches c R S u (node P lift i)
    (kick j) t.size 0 (pitch i j)
  bound : ∀ i j, P.prob i j ≠ 0 → ∀ k, ‖pitch i j k‖ ≤ t.read
  accurate : ∀ i k, ‖t.steps • (∑ j, P.prob i j • pitch i j k) -
    soloPitch i.1 (phase i) k‖ ≤ t.err

end

variable {c R S P} {u : ℂ} {g : AbsGal ℚ} {θ φ : Rod R m n}
variable {d d' a a' : ℝ} {ν ν' : Fin (m^2) → ℂ}

namespace Reaches

private lemma add (h : Reaches c R S u g θ d a ν)
    (k : Reaches c R S u g φ d' a' ν') :
    Reaches c R S u g (θ+φ) (d+d') (a+a') (ν+ν') := by
  intro i
  obtain ⟨z,e,b,r⟩ := h i
  obtain ⟨w,t,s,f⟩ := k i
  refine ⟨z+w, by simp [e,t], by simpa using (house_add_le ..).trans (add_le_add b s), ?_⟩
  rw [map_add, Pi.add_apply, add_sub_add_comm]
  exact (norm_add_le ..).trans (add_le_add r f)

private lemma move (h : Reaches c R S u g θ d a ν)
    (size : d ≤ d') (shift : ∀ i, a + ‖ν i - ν' i‖ ≤ a') :
    Reaches c R S u g θ d' a' ν' := by
  intro i
  obtain ⟨z,e,b,r⟩ := h i
  exact ⟨z,e,b.trans size, (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add r le_rfl).trans (shift i))⟩

private lemma neg (h : Reaches c R S u g θ d a 0) :
    Reaches c R S u g (-θ) d a 0 := by
  intro i
  obtain ⟨z,e,b,r⟩ := h i
  exact ⟨-z, by simp [e], by simpa [House.house_neg], by simpa using r⟩

private lemma total {p} {f : Fin p → Rod R m n} {z : Fin p → I → ℂ}
    (h : ∀ i, Reaches c R S u g (f i) d a (z i)) :
    Reaches c R S u g (∑ i, f i) (p*d) (p*a) (∑ i, z i) := by
  suffices ∀ s : Finset (Fin p), Reaches c R S u g (s.sum f) (s.card*d) (s.card*a) (s.sum z) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact fun i => ⟨0, by simp, by simp [House.house_zero], by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi,
      Nat.cast_add, Nat.cast_one, add_comm _ 1, add_mul, add_mul, one_mul, one_mul]
    exact (h i).add ih

end Reaches

variable {lift : L.G → AbsGal ℚ} {δ : ℝ} {t : Tempo}
variable (h : Playable c R m n N T q l δ t)
variable (step : Cue c R S P u lift n t)

include h in
private lemma hum (s : Short t.short {θ | Reaches c R S u g θ t.size t.read 0} θ) :
    Reaches c R S u g θ (t.short*t.size) (t.short*t.read) 0 := by
  obtain ⟨p,f,hp,s,rfl⟩ := s
  have cast : (p:ℝ) ≤ t.short := by exact_mod_cast hp
  exact (Reaches.total s).move (mul_le_mul_of_nonneg_right cast h.size)
    (fun _ => by simpa using mul_le_mul_of_nonneg_right cast h.read)

private def voice (i : Idx P.low) (j : P.far.I) (k : Bool × I) :=
  (if k.1 then (step.pitch i j k.2).re else (step.pitch i j k.2).im)

include h in
private lemma variance (i : Idx P.low) :
    t.steps * ∑ k, ∑ j, P.prob i j * (voice step i j k)^2 ≤ t.tail * t.err^2 := by
  have upper k : ∑ j, P.prob i j * (voice step i j k)^2 ≤ t.read^2 := calc
    _ ≤ ∑ j, P.prob i j * t.read^2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hp : P.prob i j = 0
      · simp [hp]
      refine mul_le_mul_of_nonneg_left ?_ (P.graph.prob ..).1
      rw [← sq_abs (voice ..)]
      refine pow_le_pow_left₀ (abs_nonneg _) (le_trans ?_ (step.bound i j hp k.2)) _
      unfold voice; split
      · exact Complex.abs_re_le_norm _
      · exact Complex.abs_im_le_norm _
    _ = _ := by rw [← Finset.sum_mul,P.graph.sum,one_mul]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => upper k)
    (Nat.cast_nonneg _)).trans ?_
  simpa using h.variance

include h in
private lemma crescendo (i : Idx P.low)
    (s : Terminal t.short t.steps
      {θ | Reaches c R S u (node P lift i) θ t.size t.read 0}
      (P.prob i) step.kick (voice step i) t.err θ) :
    Reaches c R S u (node P lift i) θ (t.short*t.size + t.steps*t.size)
      (t.short*t.read + 3*t.err) (soloPitch i.1 (step.phase i)) := by
  obtain ⟨θ,v,s,supp,rfl,mean⟩ := s
  refine ((hum h s).add (Reaches.total fun b => step.stamp i _ (supp b))).move le_rfl fun k => ?_
  rw [zero_add, mul_zero, add_zero, add_le_add_iff_left, Finset.sum_apply]
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (b := t.err+t.err) ?_ (step.accurate i k)).trans (by linarith))
  refine (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add ?_ ?_)
  · simpa [voice] using mean (true,k)
  · simpa [voice] using mean (false,k)

variable [NeZero N]

include h in
private lemma perform {r : ℝ} (hr : 0 ≤ r) {f : Digit N → I → Digit N}
    (music : ∀ i, Slate.Song (ν i) (fun x => f x i))
    (hitting : Reaches c R S u g θ (t.short*t.size + t.steps*t.size)
      (t.short*t.read + 3*t.err) ν) :
    Turns (R:=R) (m:=m) r (bill c m * r) (press c R S u N θ)
      (veil (hide c R S n N g) 0) (veil (hide c R S n N g) f) := by
  refine turn c R S u θ g music hr fun k => ?_
  obtain ⟨z,e,b,d⟩ := hitting k
  exact ⟨z,e,(mul_le_mul_of_nonneg_right b (Nat.cast_nonneg _)).trans h.space,
    (mul_le_mul_of_nonneg_right d (Nat.cast_nonneg _)).trans h.drift⟩

include h step

public theorem beat (theoremWalk : WalkTheorem) {r : ℝ} (hr : 0 ≤ r) :
    Nonempty (Walk P (Rod R m n) (Spare K m n) (hide c R S n N ∘ lift)
      r δ (bill c m * r)) := by
  let atNode i := {θ : Rod R m n | Reaches c R S u (node P lift i) θ t.size t.read 0}
  obtain ⟨first, start⟩ := theoremWalk P.obs atNode (fun _ _ => Reaches.neg) t.grid t.tail
    t.bins t.short t.steps h.pos h.tail h.half h.bins h.small h.entropy
  have ok i j (hp : P.prob i j ≠ 0) : step.kick j ∈ atNode i :=
    (step.stamp i j hp).move le_rfl fun k => by simpa using step.bound i j hp k
  obtain ⟨last, close, reach⟩ :=
    start.walk P.graph step.kick ok _ h.err (variance h step)
  choose rot tune using fun i => Slate.song (N:=N) _ (step.unit i)
  refine ⟨{
    rot := rot
    turns := press c R S u N
    action := compose c R S u
    law := fun finale => if finale then last else first
    close := ⟨_,h.close,close⟩
    anchor := fun _ => baseTurn c R S u _ hr
    travel := ?_ }⟩
  rintro (_|_) s gs i
  · exact perform h hr (f := 0) (ν := 0) (fun _ => Slate.song_zero)
      ((hum h (start.short _ gs i)).move
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) h.size))
        (fun _ => by simpa using h.err.le))
  · refine perform h hr (f := solo i.1 (rot i)) ?_
      (crescendo h step i (reach s gs i))
    intro k
    by_cases hk : k = i.1
    · simpa only [soloPitch,solo,ite_eq_left hk] using tune i
    · simp only [soloPitch,solo,ite_eq_right hk]
      exact Slate.song_zero

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
