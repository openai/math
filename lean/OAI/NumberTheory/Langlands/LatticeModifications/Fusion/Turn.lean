module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fusion.Gate
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Framed.Actor
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Congr
public import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
public import OAI.NumberTheory.Langlands.LatticeModifications.Associate
import Mathlib.Algebra.Group.Subgroup.Finite
import OAI.NumberTheory.Langlands.LatticeModifications.TagsFrob
import OAI.NumberTheory.Langlands.Witt.BracketTheory
import OAI.NumberTheory.Langlands.WittVector.LocalRing
import Mathlib.Tactic.LinearCombination

/-!
Relax actors: all pairs of matrices at each panel, with left/right actions.
We use movement in the generated group to carry the seat.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fusion

theorem pi_sup {ι : Type} [Finite ι] {G : ι → Type} [∀ i, Group (G i)]
    (A B : ∀ i, Subgroup (G i)) :
    Subgroup.pi Set.univ (fun i => A i ⊔ B i) =
      Subgroup.pi Set.univ A ⊔ Subgroup.pi Set.univ B := by
  classical
  apply eq_of_forall_ge_iff
  intro H
  simp only [sup_le_iff, Subgroup.pi_le_iff]
  simp [Subgroup.map_sup, sup_le_iff, forall_and]

open Profile

variable {n : ℕ} {E : Type} {P : Profile n E}
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]

abbrev Couple (P : Profile n E) (A : Type) [CommRing A] (i : P.Panel) :=
  Gauge (P.size i) (P.Factors i) A × Gauge (P.size i) (P.Factors i) A
abbrev Swing (P : Profile n E) (A : Type) [CommRing A] :=
  (∀ i, Couple P A i) × Gauge n E A

def band (u : P.Panel → A) : Subgroup (Swing P A) :=
  (Subgroup.pi Set.univ (fun i => (P.step i).edge (u i))).prod ⊤

def harp {u : P.Panel → A} (a : P.Actors u) : Swing P A :=
  (fun i => (a.edge i).val, a.close)

lemma harp_mem {u : P.Panel → A} (a : P.Actors u) : harp a ∈ band u :=
  ⟨fun i _ => (a.edge i).property, trivial⟩

lemma of_band {u : P.Panel → A} {x : Swing P A} (hx : x ∈ band u) :
    ∃ a : P.Actors u, harp a = x :=
  ⟨(fun i => ⟨x.1 i,hx.1 i trivial⟩,x.2), rfl⟩

def heel (F : Gauge n E A →* Gauge n E A) :
    P.Vertex → Swing P A →* Gauge n E A :=
  Fin.cases (F.comp (MonoidHom.snd _ _)) (fun i => {
    toFun x := (x.1 (.inl i)).2
    map_one' := rfl
    map_mul' _ _ := rfl })

def ankle (F : Gauge n E A →* Gauge n E A) :
    (i : P.Panel) → Swing P A →* Gauge (P.size i) (P.Factors i) A
  | .inl i => heel F i.castSucc
  | .inr _ => 1

lemma heel_zero (F) (x : Swing P A) : heel F 0 x = F x.2 := by
  simp [heel]

lemma heel_succ (F) (x : Swing P A) (i : P.Leg) :
    heel F i.succ x = (x.1 (.inl i)).2 := by
  simp [heel]

lemma heel_harp {u} (a : P.Actors (R := A) u) (F) (j) :
    heel F j (harp a) = Actors.left F j a := by
  induction j using Fin.cases
  · rw [heel_zero, Actors.left_zero]; rfl
  · rw [heel_succ, Actors.left_succ]; rfl

lemma ankle_harp {u} (a : P.Actors (R := A) u) (F) (i) :
    ankle F i (harp a) = Actors.prev F i a := by
  cases i
  · exact heel_harp ..
  · rfl

variable {D D' D'' : Tags P A R} {x : D.Framed} {y : D'.Framed} {z : D''.Framed}

structure Linked (F : Gauge n E A →* Gauge n E A) (I : Ideal R)
    (a : Swing P A) (x : D.Framed) (y : D'.Framed) : Prop where
  before (i) : y.data.before i * (a.1 i).1 = ankle F i a * x.data.before i
  last : y.data.last * a.2 = heel F (Fin.last _) a * x.data.last
  close : Gauge.Congr I (y.close * Gauge.map (algebraMap A R) a.2) x.close

variable {F : Gauge n E A →* Gauge n E A} {I : Ideal R} {a b : Swing P A}

lemma Linked.trans (h : Linked F I a x y) (h' : Linked F I b y z) :
    Linked F I (b*a) x z where
  before i := by
    show _ * ((b.1 i).1 * _) = _
    rw [map_mul, ← mul_assoc, h'.before, mul_assoc, h.before, mul_assoc]
  last := by
    rw [map_mul, Prod.snd_mul, ← mul_assoc, h'.last, mul_assoc, h.last, mul_assoc]
  close := by
    rw [Prod.snd_mul, map_mul, ← mul_assoc]
    exact (h'.close.mul (.refl ..)).trans h.close

lemma Linked.matches (h : Linked F I a x y) (h' : Linked F I a x z) :
    y.data = z.data ∧ Gauge.Congr I y.close z.close := by
  have e := h.close.trans h'.close.symm
  rw [Gauge.Congr, map_mul, map_mul, mul_left_inj] at e
  exact ⟨VertexData.ext (fun i => mul_right_cancel ((h.before i).trans (h'.before i).symm))
    (mul_right_cancel (h.last.trans h'.last.symm)), e⟩

lemma linked_one (hd : x.data = y.data) (hc : Gauge.Congr I x.close y.close) :
    Linked F I 1 x y where
  before _ := by simp [hd]
  last := by simp [hd]
  close := by simpa using hc.symm

lemma linked_harp (x : D.Framed) (a : P.Actors D.tag) :
    Linked D.FA I (harp a) x (x.act a) where
  before i := by
    rw [ankle_harp, Tags.Framed.data_act, Actors.before_act]
    exact inv_mul_cancel_right ..
  last := by
    rw [heel_harp, Tags.Framed.data_act, Actors.last_act]
    exact inv_mul_cancel_right ..
  close := by
    change Gauge.Congr _ (_ * Gauge.map _ a.close) _
    rw [x.close_act]

private lemma join_top {G H : Type} [Group G] [Group H] (X Y : Subgroup G) :
    X.prod (⊤ : Subgroup H) ⊔ Y.prod ⊤ = (X ⊔ Y).prod ⊤ := by
  apply eq_of_forall_ge_iff
  intro J
  simp only [sup_le_iff, Subgroup.prod_le_iff, Subgroup.map_sup]
  tauto

lemma link_gate {u v : P.Panel → A} (h : ∀ i, a.1 i ∈ gate (P.step i) (u i) (v i)) :
    a ∈ band u ⊔ band v := by
  rw [band, band, join_top, ← pi_sup]
  exact ⟨fun i _ => h i, trivial⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Fusion

/-! The two principal-unit calculations used in correcting determinants. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fusion

variable {E : Type} {d : ℝ}

private theorem solve {A : Type} [CommRing A] {J : ℝ → Ideal A} (ok : CompleteDepth J)
    (hd : 0 < d) (rad : J d ≤ Ideal.jacobson ⊥) (f : (E → A) → (E → A))
    (hf : ∀ e, f 1 e - 1 ∈ J d)
    (lip : ∀ x y, (∀ e, x e - 1 ∈ J d) → (∀ e, y e - 1 ∈ J d) →
      ∀ t, d ≤ t → (∀ e, x e - y e ∈ J t) → ∀ e, f x e - f y e ∈ J (t+d)) :
    ∃ x : E → Aˣ, f (fun e => (x e).val) = (fun e => (x e).val) ∧
      ∀ e, (x e).val - 1 ∈ J d := by
  let x (n : ℕ) := f^[n] 1
  let r (n : ℕ) := d + n*d
  have next (n) : x (n+1) = f (x n) := Function.iterate_succ_apply' ..
  have ge (n) : d ≤ r n := le_add_of_nonneg_right (by positivity)
  have up : Monotone r :=
    fun _ _ h => add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd.le)
  have top (b : ℝ) : ∃ n, b ≤ r n := by
    obtain ⟨n,hn⟩ := exists_nat_gt (b/d)
    exact ⟨n, ((div_lt_iff₀ hd).mp hn).le.trans (le_add_of_nonneg_left hd.le)⟩
  have small (n e) : x n e - 1 ∈ J d := by
    induction n generalizing e with
    | zero => simp [x]
    | succ n ih =>
      rw [next]
      have k := lip (x n) 1 ih (fun _ => by simp) d le_rfl ih e
      simpa using (J d).add_mem (ok.anti (le_add_of_nonneg_right hd.le) k) (hf e)
  have step (n e) : x (n+1) e - x n e ∈ J (r n) := by
    induction n generalizing e with
    | zero => simpa [x,r] using hf e
    | succ n ih =>
      have k := lip _ _ (small (n+1)) (small n) _ (ge n) ih e
      rwa [← next, ← next, ← show r (n+1) = r n+d by simp [r, add_mul, add_assoc]] at k
  choose y hy using fun e =>
    ok.complete _ up (hd.trans_le (ge 0)) top (fun n => x n e) (fun n => step n e)
  have near (e) : y e - 1 ∈ J d := ok.anti (ge _) (hy e 0)
  have fixed : f y = y := by
    funext e
    apply sub_eq_zero.mp
    apply ok.sep
    intro b _
    obtain ⟨n,hn⟩ := top b
    have k := lip _ _ near (small n) _ (ge n) (fun i => hy i n) e
    rw [← next] at k
    simpa using (J b).sub_mem (ok.anti (hn.trans (le_add_of_nonneg_right hd.le)) k)
      (ok.anti (hn.trans (up (Nat.le_succ n))) (hy e (n+1)))
  have unit (e) : IsUnit (y e) := by
    simpa using Ideal.mem_jacobson_bot.mp (rad (near e)) 1
  exact ⟨fun e => (unit e).unit, fixed, near⟩

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K]
  [IsUltrametricDist K] [CharP K p] [PerfectRing K p] [CompleteSpace K]

local notation "A" => WittVector p (unitBall K)
local notation "J" => Tags.integralDepth p K

private lemma rad (hd : 0 < d) : J d ≤ Ideal.jacobson ⊥ :=
  Witt.bracket_le_jacobson (div_pos hd (Real.log_pos (Nat.one_lt_cast.mpr
    (Nat.Prime.one_lt Fact.out))))

/-- On the center, Frobenius Lang solution through 1. -/
theorem lang (hd : 0 < d) (σ : E ≃ E) (a : E → Aˣ)
    (ha : ∀ e, (a e).val - 1 ∈ J d) :
    ∃ x : E → Aˣ, (∀ e, x e = Units.map Witt.frob.toRingHom.toMonoidHom (x (σ e)) * a e) ∧
      ∀ e, (x e).val - 1 ∈ J d := by
  let f (y : E → A) (e : E) := Witt.frob (y (σ e)) * (a e).val
  refine (solve Tags.completeDepth_integralDepth hd (rad hd) f (by simpa [f]) ?_).imp
    fun x h => ⟨fun e => Units.ext (congrFun h.1.symm e), h.2⟩
  intro y z _ _ t ht h e
  have eq := (Tags.frob_zpow_mem_integralDepth 1).mpr (h (σ e))
  rw [zpow_one, zpow_one] at eq
  unfold f
  rw [← sub_mul, ← map_sub]
  have hp : (2:ℝ) ≤ p := by exact_mod_cast Nat.Prime.two_le Fact.out
  exact Ideal.mul_mem_right _ _
    (Tags.completeDepth_integralDepth.anti
      (show t+d ≤ p*t from by nlinarith) eq)

private lemma extract {R : Type} [CommRing R] {I : ℝ → Ideal R}
    (ok : CompleteDepth I)
    (mul : ∀ {a b : R} {x y}, a ∈ I x → b ∈ I y → a*b ∈ I (x+y))
    (hd : 0 < d) (rad : I d ≤ Ideal.jacobson ⊥)
    {n : ℕ} (un : IsUnit (n:R)) {u : Rˣ} (hu : u.val - 1 ∈ I d) :
    ∃ t : Rˣ, t^n = u ∧ t.val - 1 ∈ I d := by
  let a := un.unit⁻¹
  have av : (n:R)*a.val = 1 := Units.mul_inv un.unit
  let f (x : Unit → R) (i : Unit) := x i + (u.val - x i ^ n)*a.val
  have start i : f 1 i - 1 ∈ I d := by
    simpa [f] using Ideal.mul_mem_right a.val (I d) hu
  refine (solve ok hd rad f start ?_).elim ?_
  · intro x y hx hy t _ h i
    let g := ∑ j ∈ Finset.range n, x i ^ j * y i ^ (n-1-j)
    have eq : f x i - f y i = (x i - y i) * (1 - g*a.val) := by
      have e : g*(x i - y i) = x i ^ n - y i ^ n := geom_sum₂_mul ..
      unfold f
      linear_combination a.val * e
    rw [eq]
    apply mul (h i)
    rw [← Ideal.Quotient.eq]
    simp [g, Ideal.Quotient.eq.mpr (hx i), Ideal.Quotient.eq.mpr (hy i)]
    simpa using congrArg (Ideal.Quotient.mk (I d)) av.symm
  · rintro x ⟨eq,near⟩
    refine ⟨x (), Units.ext ?_, near _⟩
    have e := congrFun eq ()
    unfold f at e
    symm
    simpa [sub_eq_zero] using e

theorem root (hd : 0 < d) {n : ℕ} (hn : ¬ p ∣ n) {u : Aˣ}
    (hu : u.val - 1 ∈ J d) :
    ∃ t : Aˣ, t^n = u ∧ t.val - 1 ∈ J d := by
  refine extract Tags.completeDepth_integralDepth ?_ hd (rad hd) ?_ hu
  · intros a b x y hx hy
    rw [Tags.integralDepth, add_div]
    exact Witt.mul_mem_bracket hx hy
  · have := WittVector.isLocalHom_constantCoeff p (unitBall K)
    apply isUnit_of_map_unit WittVector.constantCoeff
    rw [map_natCast]
    have hn' : IsUnit (n:ZMod p) :=
      isUnit_iff_ne_zero.mpr (by simpa [CharP.cast_eq_zero_iff _ p] using hn)
    simpa using hn'.map (ZMod.castHom dvd_rfl (unitBall K))

end OAI.NumberTheory.Langlands.LatticeModifications.Fusion

/-! Central adjustment around the cycle, to fuse changes by units. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fusion

open Profile Gauge

variable {p : ℕ} [Fact p.Prime] {K : Type} [NormedField K]
  [IsUltrametricDist K] [CharP K p] [PerfectRing K p] [CompleteSpace K]

local notation "A" => WittVector p (unitBall K)
local notation "J" => Tags.integralDepth p K

variable {d : ℝ}

private theorem cycle {m : ℕ} {G : Type} [Group G] (H : Subgroup G) (f : G → G)
    (solve : ∀ a ∈ H, ∃ b ∈ H, b = a * f b)
    (a : Fin m → G) (ha : ∀ i, a i ∈ H) :
    ∃ c : Fin (m+1) → G, c (Fin.last _) ∈ H ∧ c 0 = f (c (Fin.last _)) ∧
      ∀ i : Fin m, c i.succ = a i * c i.castSucc := by
  let u : Fin (m+1) → G := Fin.induction 1 (fun i g => a i * g)
  have us (i : Fin m) : u i.succ = a i * u i.castSucc := Fin.induction_succ ..
  have hu (j) : u j ∈ H := by
    induction j using Fin.induction
    · exact H.one_mem
    · rename_i i ih
      rw [us]
      exact H.mul_mem (ha _) ih
  obtain ⟨x,hx,e⟩ := solve _ (hu (Fin.last _))
  refine ⟨fun j => u j * f x, ?_, ?_, ?_⟩
  · dsimp only; rw [← e]; exact hx
  · dsimp only
    rw [← e, show u 0 = 1 from rfl, one_mul]
  · intro i; dsimp only; rw [us, mul_assoc]

variable {n : ℕ} {E : Type}

private abbrev wind (π : E ≃ E) (c : E → Aˣ) (e : E) : Aˣ :=
  Units.map Witt.frob.toRingHom.toMonoidHom (c (π.symm e))

private abbrev modJ (d : ℝ) : Aˣ →* (A ⧸ J d)ˣ :=
  Units.map (Ideal.Quotient.mk (J d)).toMonoidHom

omit [CompleteSpace K] in
private theorem modJ_one {u : Aˣ} : modJ d u = 1 ↔ u.val - 1 ∈ J d := by
  rw [← Ideal.Quotient.eq, map_one]
  exact Units.ext_iff

private theorem follow {m : ℕ} (hd : 0 < d)
    (π : E ≃ E) (s : Fin m → Step n E) (t : Fin m → Aˣ)
    (ht : ∀ i, (t i).val - 1 ∈ J d) :
    ∃ c : Fin (m+1) → (E → Aˣ), (∀ e, modJ d (c (Fin.last _) e) = 1) ∧
      c 0 = wind π (c (Fin.last _)) ∧
      ∀ i : Fin m, c i.succ = axle (s i) (t i) * c i.castSucc := by
  let H : Subgroup (E → Aˣ) := Subgroup.pi Set.univ fun _ => (modJ d).ker
  have solve : ∀ a ∈ H, ∃ b ∈ H, b = a * wind π b := by
    intro a ha
    obtain ⟨x,h,near⟩ := lang hd π.symm a (fun e => modJ_one.mp (ha e trivial))
    exact ⟨x, fun e _ => modJ_one.mpr (near e), (funext h).trans (mul_comm (wind π x) a)⟩
  have ok (i) : axle (s i) (t i) ∈ H :=
    fun e _ => map_axle _ _ _ _ (modJ_one.mpr (ht _))
  obtain ⟨c,h,g,k⟩ := cycle H (wind π) solve _ ok
  exact ⟨c,fun e => h e trivial,g,k⟩

variable {P : Profile n E}

section
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]
  {D D' : Tags P B R}
  (f : Tags.Associate D D')
  (c : P.Vertex → E → Bˣ)
  {u v : P.Panel → B}

private def toothPair : ∀ i, Couple P B i
  | .inl i => ((P.step (.inl i)).diag (f.factor (.inl i)) * center n (c i.castSucc),
      center n (c i.succ))
  | .inr i =>
    let g := (P.step (.inr i)).diag (f.factor (.inr i))
    (g, g)

private theorem corrective
    (start : center n (c 0) = D.FA (center n (c (Fin.last _))))
    (steps : ∀ i : P.Leg, toothPair f c (.inl i) ∈
      gate (P.step (.inl i)) (u (.inl i)) (v (.inl i)))
    {I : Ideal R}
    (clean : Congr I (Gauge.map (algebraMap B R) (center n (c (Fin.last _)))) 1)
    (x : D.Framed) :
    ∃ a ∈ band u ⊔ band v, Linked D.FA I a x (f.framedEquiv x) := by
  let a : Swing P B := (toothPair f c, center n (c (Fin.last _)))
  have gait (j) : heel D.FA j a = center n (c j) := by
    induction j using Fin.cases
    · rw [heel_zero]; exact start.symm
    · rw [heel_succ]; rfl
  refine ⟨a, link_gate ?_, ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact steps i
    · show ((P.step _).diag _, (P.step _).diag _) ∈ _
      rw [diag_tread]
      exact gate_torus _ _ _ _
  · rintro (i|i)
    · rw [f.data, ankle, gait]
      show _ * ((P.step _).diag _ * _) = _
      rw [center_mul, ← mul_assoc]
      congr 1
      exact inv_mul_cancel_right (x.data.before (.inl i)) _
    · rw [f.data, ankle]
      show _ = 1 * _
      rw [one_mul]
      exact inv_mul_cancel_right (x.data.before (.inr i)) _
  · rw [f.data, gait, center_mul]
    show x.data.last * 1 * center n (c (Fin.last _)) = _
    rw [mul_one]
  · rw [f.close]
    simpa only [mul_one] using (Congr.refl I x.close).mul clean

end

local notation "W" => Witt.Frame p K
local notation "I" => Tags.depth p K

/-- Retagging by units. On main legs assume n-th roots of the unit factors,
through 1 and through the gap between the two nearby standard tags.
The resulting change in frame data (with its determinant effect)
is realized by the generated actor group, modulo positive depth on close. -/
theorem retag_linked (hd : 0 < d)
    {D D' : Tags P A W} (fa : D.frobA = Witt.frob.toRingHom)
    (rich : ∃ x y : Aˣ, y.val = 1 + x.val) (u v : P.Panel → A)
    (f : Tags.Associate D D')
    (small : ∀ i : P.Leg, ∃ t : Aˣ, t^n = f.factor (.inl i) ∧
      u (.inl i)-v (.inl i) ∣ t.val - 1 ∧ t.val - 1 ∈ J d)
    (x : D.Framed) :
    ∃ a ∈ band u ⊔ band v, Linked D.FA (I d) a x (f.framedEquiv x) := by
  choose t pow dvd dep using small
  obtain ⟨c,h,start,steps⟩ := follow hd D.perm (fun i => P.step (.inl i)) t dep
  refine corrective f c ?_ ?_ ?_ x
  · rw [Tags.FA, fa, shift_center, start]
  · intro i
    rw [toothPair, ← pow, steps]
    exact gate_turn _ rich (dvd i) _
  · rw [← map_one (Gauge.map (algebraMap A W)), congr_map, Tags.comap_depth, Congr, map_one]
    rw [Gauge.map, shift_center]
    convert map_one (center n)
    exact h _

end OAI.NumberTheory.Langlands.LatticeModifications.Fusion
