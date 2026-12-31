module

public import OAI.NumberTheory.Langlands.AG.EStamp.Stamp
public import OAI.NumberTheory.Langlands.AG.Eval

/-!
# Coal and ink: pairs of stamps backing dye calculations

Goods posted in ink (`c.post`) are effective and have exactly the specified
stamp as backing. Shifting off an integer gap fee gives the net wages (`c.net`);
both their class and a 2-sided coefficient-scaled bound are then available.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG

variable {k : Type} [CommRing k] {X : Space k} {G : GD X}
  {A B : CommAlgCat.{0} k} {x : X A}

/-- Two complementary stamps on a crossing. -/
structure Coal (t : Parameter G) (d : ℕ) where
  u : EStamp G
  v : EStamp G
  mul {A : _} (x : X A) : u.ideal.val x * v.ideal.val x = Ideal.span {t.val x ^ d}

namespace Coal

lemma frame (s : EStamp G) {a : A}
    (h : s.ideal.val x = Ideal.span {a}) (r : IsRegular a) :
    ∃ b : s.L.val.Frame x, (s.e.hom.app x b.vec : A) = a := by
  let p : s.L.val.sheaf.obj x →ₗ[A] A := s.e.hom.appL x
  have m : a ∈ s.ideal.val x := by rw [h]; exact Ideal.subset_span rfl
  change a ∈ p.range at m
  obtain ⟨w,hw⟩ := m
  choose q hq using fun y => (Ideal.mem_span_singleton.mp <| show p y ∈ Ideal.span {a} by rw [← h]; exact ⟨y,rfl⟩)
  let χ : s.L.val.sheaf.obj x →ₗ[A] A := {
    toFun := q
    map_add' y z := r.left (by dsimp only; rw [mul_add,← hq,← hq,← hq,map_add])
    map_smul' e y := r.left (by dsimp only; rw [← hq,map_smul,hq]; exact mul_left_comm ..)
  }
  obtain ⟨b,hb⟩ := QC.Line.IsFrame.of_pair (L := s.L.val) (m := w) χ (r.left (by
    change a * q w = a * 1
    rw [← hq, mul_one]
    exact hw))
  exact ⟨b,by rw [hb]; exact hw⟩

def power (s : EStamp G) : ℕ → EStamp G
  | 0 => ⟨.one _, 𝟙 _⟩
  | n+1 => (power s n).mul s

lemma power_ideal (s : EStamp G) (n) : (power s n).ideal = s.ideal ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact QIdeal.Stamp.ideal_one
  | succ n ih => rw [power,EStamp.mul_ideal,ih,pow_succ]

variable {t : Parameter G} {d : ℕ} (c : Coal t d)

def ink (p : ℕ × ℕ) : EStamp G :=
  if p = (1,0) then c.u else
    (power c.u p.1).mul (power c.v p.2)

lemma ink_u : c.ink (1,0) = c.u := ite_eq_left rfl

lemma ink_ideal (p) (x : X A) :
    (c.ink p).ideal.val x = c.u.ideal.val x ^ p.1 * c.v.ideal.val x ^ p.2 := by
  unfold ink
  split
  · subst p; simp only [pow_zero,pow_one,mul_one]
  · rw [EStamp.mul_ideal,power_ideal,power_ideal,QIdeal.val_mul,QIdeal.val_pow,QIdeal.val_pow]

lemma vertical (p) : (c.ink p).Vertical t := by
  intro A x h
  have e : c.u.ideal.val x * c.v.ideal.val x = ⊤ := by
    rw [c.mul, Ideal.span_singleton_eq_top]
    exact h.pow _
  have hu : c.u.ideal.val x = ⊤ := top_unique (e ▸ Ideal.mul_le_left)
  have hv : c.v.ideal.val x = ⊤ := top_unique (e ▸ Ideal.mul_le_right)
  rw [ink_ideal, hu, hv]
  rw [← Ideal.one_eq_top,one_pow,one_pow,mul_one]

/-- Monomial coordinates at a point. -/
structure Cleft (x : X A) (a b : A) : Prop where
  peg : t.val x ^ d = a*b
  span : c.u.ideal.val x = Ideal.span {a}

lemma exists_cleft {a : A} (e : c.u.ideal.val x = Ideal.span {a}) :
    ∃ b, c.Cleft x a b := by
  have h : a ∣ t.val x ^ d := by
    rw [← Ideal.mem_span_singleton, ← e]
    apply Ideal.mul_le_left (J:=c.v.ideal.val x)
    rw [c.mul]
    exact Ideal.subset_span rfl
  obtain ⟨b,hb⟩ := h
  exact ⟨b,hb,e⟩

lemma local_cleft [IsLocalRing A] (x : X A) : ∃ a b, c.Cleft x a b := by
  obtain ⟨b⟩ := QC.Line.Frame.nonempty c.u.L.val x
  exact ⟨_, c.exists_cleft (c.u.stamp.val_frame b)⟩

private lemma cancel_span {a : A} (r : IsRegular a) (I J : Ideal A)
    (e : Ideal.span {a} * I = Ideal.span {a} * J) : I = J := by
  have p (K : Ideal A) (b) : a * b ∈ Ideal.span {a} * K ↔ b ∈ K := by
    rw [Ideal.mem_span_singleton_mul]
    constructor
    · rintro ⟨z,hz,eq⟩
      rwa [← r.left eq]
    · exact fun h => ⟨_,h,rfl⟩
  ext b
  rw [← p, ← p J b, e]

variable {c} {a b : A}

lemma Cleft.map (h : c.Cleft x a b) (φ : A ⟶ B) :
    c.Cleft (X.map φ x) (φ a) (φ b) where
  peg := by rw [← t.map, ← map_pow φ.hom, h.peg, map_mul φ.hom]
  span := by rw [QIdeal.naturality, h.span, Ideal.map_span, Set.image_singleton]

lemma Cleft.reg (h : c.Cleft x a b) (r : IsRegular (t.val x)) :
    IsRegular a ∧ IsRegular b := by
  have hab : IsRegular (a*b) := h.peg ▸ (r.pow d)
  exact ⟨hab.of_mul_left, hab.of_mul_right⟩

lemma Cleft.partner (h : c.Cleft x a b) (r : IsRegular (t.val x)) :
    c.v.ideal.val x = Ideal.span {b} := by
  apply cancel_span (h.reg r).1
  rw [Ideal.span_singleton_mul_span_singleton, ← h.span, c.mul, h.peg]

lemma Cleft.frame_ink (h : c.Cleft x a b) (r : IsRegular (t.val x)) (p) :
    ∃ w : (c.ink p).L.val.Frame x,
      ((c.ink p).e.hom.app x w.vec : A) = a ^ p.1 * b ^ p.2 := by
  apply frame
  · rw [ink_ideal, h.span,h.partner r, Ideal.span_singleton_pow,
      Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
  · exact ((h.reg r).1.pow _).mul ((h.reg r).2.pow _)

variable (c)

def post (p : ℕ × ℕ) : VDiv t :=
  (c.vertical p).toVDiv

def net (p : ℕ × ℕ) (n : ℕ) : VDiv t :=
  c.post p - n • d • VDiv.scalar _

lemma net_cls (p n) : VDiv.cls (c.net p n) = (c.ink p).L.dual.cls := by
  rw [net, map_sub, map_nsmul,map_nsmul,VDiv.cls_scalar, smul_zero,smul_zero,sub_zero]
  rfl

lemma net_effective (p n) :
    (c.net p n + n • d • VDiv.scalar _).Effective := by
  rw [net, sub_add_cancel]
  exact (c.vertical p).effective

variable {V : ValEnv k} {z : X V.R}

lemma Cleft.eval_post {c : Coal t d} {a b : V.R}
    (h : c.Cleft z a b) (hz : t.val z ≠ 0) (p) :
    VDiv.eval V z hz (c.post p) = V.val (V.ι (a ^ p.1 * b ^ p.2)) := by
  obtain ⟨w,e⟩ := h.frame_ink (IsRegular.of_ne_zero hz) p
  rw [← e]
  exact (c.vertical p).extends_sec.height V hz w.dual

private lemma val_pow {x : V.R} (hx : x ≠ 0) (n : ℕ) :
    V.val (V.ι (x ^ n)) = n * V.val (V.ι x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, V.ι_mul, V.val_mul, ih,Nat.cast_succ,add_mul,one_mul]
    · exact V.ι_eq_zero.not.mpr (pow_ne_zero _ hx)
    · exact V.ι_eq_zero.not.mpr hx

lemma bound_post (hz : t.val z ≠ 0) (p : ℕ × ℕ) :
    VDiv.eval V z hz (c.post p) ≤
      (p.1 + (p.2 : ℝ)) * (d * V.val (V.ι (t.val z))) := by
  obtain ⟨a,b,h⟩ := c.local_cleft z
  obtain ⟨ra,rb⟩ := h.reg (.of_ne_zero hz)
  have ha := V.ι_eq_zero.not.mpr ra.ne_zero
  have hb := V.ι_eq_zero.not.mpr rb.ne_zero
  rw [← val_pow hz,h.peg,V.ι_mul,V.val_mul ha hb, h.eval_post,V.ι_mul,V.val_mul,
    val_pow ra.ne_zero, val_pow rb.ne_zero,add_mul]
  · exact add_le_add
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (V.val_nonneg hb)) (Nat.cast_nonneg _))
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (V.val_nonneg ha)) (Nat.cast_nonneg _))
  · exact V.ι_eq_zero.not.mpr (pow_ne_zero _ ra.ne_zero)
  · exact V.ι_eq_zero.not.mpr (pow_ne_zero _ rb.ne_zero)

lemma bound_net (hz : t.val z ≠ 0) (p n) :
    |VDiv.eval V z hz (c.net p n)| ≤
      ((p.1 + (p.2 : ℝ)) + n) * (d * V.val (V.ι (t.val z))) := by
  rw [net, map_sub, map_nsmul,map_nsmul,VDiv.eval_scalar,nsmul_eq_mul,nsmul_eq_mul,add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · have he : 0 ≤ VDiv.eval V z hz (c.post p) :=
      (c.vertical p).effective.eval_nonneg ..
    rw [abs_of_nonneg he]
    exact bound_post ..
  · exact (abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _) (V.val_nonneg (V.ι_eq_zero.not.mpr hz))))).le

end Coal

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
