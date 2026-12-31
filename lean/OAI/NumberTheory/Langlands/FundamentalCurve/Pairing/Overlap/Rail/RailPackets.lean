module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Rail

/-! # Rectangular cost submodularity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
open ArithmeticIntersections Arith
open scoped Ac
variable {G : Ground} {A : Arena G} {k : Type} [Field k] {W : Wires A k} {R : Arith}

namespace Rail
variable (r : Rail W R) {X Y : W.C}

variable {f : Mor X Y}

abbrev Clear (f : Mor X Y) (x : r.Page X) (y : r.Page Y) : Prop :=
  x.val.Integral y.val (r.gen.map f)

lemma realizes (hf : W.score.rat f) (x : r.Page X) (y : r.Page Y) :
    ∃ z ≤ x, r.Clear f z y ∧ r.cost f x y = x.deg - z.deg := by
  obtain ⟨K, h⟩ := Form.exists_domain (r.finite hf x y)
  let z : r.Page X := ⟨K, lt_of_le_of_lt (edist_triangle _ x.val _)
    (ENNReal.add_lt_top.mpr ⟨Form.edist_lt_of_le h.le, x.finite⟩)⟩
  exact ⟨z,h.le,h.integral,h.pole_toReal⟩

lemma bounds {x z : r.Page X} {y : r.Page Y} (h : z ≤ x) (c : r.Clear f z y) :
    r.cost f x y ≤ x.deg - z.deg :=
  (ENNReal.toReal_mono ENNReal.ofReal_ne_top (Form.pole_le h c)).trans_eq
    (ENNReal.toReal_ofReal (sub_nonneg.mpr ((r.meter X).mono h)))

variable {a b : r.Page X} {c d : r.Page Y}

lemma narrow (h : a ≤ b) (p : r.Clear f b c) : r.Clear f a c := by
  have k := ((a.val.le_iff b.val).mp h).seq p
  rw [Mor.aid_seq] at k
  exact k

lemma widen (p : r.Clear f a c) (h : c ≤ d) : r.Clear f a d := by
  have k := Form.Integral.seq p ((c.val.le_iff d.val).mp h)
  rw [Mor.seq_aid] at k
  exact k

lemma join (p : r.Clear f a c) (q : r.Clear f b d) :
    r.Clear f (a ⊔ b) (c ⊔ d) :=
  Form.Integral.of_lub (a.isLUB_val_sup b) (r.widen p le_sup_left) (r.widen q le_sup_right)

lemma meet (p : r.Clear f a c) (q : r.Clear f b d) :
    r.Clear f (a ⊓ b) (c ⊓ d) :=
  Form.Integral.to_glb (show c ≤ c ⊔ d from le_sup_left)
    (show d ≤ c ⊔ d from le_sup_right) (c.isGLB_val_inf d)
    (r.narrow inf_le_left p) (r.narrow inf_le_right q)

lemma submod (hf : W.score.rat f) (a b : r.Page X) (c d : r.Page Y) :
    r.cost f (a ⊔ b) (c ⊔ d) + r.cost f (a ⊓ b) (c ⊓ d) ≤
      r.cost f a c + r.cost f b d := by
  obtain ⟨x,hx,px,ex⟩ := r.realizes hf a c
  obtain ⟨y,hy,py,ey⟩ := r.realizes hf b d
  refine (add_le_add
    (r.bounds (sup_le_sup hx hy) (r.join px py))
    (r.bounds (inf_le_inf hx hy) (r.meet px py))).trans_eq ?_
  rw [ex, ey, sub_add_sub_comm, a.deg_sup_add_deg_inf b, x.deg_sup_add_deg_inf y,
    ← sub_add_sub_comm]

lemma cost_sup (hf : W.score.rat f) (a b : r.Page X) (c d : r.Page Y) :
    r.cost f (a ⊔ b) (c ⊔ d) ≤ r.cost f a c + r.cost f b d :=
  (le_add_of_nonneg_right (r.nonneg ..)).trans (r.submod hf a b c d)

lemma cost_inf (hf : W.score.rat f) (a b : r.Page X) (c d : r.Page Y) :
    r.cost f (a ⊓ b) (c ⊓ d) ≤ r.cost f a c + r.cost f b d :=
  (le_add_of_nonneg_left (r.nonneg ..)).trans (r.submod hf a b c d)

end Rail
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
