module

public import OAI.NumberTheory.ShaFiniteness.Flags.Dial
public import OAI.NumberTheory.ShaFiniteness.Flags.Address
public import OAI.NumberTheory.ShaFiniteness.Flags.Ch

/-!
# Chamber calculus: support, renaming symmetry, disjoint sums
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Set

variable {I J : Set ℕ}

lemma Gate.Addr.agree {g : Gate} {p : Equiv.Perm ℕ} (h : g.Addr p)
    {I J : Set ℕ} (hIJ : ∀ i, i ∈ I ↔ p i ∈ J) (x y : TapeBits) :
    Agree I x y ↔ Agree J (g x) (g y) := by
  constructor
  · intro e j hj
    obtain ⟨i,rfl⟩ := p.surjective j
    rw [h, h]
    exact e i ((hIJ i).mpr hj)
  · intro e i hi
    rw [← h x i, ← h y i]
    exact e _ ((hIJ i).mp hi)

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)

lemma act_dial_single {g : Gate} {i j : ℕ}
    (pos : ∀ x y, Agree {i} x y ↔ Agree {j} (g x) (g y))
    (neg : ∀ x y, Agree {i}ᶜ x y ↔ Agree {j}ᶜ (g x) (g y)) (t : ℝ) :
    m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single j t) := by
  rcases le_total 0 t with ht|ht
  · have e (k) : Finsupp.single k t = t • ones {k} := by simp [Finsupp.smul_single]

    rw [e, e, m.dial_smul ht, m.dial_smul ht, act, gateAct_dil,
      m.pos {i} {j} g (by simpa using pos)]
  · have e (k) : Finsupp.single k t = (-t) • -ones {k} := by
      simp [Finsupp.smul_single]
    rw [e, e, m.dial_smul (neg_nonneg.mpr ht), m.dial_smul (neg_nonneg.mpr ht),
      act, gateAct_dil, m.neg {i} {j} g (by simpa using neg)]

lemma act_dial_emb {g : Gate} (a : Vec) (e : ℕ ↪ ℕ)
    (h : ∀ i ∈ a.support, ∀ t : ℝ,
      m.act g (m.dial (Finsupp.single i t)) = m.dial (Finsupp.single (e i) t)) :
    m.act g (m.dial a) = m.dial (a.embDomain e) := by
  have aux (S : Finset ℕ) (hs : S ⊆ a.support) :
      let b := ∑ i ∈ S, Finsupp.single i (a i)
      m.act g (m.dial b) = m.dial (b.embDomain e) := by
    dsimp only
    induction S using Finset.induction_on with
    | empty => simp [m.dial_zero]
    | @insert i S hi ih =>
      obtain ⟨hi',hs⟩ := Finset.insert_subset_iff.mp hs
      rw [Finset.sum_insert hi, Finsupp.embDomain_add, Finsupp.embDomain_single,
        m.dial_add, m.dial_add]
      rw [← h i hi', ← ih hs]
      exact gateAct_cadd ..
  have eq : ∑ i ∈ a.support, Finsupp.single i (a i) = a := Finsupp.sum_single _
  simpa only [eq] using aux a.support Finset.Subset.rfl

lemma act_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (a : Vec) :
    m.act g (m.dial a) = m.dial (a.embDomain p.toEmbedding) := by
  apply m.act_dial_emb
  intro i _ t
  apply m.act_dial_single <;> exact hg.agree (fun _ => by simp)

lemma act_eval_addr {g : Gate} {p : Equiv.Perm ℕ} (hg : g.Addr p) (z : Chamber) :
    m.act g (m.eval z) = m.eval (z.rename p.toEmbedding) := by
  simp only [eval, Chamber.gate_rename, Chamber.vec_rename, ← m.act_addr hg]
  rw [act, ← gateAct_mul, hg.mul_eq, gateAct_mul]

lemma realize_rename (e f : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On (e '' (S : Set ℕ) ∪ f '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval (z.rename e)) = m.eval (z.rename f) := by
  obtain ⟨g,o,p,a,h⟩ := Gate.exists_addr_between e f S.finite_toSet
  exact ⟨g,o,fun z hz => by
    rw [m.act_eval_addr a, ← Chamber.rename_trans, hz.rename_congr
      (show EqOn (e.trans p.toEmbedding) f S from fun _ hi => h _ hi)]⟩

lemma realize_rename_id (e : ℕ ↪ ℕ) (S : Finset ℕ) :
    ∃ g : Gate, g.On ((S : Set ℕ) ∪ e '' (S : Set ℕ)) ∧
      ∀ z : Chamber, z.On S → m.act g (m.eval z) = m.eval (z.rename e) := by
  simpa using m.realize_rename (.refl ℕ) e S

lemma act_dial_disjoint {g : Gate} (hg : g.On I) (a : Vec)
    (d : Disjoint I (a.support : Set ℕ)) : m.act g (m.dial a) = m.dial a := by
  have emb := m.act_dial_emb (g := g) a (.refl ℕ)
  rw [Finsupp.embDomain_refl] at emb
  apply emb
  intro i hi t
  change _ = m.dial (Finsupp.single i t)
  have sub : I ⊆ {i}ᶜ := fun j hj h => disjoint_left.mp d hj (mem_singleton_iff.mp h ▸ hi)
  have out := hg.mono sub
  apply m.act_dial_single
  · intro x y
    exact forall₂_congr fun k hk => by
      rw [out.out _ (not_not.mpr hk), out.out _ (not_not.mpr hk)]
  · exact out.agree_iff

lemma act_eval_disjoint {g : Gate} {z : Chamber} (hg : g.On I) (hz : z.On J)
    (d : Disjoint I J) : m.act g (m.eval z) = m.eval z := by
  have h := m.act_dial_disjoint hg z.vec (d.mono_right hz.support)
  rw [eval, act, ← gateAct_mul, (hg.commute hz.gate d).eq, gateAct_mul]
  exact congrArg _ h

variable {m} {x y : X}

lemma Ch.fixed {g : Gate} (h : m.Ch J x) (hg : g.On I) (d : Disjoint I J) :
    m.act g x = x := by
  obtain ⟨_,hz,rfl⟩ := h
  exact m.act_eval_disjoint hg hz d

end Meter

namespace Chamber

/-- Sum syntax; semantic sum for disjoint chambers. -/
def combine (x y : Chamber) : Chamber := ⟨x.gate * y.gate, x.vec + y.vec⟩

lemma On.combine {x y : Chamber} (hx : x.On I) (hy : y.On J) :
    (x.combine y).On (I ∪ J) where
  gate := (hx.gate.mono subset_union_left).mul (hy.gate.mono subset_union_right)
  support := (Finset.coe_subset.mpr Finsupp.support_add).trans
    (by rw [Finset.coe_union]; exact union_subset_union hx.support hy.support)

end Chamber

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {x y : Chamber}

lemma eval_combine_left (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial x.vec) = m.eval x := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul, eval]
  exact congrArg _ (m.act_dial_disjoint hy.gate x.vec (d.symm.mono_right hx.support))

lemma eval_combine_right (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.act (x.combine y).gate (m.dial y.vec) = m.eval y := by
  change gateAct _ (_ * _) _ = _
  rw [gateAct_mul]
  exact m.act_eval_disjoint hx.gate hy d

lemma eval_combine (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    m.eval (x.combine y) = cadd (m.eval x) (m.eval y) := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d,
    act, ← gateAct_cadd, ← m.dial_add]
  rfl

lemma pair_eval_disjoint (hx : x.On I) (hy : y.On J) (d : Disjoint I J) :
    pair (m.eval x) (m.eval y) = 0 := by
  rw [← m.eval_combine_left hx hy d, ← m.eval_combine_right hx hy d, pair_gateAct]
  exact m.pair_dial_of_disjoint (Finset.disjoint_coe.mp (d.mono hx.support hy.support))

lemma dist_eval_rename (x y : Chamber) (e : ℕ ↪ ℕ) :
    dist (m.eval (x.rename e)) (m.eval (y.rename e)) = dist (m.eval x) (m.eval y) := by
  obtain ⟨g, -, h⟩ := m.realize_rename_id e (x.bits ∪ y.bits)
  rw [← h x (x.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_left)),
    ← h y (y.on_bits.mono (Finset.coe_subset.mpr Finset.subset_union_right)), dist_gateAct]

lemma ch_eval (hx : x.On I) : m.Ch I (m.eval x) := ⟨_,hx,rfl⟩

lemma ch_dial (a : Vec) (h : ↑a.support ⊆ I) : m.Ch I (m.dial a) :=
  ⟨⟨1,a⟩, ⟨Gate.on_one _, h⟩, m.eval_one a⟩

lemma ch_zero (I : Set ℕ) : m.Ch I 0 :=
  m.dial_zero ▸ m.ch_dial 0 (by simp)

variable {m} {x y : X}

lemma Ch.mono (hx : m.Ch I x) (le : I ⊆ J) : m.Ch J x := by
  obtain ⟨_,h,rfl⟩ := hx
  exact m.ch_eval (h.mono le)

lemma Ch.dil (hx : m.Ch I x) (s : ℝ) : m.Ch I (dil s x) := by
  rcases le_total s 0 with h|h
  · rw [dil_nonpos h]; exact m.ch_zero I
  obtain ⟨z,hz,rfl⟩ := hx
  rw [m.dil_eval h]
  exact m.ch_eval ⟨hz.gate, (Finset.coe_subset.mpr Finsupp.support_smul).trans hz.support⟩

lemma Ch.act (hx : m.Ch I x) {g : Gate} (hg : g.On I) : m.Ch I (m.act g x) := by
  obtain ⟨_,h,rfl⟩ := hx
  rw [m.act_eval]
  exact m.ch_eval ⟨hg.mul h.gate,h.support⟩

lemma Ch.cadd (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    m.Ch (I ∪ J) (cadd x y) := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  rw [← m.eval_combine h k d]
  exact m.ch_eval (h.combine k)

lemma Ch.pair_eq_zero (hx : m.Ch I x) (hy : m.Ch J y) (d : Disjoint I J) :
    pair x y = 0 := by
  obtain ⟨_,h,rfl⟩ := hx
  obtain ⟨_,k,rfl⟩ := hy
  exact m.pair_eval_disjoint h k d

lemma Tensor.dist_sq {x' y' : X} (t : m.Tensor) (d : Disjoint I J)
    (hx : m.Ch I x) (hx' : m.Ch I x') (hy : m.Ch J y) (hy' : m.Ch J y') :
    dist (cadd x y) (cadd x' y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  obtain ⟨_,h₁,rfl⟩ := hx
  obtain ⟨_,h₂,rfl⟩ := hx'
  obtain ⟨_,h₃,rfl⟩ := hy
  obtain ⟨_,h₄,rfl⟩ := hy'
  exact t d h₁ h₂ h₃ h₄

end Meter
end OAI.NumberTheory.ShaFiniteness
