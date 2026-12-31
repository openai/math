module

public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryIdeal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Topology
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Subst
public import Mathlib.RingTheory.Ideal.Maps
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Under
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# Unary orders on a chart

Including multiplication, descent for row maps, sandwich by regular
principal ideals, and order reflection. For stages satisfying
`Localizes`; no use of diffuse pencils or locus classification.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology

variable {G : Ground} {A : Arena G}

namespace Scores

variable {L : Type} {s : Scores A L} {a b : Pattern G.Pt} {x : L}

theorem pass_zero (s : Scores A L) (x) : s.Pass 0 x := fun _ h => h.elim

theorem Pass.of_le (h : s.Pass b x) (k : a ≤ b) : s.Pass a x := by
  intro p hp
  obtain ⟨t, ht, e⟩ := h p (k.1 hp)
  exact ⟨t, (k.2 p).trans_lt ht, e⟩

theorem Pass.lt (h : s.Pass a x) {p} (hp : p ∈ a.carrier) :
    a p < s.depth (A.inc p) x := by
  obtain ⟨_, ht, e⟩ := h p hp
  exact lt_of_lt_of_le (EReal.coe_lt_coe ht) e.self_of_nhds

theorem Pass.le (h : s.Pass a x) (hx : s.Strict x) (p) :
    a p ≤ s.depth (A.inc p) x := by
  by_cases hp : p ∈ a.carrier
  · exact (h.lt hp).le
  rw [Pattern.of_notMem hp, EReal.coe_zero]
  exact hx.ok _

theorem pass_of_envelope (e : a.Envelope b) (h : ∀ p, b p ≤ s.depth (A.inc p) x) :
    s.Pass a x := by
  intro p hp
  obtain ⟨t, ht, k⟩ := exists_between (e.margin p hp)
  refine ⟨t, ht, ?_⟩
  filter_upwards [e.cutoff.continuous.continuousAt.eventually (lt_mem_nhds k)] with q hq
  exact (EReal.coe_le_coe hq.le).trans (h q)

/-- Enlarge one summand, retaining membership. -/
theorem Pass.exists_envelope_add [G.Top] (h : s.Pass (a + b) x) :
    ∃ F, a.Envelope F ∧ s.Pass (F + b) x := by
  let P p v := ∃ t, v + b p < t ∧ ∀ᶠ q in 𝓝 p, t ≤ s.depth (A.inc q) x
  obtain ⟨F,hF,hp⟩ := a.exists_envelope_under P
    (by
      rintro p v w _ hv ⟨t,ht,e⟩
      exact ⟨t,(add_le_add_left hv _).trans_lt ht,e⟩)
    (by
      intro p pp
      obtain ⟨t,ht,e⟩ := h p (Or.inl pp)
      obtain ⟨v,hv,k⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
      refine ⟨v,hv,?_⟩
      filter_upwards [b.upper p _ (lt_sub_iff_add_lt'.mpr (lt_sub_iff_add_lt.mp k)),
        eventually_eventually_nhds.mpr e] with q hq eq
      exact ⟨t,lt_sub_iff_add_lt'.mp hq,eq⟩)
  refine ⟨F,hF,fun p pp => ?_⟩
  by_cases k : p ∈ F.carrier
  · exact hp p k
  obtain ⟨t,ht,e⟩ := h p (Or.inr (Or.resolve_left pp k))
  refine ⟨t, ?_, e⟩
  rw [Pattern.add_apply,Pattern.of_notMem k]
  exact (add_le_add_left (a.nonneg _) _).trans_lt ht

theorem Pass.exists_envelope [G.Top] (h : s.Pass a x) :
    ∃ F, a.Envelope F ∧ s.Pass F x := by
  simpa using (show s.Pass (a+0) x by simpa).exists_envelope_add

theorem upperSemicontinuous_depth [AddCommGroup L] [s.Laws] (hx : s.Strict x) :
    UpperSemicontinuous (fun p => s.depth (A.inc p) x) := by
  intro p t hp
  obtain ⟨u,hu,ku⟩ := EReal.exists_between_coe_real hp
  have pos : 0 < u := EReal.coe_pos.mp ((hx.ok _).trans_lt hu)
  have hc : Continuous (fun p => s.q (A.inc p) u x) :=
    (s.continuous_q hx).comp (continuous_id'.prodMk continuous_const)
  have ne : s.q (A.inc p) u x ≠ 0 := mt (s.q_zero_iff (hx.strictAt _) pos).mp hu.not_ge
  filter_upwards [hc.continuousAt.eventually_ne ne] with p hp
  exact lt_trans (not_le.mp (mt (s.q_zero_iff (hx.strictAt _) pos).mpr hp)) ku

end Scores

namespace Shadow.Stage

variable {k : Type} [Field k] {W : Type} {P : Pool W} {M : Type} {m : M → Model k P}
variable {B : Stage m} {i : M} {s : Scores A (m i).R} {a b F U : Pattern G.Pt} {x y : B.Chart}

private theorem middle [G.Top] (h : a.Envelope b) :
    ∃ F, a.Envelope F ∧ F.Envelope b := by
  obtain ⟨F,e,k⟩ := a.exists_envelope_under (fun p t => t < b p)
    (fun _ _ _ _ le lt => le.trans_lt lt)
    (fun p hp => by
      obtain ⟨t,h1,h2⟩ := exists_between (h.margin p hp)
      exact ⟨t,h1,h.cutoff.continuous.continuousAt.eventually (lt_mem_nhds h2)⟩)
  exact ⟨F,e,h.cutoff,k⟩

theorem Gate.lower (hx : B.Gate i s F U x) (p) :
    F p ≤ s.depth (A.inc p) (B.read i x) := hx.1 p

theorem Gate.pass (hx : B.Gate i s F U x) (h : a.Envelope F) :
    s.Pass a (B.read i x) :=
  Scores.pass_of_envelope h hx.1

theorem Gate.isUnit_read (hx : B.Gate i s F U x) : IsUnit (B.read i x) := by
  obtain ⟨g,e,-⟩ := hx.2
  exact ⟨g,e.symm⟩

theorem unaryIdeal_anti (B : Stage m) (i) (s : Scores A (m i).R) :
    Antitone (B.unaryIdeal i s) :=
  fun _ _ h => Ideal.span_mono (fun _ k => Scores.Pass.of_le k h)

theorem pass_mem (h : s.Pass a (B.read i x)) : x ∈ B.unaryIdeal i s a :=
  Ideal.subset_span h

theorem unaryIdeal_zero (B : Stage m) (i) (s : Scores A (m i).R) :
    B.unaryIdeal i s 0 = ⊤ :=
  top_unique (fun _ _ => pass_mem (s.pass_zero _))

namespace Localizes

variable (l : B.Localizes i s)
include l

theorem rat (x) : s.rat (B.read i x) := (l.strict x).rat

theorem gate_regular (hx : B.Gate i s F U x) : IsRegular x := by
  constructor
  · intro y z h
    exact l.injective (hx.isUnit_read.mul_left_cancel (by simp only [← map_mul, h]))
  · intro y z h
    exact l.injective (hx.isUnit_read.mul_right_cancel (by simp only [← map_mul, h]))

variable [s.Play (m i)]

theorem depth_rowMap (p : B.Rows) (x) (q) :
    s.depth q (B.read i (B.rowMap p x)) = s.depth q (B.read i x) :=
  (s.pres_move _).depth q (l.rat x)

theorem gate_rowMap (p : B.Rows) (hx : B.Gate i s F U x) :
    B.Gate i s F U (B.rowMap p x) := by
  obtain ⟨h,g,e,h₁,h₂⟩ := hx
  refine ⟨fun q => by rw [l.depth_rowMap]; exact h q,
    Units.map ((m i).move (B.rowMove p)).toMonoidHom g, by rw [read_rowMap,e]; rfl, ?_, ?_⟩
  · intro q
    exact (h₁ q).trans_eq ((s.pres_move _).depth _ ((s.unit g).rat (e ▸ l.rat x))).symm
  · intro q hq
    exact (h₂ q hq).trans_eq ((s.pres_move _).depth _ ((s.unit g).rat (e ▸ l.rat x))).symm

omit [s.Play (m i)] in
private theorem pass_aux (hy : s.Pass b (B.read i y)) (p) :
    ∃ u : ℝ, b p ≤ u ∧ (p ∈ b.carrier → b p < u) ∧
      ∀ᶠ q in 𝓝 p, u ≤ s.depth (A.inc q) (B.read i y) := by
  by_cases hp : p ∈ b.carrier
  · obtain ⟨u,hu,h⟩ := hy p hp
    exact ⟨u,hu.le,fun _ => hu,h⟩
  rw [Pattern.of_notMem hp]
  exact ⟨0,le_rfl,fun h => (hp h).elim,
    Eventually.of_forall (fun _ => by rw [EReal.coe_zero]; exact (l.strict y).ok _)⟩

theorem pass_mul (hx : s.Pass a (B.read i x)) (hy : s.Pass b (B.read i y)) :
    s.Pass (a+b) (B.read i (x*y)) := by
  intro p hp
  obtain ⟨t,ht,kt,et⟩ := l.pass_aux hx p
  obtain ⟨u,hu,ku,eu⟩ := l.pass_aux hy p
  refine ⟨t+u, ?_, ?_⟩
  · rcases hp with h|h
    · exact add_lt_add_of_lt_of_le (kt h) hu
    · exact add_lt_add_of_le_of_lt ht (ku h)
  · filter_upwards [et,eu] with q h k
    rw [EReal.coe_add,map_mul]
    exact (add_le_add h k).trans (s.mul.depth _ (l.rat _) (l.rat _))

theorem mem_unaryIdeal : x ∈ B.unaryIdeal i s a ↔ s.Pass a (B.read i x) := by
  refine ⟨fun h => ?_, pass_mem⟩
  unfold unaryIdeal at h
  induction h using Submodule.span_induction with
  | mem _ h => exact h
  | zero =>
    intro p _
    exact ⟨_,lt_add_one _, Eventually.of_forall (fun _ => by simp [s.depth_zero])⟩
  | add x y _ _ hx hy =>
    intro p hp
    obtain ⟨t,ht,et⟩ := hx p hp
    obtain ⟨u,hu,eu⟩ := hy p hp
    refine ⟨_,lt_min ht hu, ?_⟩
    filter_upwards [et,eu] with q h k
    rw [map_add]
    refine le_trans (le_min ?_ ?_) (s.depth_add _ (l.rat _) (l.rat _))
    · exact (EReal.coe_le_coe (min_le_left ..)).trans h
    · exact (EReal.coe_le_coe (min_le_right ..)).trans k
  | smul x y _ hy =>
    simpa using l.pass_mul (x := x) (s.pass_zero _) hy

theorem mul_mem_unaryIdeal (hx : x ∈ B.unaryIdeal i s a) (hy : y ∈ B.unaryIdeal i s b) :
    x * y ∈ B.unaryIdeal i s (a+b) :=
  pass_mem (l.pass_mul (l.mem_unaryIdeal.mp hx) (l.mem_unaryIdeal.mp hy))

theorem mem_rowMap (p : B.Rows) :
    B.rowMap p x ∈ B.unaryIdeal i s a ↔ x ∈ B.unaryIdeal i s a := by
  simp only [l.mem_unaryIdeal,Scores.Pass,l.depth_rowMap]

theorem depth_of_gate_mul (hx : B.Gate i s F U x) (p : G.Pt) :
    -↑(U p) + s.depth (A.inc p) (B.read i (x*y)) ≤ s.depth (A.inc p) (B.read i y) := by
  obtain ⟨-,g,e,h,-⟩ := hx
  have k := s.mul.depth (A.inc p) ((s.unit g).rat (e ▸ l.rat x)) (l.rat (x*y))
  have he : ↑(g⁻¹) * B.read i (x*y) = B.read i y := by rw [map_mul, e]; simp
  rw [he] at k
  exact (add_le_add_left (h p) _).trans k

theorem gate_upper (hx : B.Gate i s F U x) (p : G.Pt) :
    s.depth (A.inc p) (B.read i x) ≤ U p := by
  have k := add_le_add_right (l.depth_of_gate_mul (y := 1) hx p) (U p : EReal)
  rwa [mul_one,← add_assoc,← EReal.coe_neg, ← EReal.coe_add,add_neg_cancel,
    EReal.coe_zero,zero_add,map_one,s.depth_one,add_zero] at k

theorem of_gate_mul_mem (hx : B.Gate i s F U x)
    (hy : x*y ∈ B.unaryIdeal i s (U+b)) : y ∈ B.unaryIdeal i s b := by
  apply pass_mem
  intro p hp
  obtain ⟨t,ht,e⟩ := l.mem_unaryIdeal.mp hy p (Or.inr hp)
  obtain ⟨v,hv,k⟩ := exists_between (lt_sub_iff_add_lt.mpr ht)
  refine ⟨-v+t, ?_, ?_⟩
  · simpa using lt_neg_add_iff_add_lt.mpr (lt_sub_iff_add_lt.mp k)
  · filter_upwards [U.upper p _ hv,e] with q h h'
    rw [EReal.coe_add,EReal.coe_neg]
    exact (add_le_add (EReal.neg_le_neg_iff.mpr (EReal.coe_le_coe h.le)) h').trans
      (l.depth_of_gate_mul hx q)

theorem dvd_of_mem (hx : B.Gate i s F U x) (hy : y ∈ B.unaryIdeal i s U) : x ∣ y :=
  l.dvd hx (l.mem_unaryIdeal.mp hy)

theorem factor_gate (hx : B.Gate i s F U x) (hy : y ∈ B.unaryIdeal i s (U+b)) :
    ∃ z ∈ B.unaryIdeal i s b, y = x*z := by
  have k : U ≤ U + b := le_add_of_nonneg_right b.zero_le
  obtain ⟨z,rfl⟩ := l.dvd_of_mem hx (B.unaryIdeal_anti _ _ k hy)
  exact ⟨z,l.of_gate_mul_mem hx hy,rfl⟩

variable [G.Top]

theorem exists_envelope_mem (hx : x ∈ B.unaryIdeal i s a) :
    ∃ F, a.Envelope F ∧ x ∈ B.unaryIdeal i s F := by
  simpa only [l.mem_unaryIdeal] using (l.mem_unaryIdeal.mp hx).exists_envelope

theorem unaryIdeal_add (a b) :
    B.unaryIdeal i s (a+b) = B.unaryIdeal i s a * B.unaryIdeal i s b := by
  refine le_antisymm ?_ (Ideal.mul_le.mpr (fun _ h _ => l.mul_mem_unaryIdeal h))
  intro y hy
  obtain ⟨U,hU,hu⟩ := (l.mem_unaryIdeal.mp hy).exists_envelope_add
  obtain ⟨F,hF,k⟩ := middle hU
  obtain ⟨x,hx⟩ := l.gate hF.cutoff k
  obtain ⟨z,hz,rfl⟩ := l.factor_gate hx (pass_mem hu)
  exact Ideal.mul_mem_mul (pass_mem (hx.pass hF)) hz

theorem sandwich (h : a.Envelope b) :
    ∃ x ∈ B.unaryIdeal i s a, IsRegular x ∧
      B.unaryIdeal i s b ≤ Ideal.span {x} := by
  obtain ⟨F,hF,k⟩ := middle h
  obtain ⟨x,hx⟩ := l.gate hF.cutoff k
  exact ⟨x,pass_mem (hx.pass hF), l.gate_regular hx,
    fun _ hy => Ideal.mem_span_singleton.mpr (l.dvd_of_mem hx hy)⟩

theorem rowMap_unaryIdeal (p : B.Rows) (a) :
    Ideal.map (B.rowMap p) (B.unaryIdeal i s a) = B.unaryIdeal i s a := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr (fun _ h => (l.mem_rowMap p).mpr h)) ?_
  intro y hy
  obtain ⟨U,hU,hu⟩ := l.exists_envelope_mem hy
  obtain ⟨F,hF,k⟩ := middle hU
  obtain ⟨x,hx⟩ := l.gate hF.cutoff k
  obtain ⟨z,rfl⟩ := l.dvd_of_mem (l.gate_rowMap p hx) hu
  exact Ideal.mul_mem_right z _ (Ideal.mem_map_of_mem _ (pass_mem (hx.pass hF)))

theorem depth_inf (a) (p : G.Pt) :
    (⨅ x ∈ B.unaryIdeal i s a, s.depth (A.inc p) (B.read i x)) = a p := by
  refine le_antisymm ?_ (le_iInf₂ (fun x hx => (l.mem_unaryIdeal.mp hx).le (l.strict x) p))
  by_contra! h
  obtain ⟨t,k,ht⟩ := EReal.exists_between_coe_real h
  have pos := (a.nonneg p).trans_lt (EReal.coe_lt_coe_iff.mp k)
  obtain ⟨U,hU,hu⟩ := a.exists_envelope_under (fun q u => q = p → u < t)
    (fun _ _ _ _ le hk e => le.trans_lt (hk e)) (fun q _ => by
      by_cases eq : q = p
      · subst q
        obtain ⟨u,h1,h2⟩ := exists_between (EReal.coe_lt_coe_iff.mp k)
        exact ⟨u,h1,Eventually.of_forall fun _ _ => h2⟩
      exact ⟨_,lt_add_one _, (eventually_ne_nhds eq).mono fun _ ne e => (ne e).elim⟩)
  have bnd : U p ≤ t := by
    by_cases hp : p ∈ U.carrier
    · exact (hu _ hp rfl).le
    rw [Pattern.of_notMem hp]; exact pos.le
  obtain ⟨F,hF,hFU⟩ := middle hU
  obtain ⟨x,hx⟩ := l.gate hF.cutoff hFU
  exact ht.not_ge (iInf₂_le_of_le x (pass_mem (hx.pass hF))
    ((l.gate_upper hx _).trans (EReal.coe_le_coe bnd)))

omit [s.Play (m i)] in
theorem gate_avoid (a : Pattern G.Pt) {V : Set G.Pt} (ho : IsOpen V) (ha : a.carrier ⊆ V) :
    ∃ F U, a.Envelope F ∧ U.carrier ⊆ V ∧ ∃ x, B.Gate i s F U x := by
  obtain ⟨U,hU,hu⟩ := a.exists_envelope_under (fun q _ => q ∈ V)
    (fun _ _ _ _ _ => id) (fun _ hp => ⟨_,lt_add_one _,ho.mem_nhds (ha hp)⟩)
  obtain ⟨F,hF,k⟩ := middle hU
  exact ⟨F,U,hF,fun _ => hu _,l.gate hF.cutoff k⟩

theorem unaryIdeal_le_iff :
    B.unaryIdeal i s b ≤ B.unaryIdeal i s a ↔ a ≤ b := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => B.unaryIdeal_anti _ _ h⟩
  · intro p hp
    by_contra hc
    obtain ⟨F,U,hF,hs,x,hx⟩ :=
      l.gate_avoid b (V := {p}ᶜ) isOpen_compl_singleton (Set.subset_compl_singleton_iff.mpr hc)
    have k := (l.mem_unaryIdeal.mp (h (pass_mem (hx.pass hF)))).lt hp
    refine k.not_ge ((l.gate_upper hx p).trans ?_)
    rw [Pattern.of_notMem (Set.subset_compl_singleton_iff.mp hs)]
    exact EReal.coe_le_coe (a.nonneg p)
  · intro p
    rw [← EReal.coe_le_coe_iff, ← l.depth_inf, ← l.depth_inf]
    exact le_iInf₂ (fun x hx => iInf₂_le x (h hx))

end Localizes
end Shadow.Stage
end OAI.NumberTheory.Langlands.FundamentalCurve
