module

public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Cloth
public import OAI.NumberTheory.Langlands.LatticeModifications.Canteen.Seated
import OAI.NumberTheory.Langlands.AG.Trivial

/-!
# Tensoring marked lines
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Canteen
open _root_.CategoryTheory AG Space Wall Lintel

namespace Mark

variable {k : Type} [Field k] {X Y : Space k} (D E : Mark X)

def add : Mark X :=
  ⟨D.L.mul E.L, D.s.tensor E.s⟩

lemma add_price : issue (D.add E).L = issue D.L + issue E.L :=
  (congrArg RealCoeff.of (QC.Line.cls_mul ..)).trans (map_add ..)

lemma add_zeros : (D.add E).zeros = D.zeros ∪ E.zeros :=
  D.s.zeroSet_tensor _

def Reads (A : ValEnv k) (x : X A.R) (c : ℝ) : Prop :=
  ∃ e : D.L.Frame x,
    A.ι (e.coeff (D.s.eval x)) ≠ 0 ∧ A.val (A.ι (e.coeff (D.s.eval x))) = c

variable {D E} {A : ValEnv k} {x : X A.R} {c d : ℝ}

lemma Reads.add (h : D.Reads A x c) (j : E.Reads A x d) :
    (D.add E).Reads A x (c+d) := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, rfl⟩ := j
  unfold Mark.add
  refine ⟨u.mul v, ?_⟩
  dsimp only
  rw [QC.Sec.eval_tensor, QC.Line.Frame.coeff_mul, A.ι_mul]
  exact ⟨mul_ne_zero hu hv, A.val_mul hu hv⟩

lemma Reads.pull {f : Y ⟶ X} {y : Y A.R} (h : D.Reads A (f.app y) c) :
    (D.pull f).Reads A y c := by
  obtain ⟨e, he⟩ := h
  exact ⟨⟨e.coeffL⟩, he⟩

variable {E₂ : Mark Y} {y : Y A.R}

lemma Reads.le (h : D.Reads A x c) (j : E₂.Reads A y c) :
    D.ideal.val x ≤ E₂.ideal.val y := by
  obtain ⟨u, a, rfl⟩ := h
  obtain ⟨v, b, e⟩ := j
  obtain ⟨z, hz⟩ := (A.mem (mul_ne_zero (inv_ne_zero b) a)).mp (by
    rw [A.val_mul (inv_ne_zero b) a, A.val_inv b, e, neg_add_cancel])
  change (D.L.secIdeal D.s).val x ≤ (E₂.L.secIdeal E₂.s).val y
  rw [QC.Line.val_secIdeal _ _ u, QC.Line.val_secIdeal _ _ v,
    Ideal.span_singleton_le_span_singleton]
  exact ⟨z, A.inj (by rw [A.ι_mul, hz, mul_inv_cancel_left₀ b])⟩

lemma Reads.eq (h : D.Reads A x c) (j : E₂.Reads A y c) :
    D.ideal.val x = E₂.ideal.val y := le_antisymm (h.le j) (j.le h)

lemma full (h : A.center x ∉ D.zeros) : D.ideal.val x = ⊤ := by
  have g : A.center x ∈ D.ideal.good := by rw [D.good]; simpa [zeros, D.s.zeroSet_eq] using h
  have e := (D.ideal.mem_good x (IsLocalRing.closedPoint _)).mp g
  by_contra! n
  exact e (IsLocalRing.le_maximalIdeal n)

variable {ι : Type} [Fintype ι]

def Packed (v : ι → Mark X) (m : ι → ℕ) : Prop :=
  ∃ L : Mark X,
    issue L.L = ∑ i, (m i : ℝ) • issue (v i).L ∧
    (∀ p : X.Pt, (∀ i, p ∉ (v i).zeros) → p ∉ L.zeros) ∧
    ∀ A x (d : ι → ℝ), (∀ i, (v i).Reads A x (d i)) →
      L.Reads A x (∑ i, m i * d i)

lemma packed (v : ι → Mark X) (m : ι → ℕ) : Packed v m := by
  classical
  induction h : ∑ i, m i using Nat.strong_induction_on generalizing m with
  | h n ih =>
    by_cases h0 : ∀ i, m i = 0
    · refine ⟨⟨.one X, (1 : (QC.unit X).Sec)⟩, ?_, ?_, ?_⟩
      · simp [issue, h0]
      · intro p _
        obtain ⟨A, x, q⟩ := p
        change point x q ∉ QC.Sec.zeroSet (1 : (QC.unit X).Sec)
        rw [QC.Sec.zeroSet_eq, Set.notMem_compl_iff,
          QC.Sec.point_mem_nonvanishing_frame _ (QC.Line.Frame.one x)]
        exact fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
      · intro A x d _
        refine ⟨QC.Line.Frame.one x, ?_⟩
        change A.ι 1 ≠ 0 ∧ A.val (A.ι 1) = _
        rw [show A.ι 1 = 1 from A.ι.hom.map_one]
        simp [h0]
    push Not at h0
    obtain ⟨j, hj⟩ := h0
    let u i := m i - if i = j then 1 else 0
    have e : ∀ i, m i = u i + if i = j then 1 else 0 := by
      intro i; unfold u; split <;> grind

    rw [funext e] at h ⊢
    simp [Finset.sum_add_distrib] at h
    obtain ⟨L, p, b, r⟩ := ih (∑ i, u i) (by omega) u rfl
    refine ⟨L.add (v j), ?_, fun p n => ?_, fun A x d hd => ?_⟩
    · simp [Mark.add_price, p, add_smul, Finset.sum_add_distrib, ite_smul]
    · rw [add_zeros]
      exact not_or.mpr ⟨b p n, n j⟩
    · simpa [add_mul, Finset.sum_add_distrib, ite_mul] using (r A x d hd).add (hd j)

def pack (v : ι → Mark X) (m : ι → ℕ) : Mark X :=
  (packed v m).choose

lemma pack_price (v : ι → Mark X) (m : ι → ℕ) :
    issue (pack v m).L = ∑ i, (m i : ℝ) • issue (v i).L :=
  (packed v m).choose_spec.1

lemma pack_live (v : ι → Mark X) (m : ι → ℕ) (p) :
    (∀ i, p ∉ (v i).zeros) → p ∉ (pack v m).zeros :=
  (packed v m).choose_spec.2.1 p

lemma pack_reads (v : ι → Mark X) (m : ι → ℕ) (d : ι → ℝ)
    (h : ∀ i, (v i).Reads A x (d i)) :
    (pack v m).Reads A x (∑ i, m i * d i) :=
  (packed v m).choose_spec.2.2 A x d h

end Mark

namespace Fire

variable {R : Roster} {S : Shape R} {O : Layer S} {X : Farm O} (u : Fire X)

def mark : Mark X.space := ⟨u.L.line.val, u.s⟩

lemma reads (a : X.param.Touch) : u.mark.Reads a.A a.x (u.atTouch a) := by
  obtain ⟨e⟩ := QC.Line.Frame.nonempty u.L.line.val a.x
  exact ⟨e, u.ext.coeff_ne a.A a.hx e, (u.ext.height a.A a.hx e).symm⟩

end Fire

attribute [local instance_reducible] Roster.duo

variable {R : Roster} {S : Shape R} {O : Layer S} {P : Layer S.duo} {f : Fan S}
  {X : Farm O} {X' : Farm P}
  {j : f.Jib} {π : X.space ⟶ O.space} {π' : X'.space ⟶ P.space}
  {view : X.space ⟶ f.yacht}
  {b : Badge S (baseAlg R.k)} {p : O.space.Pt} {p' : P.space.Pt}
  {u : Fire X} {u' : Fire X'}
  {x : EPicR X.special.gd} {x' : EPicR X'.special.gd}
  (h : Stitch j π π' view b p p' u u' x x')

def vMark (j : f.Jib) (i : S.Panel) : Mark f.yachtOpen.space :=
  ⟨(f.yachtEll i).pull _, j.v i⟩

namespace Stitch

def cargo : Mark f.yachtOpen.space := Mark.pack (vMark j) h.m

lemma cargo_reads (q : Juniper j X X' π π' view b p p') :
    h.cargo.Reads q.a.A q.u (∑ i, h.m i * q.depth i) :=
  Mark.pack_reads _ _ _ fun i => ⟨q.e i, q.a.A.ι_eq_zero.not.mpr (q.nonzero i), rfl⟩

def wage {Y : Space R.k} (g : Y ⟶ X.space) (k : Y ⟶ f.yachtOpen.space) : Mark Y :=
  (h.v.mark.pull g).add (h.cargo.pull k)

def face : Fee X.space :=
  issue h.v.L.line.val +
    send view ((∑ i, (h.m i : ℝ) • issue (f.yachtEll i)) - h.c • issue f.yachtLine)

lemma price {Y : Space R.k} (g : Y ⟶ X.space) (k : Y ⟶ f.yachtOpen.space)
    (e : g ≫ view = k ≫ f.yachtOpen.ι) :
    send g h.face = issue (h.wage g k).L := by
  have empty : (f.yachtU.pull f.yachtOpen.ι).zeroSet = ∅ := by
    rw [QC.Sec.zeroSet_pull]
    refine Set.eq_empty_iff_forall_notMem.mpr fun y => ?_
    exact (range_ptMap_onSet _).le ⟨y, rfl⟩
  have free : send f.yachtOpen.ι (issue f.yachtLine) = 0 := by
    rw [send_issue, issue]
    let s : (f.yachtLine.pull f.yachtOpen.ι).sheaf.Sec := _root_.OAI.NumberTheory.Langlands.AG.QC.Sec.pull _ f.yachtU
    rw [QC.Sec.zeroSet_eq, Set.compl_empty_iff] at empty
    have := s.isIso_hom_of_univ empty
    rw [(QC.Line.cls_eq_zero_iff _).mpr ⟨(asIso s.hom).symm⟩, map_zero]

  rw [face, map_add, send_issue, ← send_comp, e, send_comp, map_sub, map_smul, free, smul_zero,
    sub_zero,
    wage, Mark.add_price]
  simp_rw [map_sum, map_smul, send_issue]

  rw [show issue (h.cargo.pull k).L = send k (issue h.cargo.L) from (send_issue ..).symm,
    cargo, Mark.pack_price]
  simp_rw [map_sum, map_smul, send_issue]
  rfl

def coefficient : ℝ := (-h.n)⁻¹

lemma bill :
    RealCoeff.map (EPic.forget _) x = send X.spIncl (h.coefficient • h.face) := by
  rw [map_smul, face, map_add, ← send_comp, h.plain, coefficient,
    inv_smul_smul₀ (neg_ne_zero.mpr h.hn)]

lemma bill' :
    RealCoeff.map (EPic.forget _) x' = send X'.spIncl (h.coefficient • issue h.v'.mark.L) := by
  change _ = send _ (_ • issue h.v'.L.line.val)
  rw [map_smul, h.plain', coefficient, inv_smul_smul₀ (neg_ne_zero.mpr h.hn)]

end Stitch
end OAI.NumberTheory.Langlands.LatticeModifications.Canteen
