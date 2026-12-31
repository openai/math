module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Built
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Edge.Resolution
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Tail
import OAI.NumberTheory.Langlands.LatticeModifications.Tree.Descent
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.AFExact

/-!
# The tree quotient theorem

Paper 4, `trees:quotient`.

We get the needed descent estimate by applying the tail lemma to
the fiber in the active category, controlling its tested tail by
ordinary cokernel length. The rest is applying the abstract descent
lemma, then assembling the statement for stencils.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree

open CategoryTheory Filter
open scoped Ac

variable {S T : Type} {w : S → ℝ} {v : T → ℝ} {V W U : Ac.{0}}
  {X : Node w V} {Y : Node v W} {G : X.Act ⥤ Y.Act} {M N : Type} {t : T}
  {e : Edge X Y G t N} {A E : X.Act} {r : M → (A ⟶ E)}

namespace Node

lemma map_id (X : Node w V) (s) (A : X.Act) :
    X.map s (𝟙 A) = aid (X.val s A) := by
  unfold map val
  rw [(X.Γ s).map_id]
  exact X.H.map_aid _

lemma map_comp {D : X.Act} (s) (f : A ⟶ D) (g : D ⟶ E) :
    X.map s (f ≫ g) = X.map s f ≫ₐ X.map s g := by
  unfold map val
  rw [Functor.map_comp]
  exact X.H.map_seq _ _

/-- Nonpositive on all tests. -/
def Nonpos (X : Node w V) (l : ℝ) (D : X.Act) :=
  ∀ q, l < w q → X.Q.High (-1) ((X.Γ q).obj D)

end Node

namespace Edge

variable [Abel V] [Measured V] [Abel W] [Measured W]
  {Seed : ℝ → X.Act → Prop} {d : ℕ} {c l : ℝ}

lemma test_fiber (hX : X.Basis Seed d) (hr : X.Regular r l)
    (s : Finset M) {K D : X.Act} {k : K ⟶ D} {f : D ⟶ E}
    (ht : X.Act.tri k f) (hD : X.Nonpos l D)
    (hlift : ∀ m ∈ s, ∃ i : A ⟶ D, i ≫ f = r m)
    {q : S} (hq : l < w q) :
    X.Q.J 1 ((X.Γ q).obj K) ≤ len V (finiteRange (X.row r q) s).quot := by
  have tri := hX.exact q ht
  rw [hX.zeroth.J_one_fiber tri (hD q hq) (hr q hq).target.high]
  apply (len V).quot_anti
  show _ ≤ (X.map q f).range
  refine finiteRange_le fun m hm => ?_
  obtain ⟨i, hi⟩ := hlift _ hm
  rw [Node.row, ← hi, Node.map_comp]
  exact Mor.range_seq_le ..

lemma kernel_defect [LengthComplete V]
    (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    (hr : X.Regular r l) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ s : Finset M in atTop, ∀ (K D : X.Act) (k : K ⟶ D) (f : D ⟶ E),
      X.Act.tri k f → X.Nonpos l D →
      (∀ m ∈ s, ∃ i : A ⟶ D, i ≫ f = r m) →
      Defect (e.beta K) ε := by
  obtain ⟨C, Q, hC, hQ, bound⟩ := tail hX he hc
  have approx : ∀ᶠ s : Finset M in atTop, ∀ q ∈ Q,
      len V (finiteRange (X.row r q) s).quot ≤ ε/C :=
    (eventually_all_finset Q).mpr fun q hq =>
      (hr q (hQ q hq)).generates.approx (div_pos hp hC)
  refine approx.mono fun s hs K D k f ht hD hlift => ?_
  have test q hq := (test_fiber hX hr s ht hD hlift (hQ q hq)).trans (hs q hq)
  have hd : Defect (e.beta K) (C * (ε/C)) := (bound K (div_pos hp hC).le test).2
  rwa [mul_div_cancel₀ _ hC.ne'] at hd

/-- Package β as natural transformations, with extra passive L. -/
def betaAT (hX : X.Basis Seed d) (he : e.Law Seed c)
    (L : AF W U) (n : N) :
    AT ((((hX.exact e.s).af.seq X.H).seq e.F).seq L)
      ((he.exact.af.seq Y.H).seq L) where
  app D := L.map (e.beta (X.Act.unpack D) n)
  natural f := by
    have h := congrArg L.map (he.natural f.untri n)
    rw [L.map_seq, L.map_seq] at h
    exact h

variable [LengthComplete V] [LengthComplete W]
  [Abel U] [Measured U] {L : AF W U}

lemma descent (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    (hr : X.Regular r l) (hL : Passive L) :
    Descent (fun m => X.Act.packMor (r m)) (betaAT hX he L)
      (fun D => X.Nonpos l (X.Act.unpack D)) := by
  constructor
  · have old := (hr _ (hc.trans_le he.room)).generates
    exact old.map (he.passive.seq hL)
  · have ht := beta_generates hX he hc (fun q hq => (hr q hq).target)
    exact ht.map hL
  · exact fun q hq => (hr q hq).source.high
  · intro D hD q hq
    have tri := hX.exact q (X.Act.biprod_tri A (X.Act.unpack D))
    exact X.Q.high_ext tri.ext (hr q hq).source.high (hD q hq)
  · intro ε hp
    obtain ⟨C, hC, cost⟩ := hL.cost
    refine (kernel_defect hX he hc hr (div_pos hp hC)).mono ?_
    intro s hker D f hD hlift
    obtain ⟨K, k, ht⟩ := X.Act.fiber f.untri
    have hd := (hker _ _ _ _ ht hD hlift).map hL.exact hC.le cost
    rw [mul_div_cancel₀ _ hC.ne'] at hd
    exact ⟨_, X.Act.packMor k, ht.comp, hL.exact.map_exact (he.les ht), hd⟩

variable [LengthComplete U]
  {B : Y.Act} {i : IsoA (Y.val t B) (e.F (X.val e.s A))} {g : N → (B ⟶ G.obj A)}

lemma join (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c)
    (hr : X.Regular r l) (hl : e.Lift i g) (hL : Passive L) :
    Generates (fun p => L.map (Y.row (Tree.attach G g r) t p)) ∧
    ∀ ⦃Q : U⦄ (u : M × N → Mor (L (Y.val t B)) Q),
      Factors (fun p => L.map (Y.row (Tree.attach G g r) t p)) u ↔
      (∀ n, Factors (fun m => L.map (i.hom ≫ₐ e.F.map (X.row r e.s m))) (fun m => u (m,n))) ∧
      (∀ m, Factors (fun n => L.map (Y.row g t n)) (fun n => u (m,n))) := by
  refine (descent hX he hc hr hL).join (L.iso i) _ _ _ (fun _ => L.map_seq ..) ?_ ?_
  · intro n
    exact (congrArg L.map (hl.comm n)).trans (L.map_seq ..)
  · intro m n
    exact (congrArg L.map (Node.map_comp t (g n) (G.map (r m)))).trans (L.map_seq ..)

end Edge

/-! ### Combining the stencils -/

section

variable {D D' R : W} {Q : U}

/-- Strip off a change of common source. -/
lemma factors_pre (r : M → Mor D R) (i : IsoA D' D) (L : AF W U)
    (u : M → Mor (L D') Q) :
    Factors (fun m => L.map (i.hom ≫ₐ r m)) u ↔
      Factors (fun m => L.map (r m)) (fun m => (L.iso i).inv ≫ₐ u m) := by
  refine exists_congr fun f => forall_congr' fun m => ?_
  show (u m = L.map (i.hom ≫ₐ r m) ≫ₐ f) ↔
    ((L.iso i).inv ≫ₐ u m = L.map (r m) ≫ₐ f)
  rw [L.map_seq, Mor.seq_assoc]
  change (_ = (L.iso i).hom ≫ₐ _) ↔ _
  constructor
  · intro h
    rw [h, IsoA.inv_hom_seq]
  · intro h
    rw [← h, IsoA.hom_inv_seq]

lemma Stencil.Universal.pre {s : Stencil D M} {r : M → Mor D R} {L : AF W U}
    (h : (s.map L).Universal (fun m => L.map (r m)))
    (i : IsoA D' D) (u : M → Mor (L D') Q) :
    Factors (fun m => L.map (i.hom ≫ₐ r m)) u ↔
      ((s.pre i.hom).map L).Respects u := by
  rw [factors_pre, h.factors]
  exact forall_congr' fun l =>
    (factors_pre (s.line l).row i L (u ∘ (s.line l).index)).symm

lemma Stencil.attach_respects (s : Stencil D M) (y : N → Mor D R) (i : Mor D' D)
    (L : AF W U) (u : M × N → Mor (L D') Q) :
    (((s.attach y).pre i).map L).Respects u ↔
      (∀ n, ((s.pre i).map L).Respects (fun m => u (m,n))) ∧
      ∀ m, Factors (fun n => L.map (i ≫ₐ y n)) (fun n => u (m,n)) :=
  ⟨fun h => ⟨fun n l => h (.inl (l,n)), fun m => h (.inr m)⟩,
    fun h => fun
      | .inl (l,n) => h.1 n l
      | .inr m => h.2 m⟩

end

namespace Edge

variable [Abel V] [Measured V] [Abel W] [Measured W]
  {Seed : ℝ → X.Act → Prop} {d : ℕ} {c l : ℝ}
variable [LengthComplete V] [LengthComplete W]

theorem sound (hX : X.Basis Seed d) (he : e.Law Seed c) (hc : l < c) :
    e.Sound l := by
  refine ⟨fun ha => degree hX he hc ha, tail hX he hc, ?_⟩
  intro M A E B r g i hr hl
  constructor
  · exact ⟨hl.source, degree hX he hc (fun s hs => (hr s hs).target),
      (join hX he hc hr hl Passive.id).1⟩
  · intro U _ _ _ L hL
    exact (join hX he hc hr hl hL).2
  intro s hs U _ _ _ L hL
  obtain ⟨gen, factor⟩ := join hX he hc hr hl hL
  refine ⟨gen, ?_⟩
  intro Q u
  rw [factor, Edge.attach, Stencil.attach_respects]
  have old : ((s.map e.F).map L).Universal
      (fun m => L.map (e.F.map (X.row r e.s m))) :=
    hs _ (he.passive.seq hL)
  have eq : Y.row g t = fun n => i.hom ≫ₐ e.beta A n :=
    funext hl.comm
  rw [eq]
  exact and_congr (forall_congr' fun n => old.pre i (fun m => u (m,n))) Iff.rfl

end Edge

public theorem api : API := by
  constructor
  · intro S w V _ _ X A s h
    have eq : X.row (start A) s = fun _ => aid (X.val s A) := funext fun _ => X.map_id s A
    refine ⟨⟨h, h, ?_⟩, ?_⟩
    · rw [eq]
      exact Generates.aid _
    rw [eq]
    intro W _ _ _ F _
    simp only [F.map_aid]
    refine ⟨Generates.aid _, ?_⟩
    exact fun u => ⟨fun _ l => Empty.elim l,
      fun _ => ⟨u (), fun | () => (Mor.aid_seq _).symm⟩⟩
  · exact fun hX he hc => Edge.sound hX he hc

/-- Paper 4, `trees:quotient`. -/
public theorem treeQuotient : QuotientTheorem :=
  api.treeQuotient

end OAI.NumberTheory.Langlands.LatticeModifications.Tree
